// SPDX-License-Identifier: Apache-2.0
#![cfg(test)]
// A wrong index should fail the test.
#![allow(clippy::indexing_slicing)]

//! Caller workflows: how a downstream crate protects, verifies and answers
//! frames. These five callers were written before any proof was updated and
//! stay as a regression suite. `api_contract.rs` checks the static promises.
//!
//! Callers 3 and 4 replace two rows of the standard table. This crate has no
//! deployment capacity to vary and no optional payload, so caller 3 is an RPC
//! server that refuses a replay, and caller 4 separates "no field" from zero.

use std::collections::HashMap;
use up_core::{RefusalCode, UCode, UStatusCode};
use up_wire_e2e::{
    AdmitError, CanonicalEndpoint, DataId, E2eError, E2eProfile1, FrameKind, Incarnation,
    OriginKind, ProtectedHeader, RefusalKind, ReplayRefusal, ReplayRoute, ReplayWindow,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
    SlotExpectation, StartMillis, VerifiedPayload,
};

type TestResult = Result<(), Box<dyn core::error::Error>>;

fn frame(header: &ProtectedHeader, payload: &[u8]) -> Vec<u8> {
    [header.as_bytes(), payload].concat()
}

/// 1. Normal use: derive an ID, publish one sample and read it back.
#[test]
fn normal_publish_and_receive() -> TestResult {
    let source = CanonicalEndpoint {
        authority: b"veh.example",
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id: 0x8001,
    };
    let id = DataId::derive_publish(source, 0x8001)?;
    let started = Incarnation::from_start(StartMillis::new(1_000)?, 0xabcd);
    let stamp = SequenceStamp::new(SequenceCounter::new(42)?, started);

    let header = E2eProfile1::protect_origin(OriginKind::Topic, id, stamp, b"21.5C")?;
    let wire = frame(&header, b"21.5C");

    let verified = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &wire)?;
    assert_eq!(verified.payload(), b"21.5C");
    assert_eq!(verified.stamp(), stamp);
    assert_eq!(verified.data_id(), id);
    Ok(())
}

/// 2. Refusal, then retry: a corrupted frame is refused before the replay
///    window moves, so the intact retransmission is still delivered.
#[test]
fn corrupted_frame_then_retry() -> TestResult {
    let id = DataId::new(7);
    let epoch = Incarnation::new(9)?;
    let at = |counter| SequenceCounter::new(counter).map(|c| SequenceStamp::new(c, epoch));
    let header = E2eProfile1::protect_origin(OriginKind::Topic, id, at(11)?, b"on")?;
    let intact = frame(&header, b"on");
    let mut corrupted = intact.clone();
    corrupted[33] ^= 0x01;

    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: id,
        declared: &[id],
    };
    let mut window = ReplayWindow::start(at(10)?.counter);
    assert_eq!(
        window.admit(slot, &corrupted),
        Err(AdmitError::Frame(E2eError::Corrupt))
    );
    assert_eq!(window, ReplayWindow::start(at(10)?.counter));

    let admitted = window.admit(slot, &intact)?;
    assert_eq!(admitted.payload(), b"on");
    assert_eq!(admitted.delivery().lost, 0);
    assert_eq!(
        window.admit(slot, &intact),
        Err(AdmitError::Replay(ReplayRefusal::Duplicate))
    );
    Ok(())
}

/// 3. RPC server: serve a request once, answer its replay with an advisory
///    refusal, and let the client tell the two answers apart.
#[test]
fn rpc_reply_and_replay_refusal() -> TestResult {
    let (client, server) = (DataId::new(0xc1), DataId::new(0x5e));
    let epoch = Incarnation::from_start(StartMillis::new(5)?, 1);
    let sent = SequenceStamp::new(SequenceCounter::new(3)?, epoch);
    let header = E2eProfile1::protect_origin(OriginKind::Request, client, sent, b"get")?;
    let request = frame(&header, b"get");

    let slot = SlotExpectation {
        route: ReplayRoute::Request,
        incarnation: epoch,
        source_id: client,
        declared: &[client],
    };
    let mut window = ReplayWindow::start(SequenceCounter::new(2)?);
    let mut answer = |body: &[u8]| -> Result<Vec<u8>, E2eError> {
        let outcome = match window.admit(slot, &request) {
            Ok(_) => ReplyOutcome::Value,
            Err(AdmitError::Replay(refusal)) => match refusal.refusal_kind() {
                Some(kind) => ReplyOutcome::AdvisoryRefusal(kind),
                None => return Err(E2eError::InvalidRefusalCode),
            },
            Err(AdmitError::Frame(error)) => return Err(error),
            Err(AdmitError::OtherIncarnation(_)) => return Err(E2eError::IncarnationOutOfRange),
        };
        let reply = ReplyDescriptor {
            server_id: server,
            client_id: client,
            sent_stamp: sent,
            outcome,
        };
        Ok(frame(&E2eProfile1::protect_reply(&reply, body)?, body))
    };
    let (first, second) = (answer(b"42")?, answer(b"")?);

    let receive = |wire: &[u8], outer: UCode| -> Result<Option<ReplyOutcome>, E2eError> {
        let verified =
            E2eProfile1::verify_serialized(FrameKind::Response, server, &[server], wire)?;
        let expected = ReplyExpectation {
            client_id: client,
            sent_stamp: sent,
            outer_commstatus: UStatusCode::from_code(outer),
        };
        assert_eq!(verified.check_echo(&expected), Ok(()));
        Ok(verified.reply_outcome())
    };
    assert_eq!(receive(&first, UCode::Ok)?, Some(ReplyOutcome::Value));
    assert_eq!(
        receive(&second, UCode::Aborted)?,
        Some(ReplyOutcome::AdvisoryRefusal(RefusalKind::Duplicate))
    );
    Ok(())
}

/// 4. Absent is not zero: a short buffer has no stamp or CRC, a zero stamp is
///    a real stamp, and an empty payload is delivered.
#[test]
fn truncated_is_not_zero() -> TestResult {
    let id = DataId::new(1);
    let zero = SequenceStamp::new(SequenceCounter::new(0)?, Incarnation::new(0)?);
    let header = E2eProfile1::protect_origin(OriginKind::Topic, id, zero, &[])?;
    let wire = header.as_bytes();

    assert_eq!(E2eProfile1::extract_stamp(wire), Some(zero));
    assert_eq!(E2eProfile1::extract_stamp(&wire[..23]), None);
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Topic, wire),
        Some(header.stored_crc())
    );
    assert_eq!(E2eProfile1::stored_crc(FrameKind::Topic, &wire[..31]), None);

    let verified = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], wire)?;
    assert_eq!(verified.payload(), b"");
    let truncated = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &wire[..31]);
    assert_eq!(truncated, Err(E2eError::Corrupt));
    Ok(())
}

/// 5. Downstream composition: `?` into another error type, IDs as map keys, a
///    window per sender, and a payload that outlives the verified view.
#[test]
fn downstream_composition() -> TestResult {
    #[derive(Debug, PartialEq)]
    enum AppError {
        E2e(E2eError),
        NotAFailure,
    }
    impl From<E2eError> for AppError {
        fn from(error: E2eError) -> Self {
            Self::E2e(error)
        }
    }
    fn open(id: DataId, wire: &[u8]) -> Result<&[u8], AppError> {
        let view: VerifiedPayload<'_> =
            E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], wire)?;
        Ok(view.payload())
    }
    fn failed(code: UCode) -> Result<ReplyOutcome, AppError> {
        let refused = RefusalCode::from_code(code).ok_or(AppError::NotAFailure)?;
        Ok(ReplyOutcome::Failed(refused))
    }

    let mut windows: HashMap<DataId, ReplayWindow> = HashMap::new();
    for (raw, counter) in [(1, 5), (2, 9), (1, 6)] {
        let (id, counter) = (DataId::new(raw), SequenceCounter::new(counter)?);
        match windows.get_mut(&id) {
            Some(window) => {
                window.judge(ReplayRoute::Topic, counter)?;
            }
            None => {
                windows.insert(id, ReplayWindow::start(counter));
            }
        }
    }
    let high = windows.get(&DataId::new(1)).map(ReplayWindow::high);
    assert_eq!(high, Some(SequenceCounter::new(6)?));

    assert_eq!(
        open(DataId::new(1), &[0; 40]),
        Err(AppError::E2e(E2eError::Corrupt))
    );
    assert_eq!(failed(UCode::Ok), Err(AppError::NotAFailure));
    assert!(failed(UCode::NotFound).is_ok());
    assert!(E2eError::Corrupt.to_string().contains("CRC"));
    Ok(())
}
