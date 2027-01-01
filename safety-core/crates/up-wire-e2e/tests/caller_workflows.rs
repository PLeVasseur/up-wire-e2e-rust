// SPDX-License-Identifier: Apache-2.0
#![cfg(test)]

//! Caller workflows: how a downstream crate protects, verifies, frames, and
//! answers messages using E2E Profile 1 and `up_core::WireEnvelope`.

use std::collections::HashMap;
use up_core::wire::{decode_framed, encode_framed, WireCodec};
use up_core::{RefusalCode, UCode, UStatusCode, WireFormatId};
use up_wire_e2e::{
    AdmitError, CanonicalEndpoint, CoveredSpan, DataId, E2eEnvelope, E2eError, E2eProfile1,
    FrameKind, Incarnation, OriginKind, ProtectedHeader, RefusalKind, ReplayRefusal, ReplayRoute,
    ReplayWindow, ReplyDescriptor, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
    SlotExpectation, StartMillis, VerifiedPayload,
};

type TestResult = Result<(), Box<dyn core::error::Error>>;

fn frame(header: &ProtectedHeader, payload: &[u8]) -> Vec<u8> {
    [header.as_bytes(), payload].concat()
}

/// Minimal fixed-width big-endian `u64` codec for composing `encode_framed`/`decode_framed`.
struct U64BeCodec;

impl WireCodec for U64BeCodec {
    type Message = u64;

    fn wire_format(&self) -> WireFormatId {
        WireFormatId(1)
    }

    fn encode(&self, msg: &u64, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let bytes = msg.to_be_bytes();
        let dst = out.get_mut(..8).ok_or(UStatusCode::RESOURCE_EXHAUSTED)?;
        dst.copy_from_slice(&bytes);
        Ok(8)
    }

    fn decode_into(&self, bytes: &[u8], out: &mut u64) -> Result<(), UStatusCode> {
        let raw: [u8; 8] = bytes
            .try_into()
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        *out = u64::from_be_bytes(raw);
        Ok(())
    }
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

/// 6. Direct `up_core::wire::{encode_framed, decode_framed}` composition over
///    `E2eEnvelope` for Topic, Request, and Reply framing, plus tamper and
///    identity-refusal checks.
#[test]
fn wire_envelope_encode_and_decode_framed_roundtrip() -> TestResult {
    let source = CanonicalEndpoint {
        authority: b"veh.example",
        type_id: 0x2001,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8001,
    };
    let topic_id = DataId::derive_publish(source, 0x8001)?;
    let other_id = DataId::new(0x0bad_f00d);
    let declared = [topic_id, other_id];
    let epoch = Incarnation::from_start(StartMillis::new(4_000)?, 0x1357_2468);
    let stamp = SequenceStamp::new(SequenceCounter::new(77)?, epoch);

    // Topic framing (32 B header + 8 B payload = 40 B).
    let topic_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &declared, stamp);
    let mut wire = [0xffu8; 64];
    let len = encode_framed(&U64BeCodec, &topic_env, &0x0123_4567_89ab_cdef, &mut wire)?;
    assert_eq!(len, 40);
    // Unused trailing buffer bytes are zeroed by `encode_framed`.
    assert_eq!(&wire[len..], &[0u8; 24]);

    let mut out = 0u64;
    decode_framed(&U64BeCodec, &topic_env, &wire[..len], &mut out)?;
    assert_eq!(out, 0x0123_4567_89ab_cdef);

    // Direct E2E verification matches the exact stamp and payload.
    let verified =
        E2eProfile1::verify_serialized(FrameKind::Topic, topic_id, &declared, &wire[..len])?;
    assert_eq!(verified.stamp(), stamp);
    assert_eq!(verified.payload(), &0x0123_4567_89ab_cdefu64.to_be_bytes());

    // Identity mismatch and undeclared sender fail closed through `decode_framed`.
    let mismatch_env = E2eEnvelope::origin(OriginKind::Topic, other_id, &declared, stamp);
    assert_eq!(
        decode_framed(&U64BeCodec, &mismatch_env, &wire[..len], &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    let undeclared_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &[], stamp);
    assert_eq!(
        decode_framed(&U64BeCodec, &undeclared_env, &wire[..len], &mut out),
        Err(UStatusCode::PERMISSION_DENIED)
    );

    // Flipping any payload bit fails CRC-64/XZ with `DATA_LOSS`.
    let mut tampered = wire;
    tampered[35] ^= 0x80;
    assert_eq!(
        decode_framed(&U64BeCodec, &topic_env, &tampered[..len], &mut out),
        Err(UStatusCode::DATA_LOSS)
    );

    // Request framing (48 B header + 8 B payload = 56 B).
    let client_id = DataId::new(0xaaaa_bbbb);
    let req_declared = [client_id];
    let req_env = E2eEnvelope::origin(OriginKind::Request, client_id, &req_declared, stamp);
    let req_len = encode_framed(&U64BeCodec, &req_env, &0xfedc_ba98_7654_3210, &mut wire)?;
    assert_eq!(req_len, 56);
    let mut req_out = 0u64;
    decode_framed(&U64BeCodec, &req_env, &wire[..req_len], &mut req_out)?;
    assert_eq!(req_out, 0xfedc_ba98_7654_3210);

    // Reply framing (48 B header + 8 B payload = 56 B).
    let server_id = DataId::new(0xcccc_dddd);
    let reply_declared = [server_id];
    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: stamp,
        outcome: ReplyOutcome::Value,
    };
    let reply_env = E2eEnvelope::reply(reply_desc, &reply_declared);
    let reply_len = encode_framed(&U64BeCodec, &reply_env, &0xdead_beef_cafe_babe, &mut wire)?;
    assert_eq!(reply_len, 56);
    let mut reply_out = 0u64;
    decode_framed(&U64BeCodec, &reply_env, &wire[..reply_len], &mut reply_out)?;
    assert_eq!(reply_out, 0xdead_beef_cafe_babe);

    // Undersized output buffer fails closed with `RESOURCE_EXHAUSTED` and wipes `small`.
    let mut small = [0xaa; 35];
    assert_eq!(
        encode_framed(&U64BeCodec, &topic_env, &1u64, &mut small),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert_eq!(small, [0u8; 35]);
    Ok(())
}

/// 7. Native / shared-memory multi-span workflow: protect and verify non-contiguous
///    field spans in place with arbitrary alignment padding between spans.
#[test]
fn multi_span_native_padded_roundtrip() -> TestResult {
    let id = DataId::new(0x0a0b_0c0d);
    let declared = [id];
    let stamp = SequenceStamp::new(
        SequenceCounter::new(12)?,
        Incarnation::from_start(StartMillis::new(2_000)?, 0x55aa),
    );
    let spans = [
        CoveredSpan { offset: 4, len: 4 },
        CoveredSpan { offset: 12, len: 8 },
    ];
    let mut body = [0x00u8; 24];
    body[4..8].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    body[12..20].copy_from_slice(&0xfedc_ba98_7654_3210u64.to_le_bytes());

    let hdr = E2eProfile1::protect_origin_spans(OriginKind::Topic, id, stamp, &body, &spans)?;
    let mut wire = frame(&hdr, &body);

    // Arbitrary padding bytes outside the covered spans do not affect verification.
    wire[32] = 0xff;
    wire[32 + 9] = 0xaa;
    wire[32 + 23] = 0x55;
    let verified = E2eProfile1::verify_spans(FrameKind::Topic, id, &declared, &wire, &spans)?;
    assert_eq!(verified.span_count(), 2);
    assert_eq!(verified.span(0), Some(&0x1234_5678u32.to_le_bytes()[..]));
    assert_eq!(
        verified.span(1),
        Some(&0xfedc_ba98_7654_3210u64.to_le_bytes()[..])
    );

    // Flipping a single covered bit is caught.
    wire[32 + 15] ^= 0x01;
    assert_eq!(
        E2eProfile1::verify_spans(FrameKind::Topic, id, &declared, &wire, &spans),
        Err(E2eError::Corrupt)
    );
    Ok(())
}
