// SPDX-License-Identifier: Apache-2.0
//! Unit tests for CRC-64/XZ, SHA-256, Data-ID derivation, 64-position replay window,
//! and E2E Profile 1 framing.

// Test-only: `unreachable!()` aborts a test whose precondition failed.
#![allow(clippy::unreachable)]

use crate::checksum::{encode_u64_big_endian, read_big_endian_field, sha256, Crc64Block, Crc64Xz};
use crate::data_id::{
    CanonicalEndpoint, DataId, DataIdError, DataIdTuple, EndpointError, RouteResources,
    MAX_TUPLE_OCTETS,
};
use crate::profile1::{E2eError, E2eProfile1, FrameKind, OriginKind, ProtectedHeader};
use crate::{
    EchoError, Incarnation, RefusalKind, ReplayRefusal, ReplayRoute, ReplayWindow, ReplyDescriptor,
    ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp, StartMillis,
};
use up_core::{RefusalCode, UCode, UStatusCode};

fn counter(raw: u64) -> SequenceCounter {
    match SequenceCounter::new(raw) {
        Ok(counter) => counter,
        Err(_) => unreachable!(),
    }
}

fn stamp(raw: u64, start: u64, entropy: u32) -> SequenceStamp {
    match StartMillis::new(start) {
        Ok(start) => SequenceStamp::new(counter(raw), Incarnation::from_start(start, entropy)),
        Err(_) => unreachable!(),
    }
}

#[test]
fn crc64_xz_check_value_and_block() {
    assert_eq!(Crc64Xz::compute(b"123456789"), 0x995d_c9bb_df19_39fa);
    assert_eq!(Crc64Xz::compute(b""), 0x0000_0000_0000_0000);
    assert_eq!(
        Crc64Xz::compute_pair(b"1234", b"56789"),
        0x995d_c9bb_df19_39fa
    );

    let block = Crc64Block::seal(b"1234", b"56789");
    assert!(block.verify());
    assert_eq!(block.covered(), (&b"1234"[..], &b"56789"[..]));
    let (hdr, tag_bytes, body) = block.serialize();
    assert_eq!(hdr, b"1234");
    assert_eq!(body, b"56789");
    assert_eq!(read_big_endian_field(&tag_bytes, 0, 8) as u64, block.tag);
    assert_eq!(encode_u64_big_endian(block.tag), tag_bytes);
    let corrupted = Crc64Block {
        header: block.header,
        tag: block.tag ^ 1,
        payload: block.payload,
    };
    assert!(!corrupted.verify());
    assert!(Crc64Xz::single_octet_fault(b"abcd", b"abXd"));
    assert!(!Crc64Xz::single_octet_fault(b"abcd", b"abcd"));
    assert!(!Crc64Xz::single_octet_fault(b"abcd", b"aXXd"));
}

#[test]
fn sha256_nist_vectors() {
    let empty = sha256(b"");
    assert_eq!(
        empty,
        [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
            0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
            0x78, 0x52, 0xb8, 0x55
        ]
    );
    let abc = sha256(b"abc");
    assert_eq!(
        abc,
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad
        ]
    );
    // 56-byte two-block boundary vector.
    let two_block = sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
    assert_eq!(
        two_block,
        [
            0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e,
            0x60, 0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4,
            0x19, 0xdb, 0x06, 0xc1
        ]
    );
}

#[test]
fn data_id_tuple_derivation_and_domains() {
    let pub_src = CanonicalEndpoint {
        authority: b"veh.example",
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id: 0x8001,
    };
    let pub_tuple = match DataIdTuple::for_publish(pub_src, 0x8001) {
        Ok(t) => t,
        Err(_) => unreachable!(),
    };
    assert_eq!(pub_tuple.kind_tag(), 1);
    assert_eq!(pub_tuple.sender().authority_len(), 11);
    assert_eq!(pub_tuple.sender().authority_bytes(), b"veh.example");
    assert_eq!(
        pub_tuple.sender().field_octets(),
        [0x12, 0x34, 0x00, 0x01, 0x02, 0x80, 0x01]
    );
    assert_eq!(pub_tuple.route_octets(), [0x80, 0x01]);
    assert!(pub_tuple.sink().is_none());

    let id1 = pub_tuple.derive_id();
    let id2 = match DataId::derive_publish(pub_src, 0x8001) {
        Ok(v) => v,
        Err(_) => unreachable!(),
    };
    let id3 = match DataId::derive_from_wire_tag(1, pub_src, 0x8001, None) {
        Ok(v) => v,
        Err(_) => unreachable!(),
    };
    assert_eq!(id1.raw, id2.raw);
    assert_eq!(id1.raw, id3.raw);
    assert_eq!(
        read_big_endian_field(&id1.to_big_endian(), 0, 4) as u32,
        id1.raw
    );

    // Fail-closed wire-tag and domain checks.
    let topic_route = RouteResources {
        source: 0x8001,
        route: 0x8001,
        sink: None,
    };
    for tag in [0, 5] {
        assert_eq!(
            DataIdTuple::check_wire_resources(tag, topic_route),
            Err(DataIdError::UnknownKind)
        );
        assert_eq!(
            DataIdTuple::from_wire_tag(tag, pub_src, 0x8001, None),
            Err(DataIdError::UnknownKind)
        );
    }
    assert_eq!(
        DataIdTuple::from_wire_tag(1, pub_src, 0x8001, Some(pub_src)),
        Err(DataIdError::UnexpectedSink)
    );
    assert_eq!(
        DataIdTuple::for_publish(pub_src, 0x7fff),
        Err(DataIdError::RouteResource)
    );

    // Lone non-ASCII byte (0x80) and 129-byte authority rejected.
    let non_ascii = CanonicalEndpoint {
        authority: &[0x80],
        type_id: 1,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8000,
    };
    assert_eq!(
        non_ascii.encode_bytes(),
        Err(EndpointError::AuthorityNotAscii)
    );
    let over_max = CanonicalEndpoint {
        authority: &[b'a'; 129],
        type_id: 1,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8000,
    };
    assert_eq!(
        over_max.encode_bytes(),
        Err(EndpointError::AuthorityTooLong)
    );

    // Exact 292-byte maximum tuple boundary (128B source + 128B sink).
    let max_req_src = CanonicalEndpoint {
        authority: &[b's'; 128],
        type_id: 10,
        instance_id: 1,
        major_version: 1,
        resource_id: 0,
    };
    let max_req_sink = CanonicalEndpoint {
        authority: &[b'd'; 128],
        type_id: 20,
        instance_id: 2,
        major_version: 1,
        resource_id: 0x0042,
    };
    let max_tuple = match DataIdTuple::for_request(max_req_src, 0x0042, max_req_sink) {
        Ok(t) => t,
        Err(_) => unreachable!(),
    };
    let bytes = max_tuple.materialize();
    assert_eq!(bytes.as_bytes().len(), MAX_TUPLE_OCTETS);
    let expected_from_buf = DataId::from_digest(&sha256(bytes.as_bytes()));
    assert_eq!(max_tuple.derive_id().raw, expected_from_buf.raw);
    assert!(DataId::derive_request(max_req_src, 0x0042, max_req_sink).is_ok());
    assert_eq!(
        DataId::derive_from_wire_tag(2, max_req_src, 0x0042, None),
        Err(DataIdError::MissingSink)
    );

    // Response and Notification typed constructors.
    let rsp_src = CanonicalEndpoint {
        authority: b"server.local",
        type_id: 20,
        instance_id: 2,
        major_version: 1,
        resource_id: 0x0042,
    };
    assert!(DataIdTuple::for_response(rsp_src, 0x0042).is_ok());
    assert!(DataId::derive_response(rsp_src, 0x0042).is_ok());
    let notif_sink = CanonicalEndpoint {
        authority: b"dst.local",
        type_id: 30,
        instance_id: 3,
        major_version: 1,
        resource_id: 0,
    };
    let notif_tuple = match DataIdTuple::for_notification(pub_src, 0x8001, notif_sink) {
        Ok(t) => t,
        Err(_) => unreachable!(),
    };
    assert_eq!(notif_tuple.kind_tag(), 4);
    assert!(notif_tuple.sink().is_some());
    assert!(DataId::derive_notification(pub_src, 0x8001, notif_sink).is_ok());
}

#[test]
fn replay_window_rw1_rules_and_monotonicity() {
    let start = || ReplayWindow::start(counter(10));
    let mut w = start();
    assert_eq!((w.floor(), w.high()), (counter(10), counter(10)));
    assert_eq!(w.seen_mask(), u64::MAX);
    assert!(w.is_seen(0));
    assert!(!w.is_seen(64));

    // Crate-internal guards on slide and mark: no rewind, no out-of-range mark.
    for refused in [9, 10] {
        w.slide(refused);
        assert_eq!(w, start());
    }
    for refused in [9, 11] {
        w.mark(refused);
        assert_eq!(w, start());
    }

    // Below the floor, and the start counter itself: refused, unchanged.
    let below = w.judge(ReplayRoute::Topic, counter(9));
    assert_eq!(below, Err(ReplayRefusal::BelowFloor));
    let again = w.judge(ReplayRoute::Request, counter(10));
    assert_eq!(again, Err(ReplayRefusal::Duplicate));
    assert_eq!(w, start());

    // Advance by 3 creates 2 holes (11, 12) and a gap.
    let advance = w.judge(ReplayRoute::Topic, counter(13));
    assert!(advance.is_ok_and(|d| d.gap && d.lost == 0));
    assert_eq!((w.floor(), w.high()), (counter(10), counter(13)));
    assert!(w.is_missing(counter(11)));
    assert!(w.is_missing(counter(12)));
    assert_eq!(w.pending_holes(), 2);

    // Late topic refuses and marks; the next hit is a duplicate.
    let late = w.judge(ReplayRoute::Topic, counter(11));
    assert_eq!(late, Err(ReplayRefusal::LateTopic));
    assert_eq!(w.high(), counter(13));
    assert!(!w.is_missing(counter(11)));
    let repeat = w.judge(ReplayRoute::Topic, counter(11));
    assert_eq!(repeat, Err(ReplayRefusal::Duplicate));

    // Late request delivers once and marks; the repeat is a duplicate.
    let late = w.judge(ReplayRoute::Request, counter(12));
    assert!(late.is_ok_and(|d| !d.gap && d.lost == 0));
    assert_eq!(w.pending_holes(), 0);
    let repeat = w.judge(ReplayRoute::Request, counter(12));
    assert_eq!(repeat, Err(ReplayRefusal::Duplicate));

    // A jump past the window evicts 2 holes and adds 87 - 64 distant losses.
    let mut jumped = start();
    jumped.apply_history(ReplayRoute::Topic, &[counter(13)]);
    let jump = jumped.judge(ReplayRoute::Request, counter(100));
    assert!(jump.is_ok_and(|d| d.gap && d.lost == 25));
    assert_eq!(jumped.high(), counter(100));
    let ancient = jumped.judge(ReplayRoute::Request, counter(36));
    assert_eq!(ancient, Err(ReplayRefusal::OutOfWindow));

    // History fold and refusal kinds.
    let mut folded = start();
    folded.apply_history(ReplayRoute::Topic, &[counter(13), counter(11), counter(12)]);
    assert_eq!((folded.floor(), folded.high()), (counter(10), counter(13)));
    assert_eq!(folded.pending_holes(), 0);
    let kind = ReplayRefusal::Stale.refusal_kind();
    assert_eq!(kind.map(RefusalKind::wire_code), Some(1));
    assert_eq!(ReplayRefusal::LateTopic.refusal_kind(), None);
}

fn assemble(header: &ProtectedHeader, payload: &[u8], out: &mut [u8]) -> usize {
    let head = header.as_bytes();
    let mut i = 0usize;
    while let Some(&b) = head.get(i) {
        if let Some(slot) = out.get_mut(i) {
            *slot = b;
        }
        i = i.saturating_add(1);
    }
    let mut j = 0usize;
    while let Some(&b) = payload.get(j) {
        if let Some(slot) = out.get_mut(i.saturating_add(j)) {
            *slot = b;
        }
        j = j.saturating_add(1);
    }
    i.saturating_add(j)
}

#[test]
fn profile1_topic_request_and_reply_roundtrip() {
    let topic_id = DataId::new(0x1122_3344);
    let declared = [DataId::new(0xdead_beef), topic_id];
    let payload = b"hello-e2e";
    let hdr = match E2eProfile1::protect_origin(
        OriginKind::Topic,
        topic_id,
        stamp(42, 1000, 0xabcd_ef01),
        payload,
    ) {
        Ok(h) => h,
        Err(_) => unreachable!(),
    };
    assert!(matches!(hdr.frame_kind(), FrameKind::Topic));
    assert_eq!(hdr.byte_len(), 32);
    assert_eq!(hdr.as_bytes().len(), 32);
    assert_eq!(hdr.data_id().raw, topic_id.raw);
    assert_eq!(hdr.declared_extent(), 32 + payload.len() as u32);
    let mut frame = [0u8; 64];
    let len = assemble(&hdr, payload, &mut frame);
    let slice = match frame.get(..len) {
        Some(s) => s,
        None => unreachable!(),
    };
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Topic, slice),
        Some(hdr.stored_crc())
    );
    let verified =
        match E2eProfile1::verify_serialized(FrameKind::Topic, topic_id, &declared, slice) {
            Ok(s) => s,
            Err(_) => unreachable!(),
        };
    assert_eq!(verified.payload(), payload);
    assert_eq!(verified.data_id(), topic_id);
    assert_eq!(verified.stamp(), stamp(42, 1000, 0xabcd_ef01));
    assert_eq!(
        verified.stamp().incarnation.get(),
        (1000 << 32) | 0xabcd_ef01
    );
    assert_eq!(hdr.stamp(), verified.stamp());
    assert_eq!(verified.reply_outcome(), None);

    // Corruption takes precedence over identity faults.
    if let Some(slot) = frame.get_mut(35) {
        *slot ^= 0x01;
    }
    let corrupt_slice = match frame.get(..len) {
        Some(s) => s,
        None => unreachable!(),
    };
    assert!(matches!(
        E2eProfile1::verify_serialized(FrameKind::Topic, DataId::new(0), &[], corrupt_slice),
        Err(E2eError::Corrupt)
    ));

    // Request + reply round-trip and echo verification.
    let server_id = DataId::new(0x5566_7788);
    let client_id = DataId::new(0x99aa_bbcc);
    let req_hdr = match E2eProfile1::protect_origin(
        OriginKind::Request,
        client_id,
        stamp(5, 200, 99),
        b"req",
    ) {
        Ok(h) => h,
        Err(_) => unreachable!(),
    };
    assert!(matches!(req_hdr.frame_kind(), FrameKind::Request));
    assert_eq!(req_hdr.byte_len(), 48);
    let req_len = assemble(&req_hdr, b"req", &mut frame);
    let req_slice = match frame.get(..req_len) {
        Some(s) => s,
        None => unreachable!(),
    };
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Request, req_slice),
        Some(req_hdr.stored_crc())
    );
    let req_stamp = match E2eProfile1::verify_serialized(
        FrameKind::Request,
        client_id,
        &[client_id],
        req_slice,
    ) {
        Ok(s) => s.stamp(),
        Err(_) => unreachable!(),
    };

    let refused = match RefusalCode::from_code(UCode::InvalidArgument) {
        Some(code) => code,
        None => unreachable!(),
    };
    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: req_stamp,
        outcome: ReplyOutcome::Failed(refused),
    };
    let reply_hdr = match E2eProfile1::protect_reply(&reply_desc, b"rsp") {
        Ok(h) => h,
        Err(_) => unreachable!(),
    };
    assert!(matches!(reply_hdr.frame_kind(), FrameKind::Response));
    assert_eq!(reply_hdr.byte_len(), 48);
    let reply_len = assemble(&reply_hdr, b"rsp", &mut frame);
    let reply_slice = match frame.get(..reply_len) {
        Some(s) => s,
        None => unreachable!(),
    };
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Response, reply_slice),
        Some(reply_hdr.stored_crc())
    );
    let answer = match E2eProfile1::verify_serialized(
        FrameKind::Response,
        server_id,
        &[server_id],
        reply_slice,
    ) {
        Ok(v) => v,
        Err(_) => unreachable!(),
    };
    assert_eq!(answer.payload(), b"rsp");
    assert_eq!(answer.reply_outcome(), Some(ReplyOutcome::Failed(refused)));
    let expected = ReplyExpectation {
        client_id,
        sent_stamp: req_stamp,
        outer_commstatus: UStatusCode::from_raw(3),
    };
    assert_eq!(answer.check_echo(&expected), Ok(()));
    let other_client = ReplyExpectation {
        client_id: server_id,
        ..expected
    };
    assert_eq!(
        answer.check_echo(&other_client),
        Err(EchoError::ClientMismatch)
    );
    let other_call = ReplyExpectation {
        sent_stamp: stamp(6, 200, 99),
        ..expected
    };
    assert_eq!(
        answer.check_echo(&other_call),
        Err(EchoError::StampMismatch)
    );
    // The outer status is compared as received: 65539 does not wrap to 3.
    for outer in [-1, 0, 65539] {
        let other_status = ReplyExpectation {
            outer_commstatus: UStatusCode::from_raw(outer),
            ..expected
        };
        assert_eq!(
            answer.check_echo(&other_status),
            Err(EchoError::StatusMismatch)
        );
    }
    assert_eq!(verified_kind_error(&expected), Err(EchoError::NotAResponse));
}

/// A verified topic frame never answers a request.
fn verified_kind_error(expected: &ReplyExpectation) -> Result<(), EchoError> {
    let id = DataId::new(1);
    let header = match E2eProfile1::protect_origin(OriginKind::Topic, id, stamp(1, 1, 1), &[]) {
        Ok(h) => h,
        Err(_) => unreachable!(),
    };
    match E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], header.as_bytes()) {
        Ok(v) => v.check_echo(expected),
        Err(_) => unreachable!(),
    }
}
