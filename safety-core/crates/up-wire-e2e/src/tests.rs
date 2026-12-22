// SPDX-License-Identifier: Apache-2.0
//! Unit tests for CRC-64/XZ, SHA-256, Data-ID derivation, 64-position replay window,
//! and E2E Profile 1 framing.

// Test-only: `unreachable!()` aborts a test whose precondition failed.
#![allow(clippy::unreachable)]

use crate::checksum::{encode_u64_big_endian, read_big_endian_field, sha256, Crc64Block, Crc64Xz};
use crate::data_id::{CanonicalEndpoint, DataId, DataIdTuple, MAX_TUPLE_OCTETS};
use crate::profile1::{
    E2eError, E2eProfile1, FrameKind, ProtectedHeader, ReplyDescriptor, ReplyExpectation,
};
use crate::{ReplayRefusal, ReplayRoute, ReplayWindow, SequenceStamp};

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
        Some(t) => t,
        None => unreachable!(),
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
        Some(v) => v,
        None => unreachable!(),
    };
    let id3 = match DataId::derive_from_wire_tag(1, pub_src, 0x8001, None) {
        Some(v) => v,
        None => unreachable!(),
    };
    assert_eq!(id1.raw, id2.raw);
    assert_eq!(id1.raw, id3.raw);
    assert_eq!(
        read_big_endian_field(&id1.to_big_endian(), 0, 4) as u32,
        id1.raw
    );

    // Fail-closed wire-tag and domain checks.
    assert!(!DataIdTuple::is_valid_wire_resource_domain(
        0, 0x8001, 0x8001, None
    ));
    assert!(!DataIdTuple::is_valid_wire_resource_domain(
        5, 0x8001, 0x8001, None
    ));
    assert!(DataIdTuple::from_wire_tag(0, pub_src, 0x8001, None).is_none());
    assert!(DataIdTuple::from_wire_tag(5, pub_src, 0x8001, None).is_none());
    assert!(DataIdTuple::from_wire_tag(1, pub_src, 0x8001, Some(pub_src)).is_none());
    assert!(DataIdTuple::for_publish(pub_src, 0x7fff).is_none());

    // Lone non-ASCII byte (0x80) and 129-byte authority rejected.
    let non_ascii = CanonicalEndpoint {
        authority: &[0x80],
        type_id: 1,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8000,
    };
    assert!(non_ascii.encode_bytes().is_none());
    let over_max = CanonicalEndpoint {
        authority: &[b'a'; 129],
        type_id: 1,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8000,
    };
    assert!(over_max.encode_bytes().is_none());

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
        Some(t) => t,
        None => unreachable!(),
    };
    let (buf, total) = max_tuple.materialize();
    assert_eq!(total, MAX_TUPLE_OCTETS);
    let expected_from_buf = DataId::from_digest(&sha256(&buf));
    assert_eq!(max_tuple.derive_id().raw, expected_from_buf.raw);
    assert!(DataId::derive_request(max_req_src, 0x0042, max_req_sink).is_some());
    assert!(DataId::derive_from_wire_tag(2, max_req_src, 0x0042, None).is_none());

    // Response and Notification typed constructors.
    let rsp_src = CanonicalEndpoint {
        authority: b"server.local",
        type_id: 20,
        instance_id: 2,
        major_version: 1,
        resource_id: 0x0042,
    };
    assert!(DataIdTuple::for_response(rsp_src, 0x0042).is_some());
    assert!(DataId::derive_response(rsp_src, 0x0042).is_some());
    let notif_sink = CanonicalEndpoint {
        authority: b"dst.local",
        type_id: 30,
        instance_id: 3,
        major_version: 1,
        resource_id: 0,
    };
    let notif_tuple = match DataIdTuple::for_notification(pub_src, 0x8001, notif_sink) {
        Some(t) => t,
        None => unreachable!(),
    };
    assert_eq!(notif_tuple.kind_tag(), 4);
    assert!(notif_tuple.sink().is_some());
    assert!(DataId::derive_notification(pub_src, 0x8001, notif_sink).is_some());
}

#[test]
fn replay_window_rw1_rules_and_monotonicity() {
    let w0 = ReplayWindow::start(10);
    assert_eq!(w0.floor(), 10);
    assert_eq!(w0.high(), 10);
    assert_eq!(w0.seen_mask(), u64::MAX);
    assert!(w0.is_seen(0));
    assert!(!w0.is_seen(64));

    // Crate-internal defensive monotonicity/bounds guards on slide and mark.
    let no_rewind = w0.slide(9);
    assert_eq!(no_rewind.floor(), 10);
    assert_eq!(no_rewind.high(), 10);
    assert_eq!(no_rewind.seen_mask(), u64::MAX);
    let no_rewind_eq = w0.slide(10);
    assert_eq!(no_rewind_eq.high(), 10);
    assert_eq!(no_rewind_eq.seen_mask(), u64::MAX);
    let no_oob_mark_low = w0.mark(9);
    assert_eq!(no_oob_mark_low.seen_mask(), u64::MAX);
    let no_oob_mark_high = w0.mark(11);
    assert_eq!(no_oob_mark_high.seen_mask(), u64::MAX);

    // Below floor refused.
    let d_floor = w0.judge(ReplayRoute::Topic, 9);
    assert!(matches!(d_floor.refusal, Some(ReplayRefusal::BelowFloor)));
    assert_eq!(d_floor.window.high(), 10);

    // Duplicate of start counter refused.
    let d_dup_start = w0.judge(ReplayRoute::Request, 10);
    assert!(matches!(
        d_dup_start.refusal,
        Some(ReplayRefusal::Duplicate)
    ));

    // Advance by 3 creates 2 holes (11, 12) and gap = true.
    let d_adv = w0.judge(ReplayRoute::Topic, 13);
    assert!(d_adv.refusal.is_none());
    assert!(d_adv.gap);
    assert_eq!(d_adv.lost, 0);
    assert_eq!(d_adv.window.floor(), 10);
    assert_eq!(d_adv.window.high(), 13);
    assert!(d_adv.window.is_missing(11));
    assert!(d_adv.window.is_missing(12));
    assert_eq!(d_adv.window.pending_holes(), 2);

    // Late topic refuses and marks; subsequent hit is duplicate.
    let d_late_topic = d_adv.window.judge(ReplayRoute::Topic, 11);
    assert!(matches!(
        d_late_topic.refusal,
        Some(ReplayRefusal::LateTopic)
    ));
    assert!(!d_late_topic.window.is_missing(11));
    let d_dup = d_late_topic.window.judge(ReplayRoute::Topic, 11);
    assert!(matches!(d_dup.refusal, Some(ReplayRefusal::Duplicate)));

    // Late request delivers once and marks; repeat is duplicate.
    let d_late_req = d_late_topic.window.judge(ReplayRoute::Request, 12);
    assert!(d_late_req.refusal.is_none());
    assert_eq!(d_late_req.window.pending_holes(), 0);
    let d_late_req_dup = d_late_req.window.judge(ReplayRoute::Request, 12);
    assert!(matches!(
        d_late_req_dup.refusal,
        Some(ReplayRefusal::Duplicate)
    ));

    // Jump > 64 evicts holes and adds distant loss.
    let d_jump = d_adv.window.judge(ReplayRoute::Request, 100);
    assert!(d_jump.refusal.is_none());
    assert!(d_jump.gap);
    assert_eq!(d_jump.window.high(), 100);
    // 2 evicted holes + (87 - 64) = 25.
    assert_eq!(d_jump.lost, 25);

    // History fold and refusal wire codes.
    let wf = w0.apply_history(ReplayRoute::Topic, &[13, 11, 12]);
    assert_eq!(wf.floor(), 10);
    assert_eq!(wf.high(), 13);
    assert_eq!(wf.pending_holes(), 0);
    assert_eq!(ReplayRefusal::Stale.wire_code(), Some(1));
    assert_eq!(ReplayRefusal::LateTopic.wire_code(), None);
    let stamp = match SequenceStamp::from_parts(7, 99, 0x1234_5678) {
        Some(s) => s,
        None => unreachable!(),
    };
    assert!(stamp.is_wire_valid());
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
    let hdr = match E2eProfile1::protect_origin(topic_id, 42, 1000, 0xabcd_ef01, false, payload) {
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
        hdr.stored_crc(),
        E2eProfile1::stored_crc(FrameKind::Topic, slice)
    );
    let stamp = match E2eProfile1::verify_serialized(FrameKind::Topic, topic_id, &declared, slice) {
        Ok(s) => s,
        Err(_) => unreachable!(),
    };
    assert_eq!(stamp.counter, 42);
    assert_eq!(stamp.incarnation, (1000u128 << 32) | 0xabcd_ef01u128);
    assert_eq!(hdr.stamp().counter, stamp.counter);
    assert_eq!(hdr.stamp().incarnation, stamp.incarnation);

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
    let req_hdr = match E2eProfile1::protect_origin(client_id, 5, 200, 99, true, b"req") {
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
        req_hdr.stored_crc(),
        E2eProfile1::stored_crc(FrameKind::Request, req_slice)
    );
    let req_stamp = match E2eProfile1::verify_serialized(
        FrameKind::Request,
        client_id,
        &[client_id],
        req_slice,
    ) {
        Ok(s) => s,
        Err(_) => unreachable!(),
    };

    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: req_stamp,
        result_code: 1,
        status_code: 3,
        refusal_code: 0,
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
        reply_hdr.stored_crc(),
        E2eProfile1::stored_crc(FrameKind::Response, reply_slice)
    );
    assert!(E2eProfile1::verify_serialized(
        FrameKind::Response,
        server_id,
        &[server_id],
        reply_slice
    )
    .is_ok());
    let expect_ok = ReplyExpectation {
        client_id,
        sent_stamp: req_stamp,
        outer_commstatus: 3,
    };
    assert!(E2eProfile1::echoes_request(&expect_ok, reply_slice));
    let expect_neg = ReplyExpectation {
        client_id,
        sent_stamp: req_stamp,
        outer_commstatus: -1,
    };
    assert!(!E2eProfile1::echoes_request(&expect_neg, reply_slice));
}
