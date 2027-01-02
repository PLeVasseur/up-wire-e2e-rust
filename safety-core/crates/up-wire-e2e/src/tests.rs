// SPDX-License-Identifier: Apache-2.0
//! Unit tests for CRC-64/XZ, SHA-256, Data-ID derivation, 64-position replay window,
//! E2E Profile 1 framing, and [`crate::E2eEnvelope`].

use crate::checksum::{
    encode_u64_big_endian, read_big_endian_field, sha256, u128_low_u32, u128_low_u64, Crc64Block,
    Crc64Xz, SHA256_MAX_BYTES,
};
use crate::data_id::{
    CanonicalEndpoint, DataId, DataIdError, DataIdTuple, EndpointError, RouteResources,
    MAX_TUPLE_OCTETS,
};
use crate::profile1::{CoveredSpan, E2eError, E2eProfile1, FrameKind, OriginKind, ProtectedHeader};
use crate::{
    E2eEnvelope, EchoError, Incarnation, RefusalKind, ReplayRefusal, ReplayRoute, ReplayWindow,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp, StartMillis,
};
use up_core::{RefusalCode, UCode, UStatusCode, WireEnvelope};

fn counter(raw: u64) -> SequenceCounter {
    SequenceCounter::new(raw).expect("valid 48-bit sequence counter")
}

fn stamp(raw: u64, start: u64, entropy: u32) -> SequenceStamp {
    let start = StartMillis::new(start).expect("valid 48-bit start millis");
    SequenceStamp::new(counter(raw), Incarnation::from_start(start, entropy))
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
    assert_eq!(
        u128_low_u64(read_big_endian_field(&tag_bytes, 0, 8)),
        block.tag
    );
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
fn sha256_nist_vectors_and_length_bound() {
    assert_eq!(SHA256_MAX_BYTES, (1u64 << 61) - 1);
    assert_eq!(SHA256_MAX_BYTES.checked_mul(8), Some(u64::MAX - 7));
    assert_eq!((SHA256_MAX_BYTES + 1).checked_mul(8), None);

    let empty = sha256(b"").expect("empty fits");
    assert_eq!(
        empty,
        [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
            0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
            0x78, 0x52, 0xb8, 0x55
        ]
    );
    let abc = sha256(b"abc").expect("abc fits");
    assert_eq!(
        abc,
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad
        ]
    );
    // 56-byte two-block boundary vector.
    let two_block =
        sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").expect("56B fits");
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
    let pub_tuple = DataIdTuple::for_publish(pub_src, 0x8001).expect("publish tuple");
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
    let id2 = DataId::derive_publish(pub_src, 0x8001).expect("derive publish");
    let id3 = DataId::derive_from_wire_tag(1, pub_src, 0x8001, None).expect("derive tag");
    assert_eq!(id1.raw, id2.raw);
    assert_eq!(id1.raw, id3.raw);
    assert_eq!(
        u128_low_u32(read_big_endian_field(&id1.to_big_endian(), 0, 4)),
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

    // Canonical authority grammar checks (matching E2E.authority / up_core host rules).
    for valid in [
        &b""[..],
        b"veh.example",
        b"vcu-01_a~z.local",
        b"[2001:0db8:0000:0000:0000:0000:0000:0001]",
        b"[0000:0000:0000:0000:0000:0000:0000:0001]",
        b"[v1.abc:123]",
        b"[vf0.a-b_c.~!$&'()*+,;=:]",
    ] {
        let ep = CanonicalEndpoint {
            authority: valid,
            ..pub_src
        };
        assert!(ep.encode_bytes().is_ok(), "expected valid authority");
    }
    for invalid in [
        &b"Upper.Case"[..],
        b"foo\0bar",
        b"*",
        b"a/b",
        b"bad host",
        b"[::1]",
        b"[2001:db8::1]",
        b"[2001:0DB8:0000:0000:0000:0000:0000:0001]",
        b"[v1.ABC]",
        b"[V1.abc]",
        b"[v.abc]",
        b"[v1.]",
        b"[]",
        b"[unclosed",
        b"unopened]",
    ] {
        let ep = CanonicalEndpoint {
            authority: invalid,
            ..pub_src
        };
        assert_eq!(
            ep.encode_bytes(),
            Err(EndpointError::InvalidAuthority),
            "expected InvalidAuthority"
        );
    }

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
    let max_tuple =
        DataIdTuple::for_request(max_req_src, 0x0042, max_req_sink).expect("max request tuple");
    let bytes = max_tuple.materialize();
    assert_eq!(bytes.as_bytes().len(), MAX_TUPLE_OCTETS);
    let expected_from_buf = DataId::from_digest(&sha256(bytes.as_bytes()).expect("292B fits"));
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
    let notif_tuple =
        DataIdTuple::for_notification(pub_src, 0x8001, notif_sink).expect("notification tuple");
    assert_eq!(notif_tuple.kind_tag(), 4);
    assert!(notif_tuple.sink().is_some());
    assert!(DataId::derive_notification(pub_src, 0x8001, notif_sink).is_ok());
}

#[test]
fn data_id_rejects_malformed_ipv6_separator() {
    let valid_ipv6 = *b"[2001:0db8:0000:0000:0000:0000:0000:0001]";
    let base = CanonicalEndpoint {
        authority: &valid_ipv6,
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id: 0x8001,
    };
    assert!(base.encode_bytes().is_ok());
    assert!(DataIdTuple::for_publish(base, 0x8001).is_ok());

    // Expanded canonical IPv6 inside brackets has 7 colon separators at indices
    // 5, 10, 15, 20, 25, 30, and 35 of the bracketed 41-octet literal.
    for sep_idx in [5usize, 10, 15, 20, 25, 30, 35] {
        for bad_sep in *b"-.0a; " {
            let mut malformed = valid_ipv6;
            if let Some(slot) = malformed.get_mut(sep_idx) {
                *slot = bad_sep;
            }
            let ep = CanonicalEndpoint {
                authority: &malformed,
                ..base
            };
            assert_eq!(ep.encode_bytes(), Err(EndpointError::InvalidAuthority));
            assert_eq!(
                DataIdTuple::for_publish(ep, 0x8001),
                Err(DataIdError::Source(EndpointError::InvalidAuthority))
            );
        }
    }

    let all_dashes = CanonicalEndpoint {
        authority: b"[2001-0db8-0000-0000-0000-0000-0000-0001]",
        ..base
    };
    assert_eq!(
        all_dashes.encode_bytes(),
        Err(EndpointError::InvalidAuthority)
    );
    assert_eq!(
        DataIdTuple::for_publish(all_dashes, 0x8001),
        Err(DataIdError::Source(EndpointError::InvalidAuthority))
    );
}

#[test]
fn data_id_rejects_invalid_ipvfuture_version() {
    let base = CanonicalEndpoint {
        authority: b"",
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id: 0x8001,
    };

    // Positive controls: single- and multi-digit lowercase hexadecimal versions.
    for valid in [&b"[v0.a]"[..], b"[v1.abc:123]", b"[vf0a9.tail-1_2~3:4]"] {
        let ep = CanonicalEndpoint {
            authority: valid,
            ..base
        };
        assert!(ep.encode_bytes().is_ok());
        assert!(DataIdTuple::for_publish(ep, 0x8001).is_ok());
    }

    // Invalid version octets after the first lowercase hex digit, invalid first
    // version octets, and literals missing the '.' separator.
    for invalid in [
        &b"[v1g.abc]"[..],
        b"[v1A.abc]",
        b"[v1F.abc]",
        b"[v1-.abc]",
        b"[v1:.abc]",
        b"[v1z0.abc]",
        b"[v01g.abc]",
        b"[v1 .abc]",
        b"[vg.abc]",
        b"[vA.abc]",
        b"[v-.abc]",
        b"[v1abc]",
        b"[v10]",
    ] {
        let ep = CanonicalEndpoint {
            authority: invalid,
            ..base
        };
        assert_eq!(ep.encode_bytes(), Err(EndpointError::InvalidAuthority));
        assert_eq!(
            DataIdTuple::for_publish(ep, 0x8001),
            Err(DataIdError::Source(EndpointError::InvalidAuthority))
        );
    }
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
    let hdr = E2eProfile1::protect_origin(
        OriginKind::Topic,
        topic_id,
        stamp(42, 1000, 0xabcd_ef01),
        payload,
    )
    .expect("protect topic");
    assert!(matches!(hdr.frame_kind(), FrameKind::Topic));
    assert_eq!(hdr.byte_len(), 32);
    assert_eq!(hdr.as_bytes().len(), 32);
    assert_eq!(hdr.data_id().raw, topic_id.raw);
    assert_eq!(
        u64::from(hdr.declared_extent()),
        32u64.saturating_add(payload.len() as u64)
    );
    let mut frame = [0u8; 64];
    let len = assemble(&hdr, payload, &mut frame);
    let slice = &frame[..len];
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Topic, slice),
        Some(hdr.stored_crc())
    );
    let verified = E2eProfile1::verify_serialized(FrameKind::Topic, topic_id, &declared, slice)
        .expect("verify topic");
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
    frame[35] ^= 0x01;
    let corrupt_slice = &frame[..len];
    assert!(matches!(
        E2eProfile1::verify_serialized(FrameKind::Topic, DataId::new(0), &[], corrupt_slice),
        Err(E2eError::Corrupt)
    ));

    // Request + reply round-trip and echo verification.
    let server_id = DataId::new(0x5566_7788);
    let client_id = DataId::new(0x99aa_bbcc);
    let req_hdr =
        E2eProfile1::protect_origin(OriginKind::Request, client_id, stamp(5, 200, 99), b"req")
            .expect("protect request");
    assert!(matches!(req_hdr.frame_kind(), FrameKind::Request));
    assert_eq!(req_hdr.byte_len(), 48);
    let req_len = assemble(&req_hdr, b"req", &mut frame);
    let req_slice = &frame[..req_len];
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Request, req_slice),
        Some(req_hdr.stored_crc())
    );
    let req_stamp =
        E2eProfile1::verify_serialized(FrameKind::Request, client_id, &[client_id], req_slice)
            .expect("verify request")
            .stamp();

    let refused = RefusalCode::from_code(UCode::InvalidArgument).expect("refusal code");
    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: req_stamp,
        outcome: ReplyOutcome::Failed(refused),
    };
    let reply_hdr = E2eProfile1::protect_reply(&reply_desc, b"rsp").expect("protect reply");
    assert!(matches!(reply_hdr.frame_kind(), FrameKind::Response));
    assert_eq!(reply_hdr.byte_len(), 48);
    let reply_len = assemble(&reply_hdr, b"rsp", &mut frame);
    let reply_slice = &frame[..reply_len];
    assert_eq!(
        E2eProfile1::stored_crc(FrameKind::Response, reply_slice),
        Some(reply_hdr.stored_crc())
    );
    let answer =
        E2eProfile1::verify_serialized(FrameKind::Response, server_id, &[server_id], reply_slice)
            .expect("verify reply");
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

#[test]
fn e2e_error_status_codes_and_envelope_edges() {
    for err in [
        E2eError::Corrupt,
        E2eError::UndeclaredId,
        E2eError::IdentityMismatch,
        E2eError::ExtentOverflow,
        E2eError::CounterOutOfRange,
        E2eError::StartOutOfRange,
        E2eError::IncarnationOutOfRange,
        E2eError::InvalidResultCode,
        E2eError::InvalidStatusCode,
        E2eError::InvalidRefusalCode,
        E2eError::InvalidSpan,
    ] {
        assert!(!err.to_status_code().is_ok());
    }
    let id = DataId::new(0x42);
    let declared = [id];
    let env = E2eEnvelope::origin(OriginKind::Topic, id, &declared, stamp(1, 2, 3));
    assert_eq!(env.header_len(), 32);
    assert_eq!(env.trailer_len(), 0);
    assert_eq!(env.declared(), &declared);
    // Wrong header size or nonzero trailer fails closed.
    let mut short_hdr = [0u8; 31];
    let mut empty_tail = [];
    assert_eq!(
        env.seal(&mut short_hdr, b"x", &mut empty_tail),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    let mut good_hdr = [0u8; 32];
    let mut bad_tail = [0u8; 1];
    assert_eq!(
        env.seal(&mut good_hdr, b"x", &mut bad_tail),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
}

/// A verified topic frame never answers a request.
fn verified_kind_error(expected: &ReplyExpectation) -> Result<(), EchoError> {
    let id = DataId::new(1);
    let header = E2eProfile1::protect_origin(OriginKind::Topic, id, stamp(1, 1, 1), &[])
        .expect("protect topic");
    let verified = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], header.as_bytes())
        .expect("verify topic");
    verified.check_echo(expected)
}

#[test]
fn profile1_multi_span_adjacent_matches_contiguous_vectors() {
    let topic_id = DataId::new(0x1122_3344);
    let client_id = DataId::new(0x99aa_bbcc);
    let server_id = DataId::new(0x5566_7788);
    let st = stamp(42, 1000, 0xabcd_ef01);
    let payload = b"123456789";

    // Every 2-way adjacent split across Topic, Request, and Response yields byte-identical headers.
    let contiguous_topic =
        E2eProfile1::protect_origin(OriginKind::Topic, topic_id, st, payload).expect("topic");
    let contiguous_req =
        E2eProfile1::protect_origin(OriginKind::Request, client_id, st, payload).expect("req");
    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: st,
        outcome: ReplyOutcome::Value,
    };
    let contiguous_rsp = E2eProfile1::protect_reply(&reply_desc, payload).expect("rsp");

    for split in 0..=payload.len() {
        let spans = [
            CoveredSpan {
                offset: 0,
                len: split,
            },
            CoveredSpan {
                offset: split,
                len: payload.len() - split,
            },
        ];

        let h_topic =
            E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, payload, &spans)
                .expect("topic spans");
        assert_eq!(h_topic.as_bytes(), contiguous_topic.as_bytes());
        assert_eq!(h_topic.stored_crc(), contiguous_topic.stored_crc());

        let mut frame = [0u8; 64];
        let len = assemble(&h_topic, payload, &mut frame);
        let slice = &frame[..len];
        // Cross-verify contiguous <-> multi-span.
        let v_contig =
            E2eProfile1::verify_serialized(FrameKind::Topic, topic_id, &[topic_id], slice)
                .expect("contig verify");
        assert_eq!(v_contig.payload(), payload);
        let v_spans =
            E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], slice, &spans)
                .expect("span verify");
        assert_eq!(v_spans.span_count(), 2);
        assert_eq!(v_spans.span(0), Some(&payload[..split]));
        assert_eq!(v_spans.span(1), Some(&payload[split..]));
        assert_eq!(v_spans.span(2), None);

        let h_req =
            E2eProfile1::protect_origin_spans(OriginKind::Request, client_id, st, payload, &spans)
                .expect("req spans");
        assert_eq!(h_req.as_bytes(), contiguous_req.as_bytes());
        assert_eq!(h_req.stored_crc(), contiguous_req.stored_crc());
        let rlen = assemble(&h_req, payload, &mut frame);
        let v_req = E2eProfile1::verify_spans(
            FrameKind::Request,
            client_id,
            &[client_id],
            &frame[..rlen],
            &spans,
        )
        .expect("req span verify");
        assert_eq!(v_req.stamp(), st);
        assert_eq!(v_req.span(0), Some(&payload[..split]));
        assert_eq!(v_req.span(1), Some(&payload[split..]));

        let h_rsp =
            E2eProfile1::protect_reply_spans(&reply_desc, payload, &spans).expect("rsp spans");
        assert_eq!(h_rsp.as_bytes(), contiguous_rsp.as_bytes());
        assert_eq!(h_rsp.stored_crc(), contiguous_rsp.stored_crc());
        let slen = assemble(&h_rsp, payload, &mut frame);
        let v_rsp = E2eProfile1::verify_spans(
            FrameKind::Response,
            server_id,
            &[server_id],
            &frame[..slen],
            &spans,
        )
        .expect("rsp span verify");
        assert_eq!(v_rsp.reply_outcome(), Some(ReplyOutcome::Value));
        assert_eq!(
            v_rsp.check_echo(&ReplyExpectation {
                client_id,
                sent_stamp: st,
                outer_commstatus: UStatusCode::OK,
            }),
            Ok(())
        );
    }

    // 3-way adjacent split and empty spans also match contiguous headers.
    let tri = [
        CoveredSpan { offset: 0, len: 2 },
        CoveredSpan { offset: 2, len: 3 },
        CoveredSpan { offset: 5, len: 4 },
    ];
    let h_tri = E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, payload, &tri)
        .expect("tri spans");
    assert_eq!(h_tri.as_bytes(), contiguous_topic.as_bytes());

    let empty_contig =
        E2eProfile1::protect_origin(OriginKind::Topic, topic_id, st, b"").expect("empty contig");
    let empty_none = E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, b"", &[])
        .expect("empty spans");
    let empty_zero = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        topic_id,
        st,
        b"",
        &[CoveredSpan { offset: 0, len: 0 }],
    )
    .expect("zero span");
    assert_eq!(empty_none.as_bytes(), empty_contig.as_bytes());
    assert_eq!(empty_zero.as_bytes(), empty_contig.as_bytes());
}

#[test]
fn profile1_multi_span_non_adjacent_ignores_padding_and_catches_every_bit_flip() {
    let topic_id = DataId::new(0x2233_4455);
    let client_id = DataId::new(0x6677_8899);
    let server_id = DataId::new(0xaabb_ccdd);
    let declared = [topic_id, client_id, server_id];
    let st = stamp(99, 5000, 0x1357_2468);

    // 28-byte physical payload:
    //   [0..4)   leading alignment gap (padding)
    //   [4..8)   span 0 (covered)
    //   [8..12)  internal padding gap
    //   [12..18) span 1 (covered)
    //   [18..20) internal padding gap
    //   [20..24) span 2 (covered)
    //   [24..28) trailing padding gap
    let mut payload = [0u8; 28];
    payload[0..4].copy_from_slice(&[0xaa, 0xbb, 0xcc, 0xdd]);
    payload[4..8].copy_from_slice(b"SPAN");
    payload[8..12].copy_from_slice(&[0xde, 0xad, 0xbe, 0xef]);
    payload[12..18].copy_from_slice(b"MIDDLE");
    payload[18..20].copy_from_slice(&[0x11, 0x22]);
    payload[20..24].copy_from_slice(b"TAIL");
    payload[24..28].copy_from_slice(&[0xfe, 0xed, 0xfa, 0xce]);

    let spans = [
        CoveredSpan { offset: 4, len: 4 },
        CoveredSpan { offset: 12, len: 6 },
        CoveredSpan { offset: 20, len: 4 },
    ];
    let padding_ranges = [0..4usize, 8..12, 18..20, 24..28];
    let covered_ranges = [4..8usize, 12..18, 20..24];

    let hdr = E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, &payload, &spans)
        .expect("protect non-adjacent topic");
    assert_eq!(hdr.declared_extent(), 32 + 28);

    // Independent mathematical reference CRC over front ++ span0 ++ span1 ++ span2.
    let expected_crc = Crc64Xz::initial()
        .update(&hdr.as_bytes()[..24])
        .update(b"SPAN")
        .update(b"MIDDLE")
        .update(b"TAIL")
        .finalize();
    assert_eq!(hdr.stored_crc(), expected_crc);

    let mut frame = [0u8; 60];
    let len = assemble(&hdr, &payload, &mut frame);
    assert_eq!(len, 60);

    let verified = E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &declared, &frame, &spans)
        .expect("verify non-adjacent");
    assert_eq!(verified.frame_kind(), FrameKind::Topic);
    assert_eq!(verified.data_id(), topic_id);
    assert_eq!(verified.stamp(), st);
    assert_eq!(verified.reply_outcome(), None);
    assert_eq!(verified.span_count(), 3);
    assert_eq!(verified.span(0), Some(&b"SPAN"[..]));
    assert_eq!(verified.span(1), Some(&b"MIDDLE"[..]));
    assert_eq!(verified.span(2), Some(&b"TAIL"[..]));
    assert_eq!(verified.span(3), None);

    // Arbitrary padding mutations leave both protect CRC and verify verdict untouched.
    for pad_fill in [0x00u8, 0xff, 0x5a, 0xa5] {
        let mut alt_payload = payload;
        let mut alt_frame = frame;
        for range in &padding_ranges {
            for pos in range.clone() {
                alt_payload[pos] = pad_fill;
                alt_frame[32 + pos] = pad_fill;
            }
        }
        let alt_hdr = E2eProfile1::protect_origin_spans(
            OriginKind::Topic,
            topic_id,
            st,
            &alt_payload,
            &spans,
        )
        .expect("protect alt padding");
        assert_eq!(alt_hdr.as_bytes(), hdr.as_bytes());
        let alt_v =
            E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &declared, &alt_frame, &spans)
                .expect("verify alt padding");
        assert_eq!(alt_v.span(0), Some(&b"SPAN"[..]));
        assert_eq!(alt_v.span(1), Some(&b"MIDDLE"[..]));
        assert_eq!(alt_v.span(2), Some(&b"TAIL"[..]));
    }

    // Mutating each individual padding byte still passes.
    for range in &padding_ranges {
        for pos in range.clone() {
            let mut alt_frame = frame;
            alt_frame[32 + pos] ^= 0xff;
            assert!(
                E2eProfile1::check_integrity_spans(FrameKind::Topic, &alt_frame, &spans).is_ok()
            );
            assert!(E2eProfile1::verify_spans(
                FrameKind::Topic,
                topic_id,
                &declared,
                &alt_frame,
                &spans
            )
            .is_ok());
        }
    }

    // Flipping ANY 1 bit in ANY header byte or ANY covered span byte MUST fail with Corrupt.
    for hdr_pos in 0..32usize {
        for bit in 0..8u8 {
            let mut bad = frame;
            bad[hdr_pos] ^= 1u8 << bit;
            assert_eq!(
                E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &declared, &bad, &spans),
                Err(E2eError::Corrupt)
            );
        }
    }
    for range in &covered_ranges {
        for pos in range.clone() {
            for bit in 0..8u8 {
                let mut bad = frame;
                bad[32 + pos] ^= 1u8 << bit;
                assert_eq!(
                    E2eProfile1::check_integrity_spans(FrameKind::Topic, &bad, &spans),
                    Err(E2eError::Corrupt)
                );
                // Corrupt-first precedence even with empty declared set and wrong expected ID.
                assert_eq!(
                    E2eProfile1::verify_spans(FrameKind::Topic, DataId::new(0), &[], &bad, &spans),
                    Err(E2eError::Corrupt)
                );
            }
        }
    }

    // Identity faults after valid multi-span CRC.
    assert_eq!(
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[client_id], &frame, &spans),
        Err(E2eError::UndeclaredId)
    );
    assert_eq!(
        E2eProfile1::verify_spans(FrameKind::Topic, client_id, &declared, &frame, &spans),
        Err(E2eError::IdentityMismatch)
    );

    // Non-adjacent spans on RPC Response with echo check and padding mutation.
    let refused = RefusalCode::from_code(UCode::Aborted).expect("refusal");
    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: st,
        outcome: ReplyOutcome::Failed(refused),
    };
    let rsp_hdr =
        E2eProfile1::protect_reply_spans(&reply_desc, &payload, &spans).expect("protect reply");
    assert_eq!(rsp_hdr.declared_extent(), 48 + 28);
    let mut rsp_frame = [0u8; 76];
    let rsp_len = assemble(&rsp_hdr, &payload, &mut rsp_frame);
    assert_eq!(rsp_len, 76);
    // Flip padding in response frame; verify & echo still pass.
    rsp_frame[48 + 9] ^= 0x55;
    let rsp_v = E2eProfile1::verify_spans(
        FrameKind::Response,
        server_id,
        &declared,
        &rsp_frame,
        &spans,
    )
    .expect("verify reply spans");
    assert_eq!(rsp_v.reply_outcome(), Some(ReplyOutcome::Failed(refused)));
    assert_eq!(
        rsp_v.check_echo(&ReplyExpectation {
            client_id,
            sent_stamp: st,
            outer_commstatus: UStatusCode::ABORTED,
        }),
        Ok(())
    );
    // Flip covered span 2 in response frame -> Corrupt.
    rsp_frame[48 + 22] ^= 0x04;
    assert_eq!(
        E2eProfile1::verify_spans(
            FrameKind::Response,
            server_id,
            &declared,
            &rsp_frame,
            &spans
        ),
        Err(E2eError::Corrupt)
    );
}

#[test]
fn profile1_multi_span_rejects_invalid_overlapping_and_oob_spans() {
    let id = DataId::new(0x0102_0304);
    let st = stamp(7, 10, 1);
    let payload = [0x11u8; 16];
    let reply_desc = ReplyDescriptor {
        server_id: id,
        client_id: id,
        sent_stamp: st,
        outcome: ReplyOutcome::Value,
    };

    let bad_span_sets: &[&[CoveredSpan]] = &[
        // Past end of payload.
        &[CoveredSpan { offset: 12, len: 5 }],
        &[CoveredSpan { offset: 17, len: 0 }],
        // Overflow offset + len.
        &[CoveredSpan {
            offset: usize::MAX,
            len: 1,
        }],
        &[CoveredSpan {
            offset: 1,
            len: usize::MAX,
        }],
        // Overlapping spans.
        &[
            CoveredSpan { offset: 0, len: 6 },
            CoveredSpan { offset: 5, len: 4 },
        ],
        // Out-of-order spans.
        &[
            CoveredSpan { offset: 8, len: 4 },
            CoveredSpan { offset: 0, len: 4 },
        ],
    ];

    let valid_hdr = E2eProfile1::protect_origin(OriginKind::Topic, id, st, &payload).expect("ok");
    let mut frame = [0u8; 48];
    let len = assemble(&valid_hdr, &payload, &mut frame);

    for &bad in bad_span_sets {
        assert_eq!(
            E2eProfile1::protect_origin_spans(OriginKind::Topic, id, st, &payload, bad),
            Err(E2eError::InvalidSpan)
        );
        assert_eq!(
            E2eProfile1::protect_origin_spans(OriginKind::Request, id, st, &payload, bad),
            Err(E2eError::InvalidSpan)
        );
        assert_eq!(
            E2eProfile1::protect_reply_spans(&reply_desc, &payload, bad),
            Err(E2eError::InvalidSpan)
        );
        assert_eq!(
            E2eProfile1::check_integrity_spans(FrameKind::Topic, &frame[..len], bad),
            Err(E2eError::Corrupt)
        );
        assert_eq!(
            E2eProfile1::verify_spans(FrameKind::Topic, id, &[id], &frame[..len], bad),
            Err(E2eError::Corrupt)
        );
    }

    // Truncated frame fails closed with Corrupt.
    assert_eq!(
        E2eProfile1::verify_spans(
            FrameKind::Topic,
            id,
            &[id],
            &frame[..31],
            &[CoveredSpan { offset: 0, len: 4 }],
        ),
        Err(E2eError::Corrupt)
    );
}

struct RecordingHasher {
    bytes: [u8; 512],
    len: usize,
    overflowed: bool,
}

impl RecordingHasher {
    fn new() -> Self {
        Self {
            bytes: [0u8; 512],
            len: 0,
            overflowed: false,
        }
    }

    fn record<T: core::hash::Hash>(value: &T) -> Self {
        let mut hasher = Self::new();
        value.hash(&mut hasher);
        assert!(!hasher.overflowed, "recording hasher buffer overflowed");
        hasher
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl core::hash::Hasher for RecordingHasher {
    fn write(&mut self, data: &[u8]) {
        let mut idx = 0usize;
        while let Some(&octet) = data.get(idx) {
            if let Some(slot) = self.bytes.get_mut(self.len) {
                *slot = octet;
                self.len = self.len.saturating_add(1);
            } else {
                self.overflowed = true;
                return;
            }
            idx = idx.saturating_add(1);
        }
    }

    fn finish(&self) -> u64 {
        let mut acc: u64 = 0xcbf2_9ce4_8422_2325;
        let mut idx = 0usize;
        while let Some(&octet) = self.as_bytes().get(idx) {
            acc ^= u64::from(octet);
            acc = acc.wrapping_mul(0x0100_0000_01b3);
            idx = idx.saturating_add(1);
        }
        acc
    }
}

fn find_absent_byte(haystack: &[u8]) -> u8 {
    let mut candidate = 1u8;
    loop {
        if !haystack.contains(&candidate) {
            return candidate;
        }
        assert!(candidate < u8::MAX, "expected at least one absent byte");
        candidate = candidate.saturating_add(1);
    }
}

#[test]
fn verified_spans_eq_and_hash_cover_verified_state_only() {
    use core::hash::Hasher as _;

    let topic_id = DataId::new(23);
    let client_id = DataId::new(41);
    let other_client_id = DataId::new(42);
    let server_id = DataId::new(59);
    let st = stamp(42, 1000, 0x1234_5678);

    // 1. Non-adjacent spans [{0, 1}, {7, 1}] with 6 unverified gap bytes between them.
    let spans = [
        CoveredSpan { offset: 0, len: 1 },
        CoveredSpan { offset: 7, len: 1 },
    ];
    let payload_aa = [b'A', 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, b'B'];
    let payload_55 = [b'A', 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, b'B'];
    let sentinel_gap = [0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe];
    let payload_sentinel = [
        b'A',
        sentinel_gap[0],
        sentinel_gap[1],
        sentinel_gap[2],
        sentinel_gap[3],
        sentinel_gap[4],
        sentinel_gap[5],
        b'B',
    ];

    let hdr =
        E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, &payload_aa, &spans)
            .expect("protect spans");
    let mut frame_aa = [0u8; 40];
    let mut frame_55 = [0u8; 40];
    let mut frame_sentinel = [0u8; 40];
    assert_eq!(assemble(&hdr, &payload_aa, &mut frame_aa), 40);
    assert_eq!(assemble(&hdr, &payload_55, &mut frame_55), 40);
    assert_eq!(assemble(&hdr, &payload_sentinel, &mut frame_sentinel), 40);

    let view_aa =
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], &frame_aa, &spans)
            .expect("verify aa");
    let view_55 =
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], &frame_55, &spans)
            .expect("verify 55");
    let view_sentinel = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &frame_sentinel,
        &spans,
    )
    .expect("verify sentinel");

    assert_eq!(view_aa, view_55);
    assert_eq!(view_55, view_aa);
    assert_eq!(view_aa, view_sentinel);

    let hash_aa = RecordingHasher::record(&view_aa);
    let hash_55 = RecordingHasher::record(&view_55);
    let hash_sentinel = RecordingHasher::record(&view_sentinel);
    assert_eq!(hash_aa.as_bytes(), hash_55.as_bytes());
    assert_eq!(hash_aa.as_bytes(), hash_sentinel.as_bytes());
    assert_eq!(hash_aa.finish(), hash_55.finish());
    assert_eq!(hash_aa.finish(), hash_sentinel.finish());
    assert!(!hash_sentinel
        .as_bytes()
        .windows(sentinel_gap.len())
        .any(|window| window == sentinel_gap));
    assert!(!hash_aa
        .as_bytes()
        .windows(6)
        .any(|window| window == [0xaa; 6]));
    assert!(!hash_55
        .as_bytes()
        .windows(6)
        .any(|window| window == [0x55; 6]));

    // Fill every gap byte with an octet absent from the baseline hashed stream and prove it never
    // appears in or alters the stream.
    let absent = find_absent_byte(hash_aa.as_bytes());
    let payload_absent = [b'A', absent, absent, absent, absent, absent, absent, b'B'];
    let mut frame_absent = [0u8; 40];
    assert_eq!(assemble(&hdr, &payload_absent, &mut frame_absent), 40);
    let view_absent = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &frame_absent,
        &spans,
    )
    .expect("verify absent");
    assert_eq!(view_aa, view_absent);
    let hash_absent = RecordingHasher::record(&view_absent);
    assert_eq!(hash_absent.as_bytes(), hash_aa.as_bytes());
    assert!(!hash_absent.as_bytes().contains(&absent));

    // 2. Empty span table (`spans = &[]`) over a non-empty payload: zero payload bytes hashed.
    let empty_payload_a = [0xaa; 16];
    let empty_payload_b = [0x55; 16];
    let empty_hdr =
        E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, &empty_payload_a, &[])
            .expect("protect empty spans");
    let mut empty_frame_a = [0u8; 48];
    let mut empty_frame_b = [0u8; 48];
    assert_eq!(
        assemble(&empty_hdr, &empty_payload_a, &mut empty_frame_a),
        48
    );
    assert_eq!(
        assemble(&empty_hdr, &empty_payload_b, &mut empty_frame_b),
        48
    );
    let empty_view_a =
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], &empty_frame_a, &[])
            .expect("verify empty a");
    let empty_view_b =
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], &empty_frame_b, &[])
            .expect("verify empty b");
    assert_eq!(empty_view_a, empty_view_b);
    let empty_hash_a = RecordingHasher::record(&empty_view_a);
    let empty_hash_b = RecordingHasher::record(&empty_view_b);
    assert_eq!(empty_hash_a.as_bytes(), empty_hash_b.as_bytes());
    let empty_absent = find_absent_byte(empty_hash_a.as_bytes());
    let empty_payload_c = [empty_absent; 16];
    let mut empty_frame_c = [0u8; 48];
    assert_eq!(
        assemble(&empty_hdr, &empty_payload_c, &mut empty_frame_c),
        48
    );
    let empty_view_c =
        E2eProfile1::verify_spans(FrameKind::Topic, topic_id, &[topic_id], &empty_frame_c, &[])
            .expect("verify empty c");
    assert_eq!(empty_view_a, empty_view_c);
    let empty_hash_c = RecordingHasher::record(&empty_view_c);
    assert_eq!(empty_hash_c.as_bytes(), empty_hash_a.as_bytes());
    assert!(!empty_hash_c.as_bytes().contains(&empty_absent));

    // 3. Leading, internal, and trailing padding on RPC Response frames; also check negative
    //    controls for covered bytes, span layout, reply_outcome, client_id, and declared extent.
    let rsp_spans = [
        CoveredSpan { offset: 2, len: 2 },
        CoveredSpan { offset: 6, len: 2 },
    ];
    let rsp_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: st,
        outcome: ReplyOutcome::Value,
    };
    let rsp_body_a = [0x11, 0x22, b'O', b'K', 0x33, 0x44, b'!', b'!', 0x55, 0x66];
    let rsp_body_b = [0xaa, 0xbb, b'O', b'K', 0xcc, 0xdd, b'!', b'!', 0xee, 0xff];
    let rsp_hdr =
        E2eProfile1::protect_reply_spans(&rsp_desc, &rsp_body_a, &rsp_spans).expect("protect rsp");
    let mut rsp_frame_a = [0u8; 58];
    let mut rsp_frame_b = [0u8; 58];
    assert_eq!(assemble(&rsp_hdr, &rsp_body_a, &mut rsp_frame_a), 58);
    assert_eq!(assemble(&rsp_hdr, &rsp_body_b, &mut rsp_frame_b), 58);
    let rsp_view_a = E2eProfile1::verify_spans(
        FrameKind::Response,
        server_id,
        &[server_id],
        &rsp_frame_a,
        &rsp_spans,
    )
    .expect("verify rsp a");
    let rsp_view_b = E2eProfile1::verify_spans(
        FrameKind::Response,
        server_id,
        &[server_id],
        &rsp_frame_b,
        &rsp_spans,
    )
    .expect("verify rsp b");
    assert_eq!(rsp_view_a, rsp_view_b);
    assert_eq!(
        RecordingHasher::record(&rsp_view_a).as_bytes(),
        RecordingHasher::record(&rsp_view_b).as_bytes()
    );

    // Differing verified Response client_id must compare unequal (keeps check_echo substitutable).
    let rsp_other_client = ReplyDescriptor {
        client_id: other_client_id,
        ..rsp_desc
    };
    let rsp_hdr_c = E2eProfile1::protect_reply_spans(&rsp_other_client, &rsp_body_a, &rsp_spans)
        .expect("protect rsp other client");
    let mut rsp_frame_c = [0u8; 58];
    assert_eq!(assemble(&rsp_hdr_c, &rsp_body_a, &mut rsp_frame_c), 58);
    let rsp_view_c = E2eProfile1::verify_spans(
        FrameKind::Response,
        server_id,
        &[server_id],
        &rsp_frame_c,
        &rsp_spans,
    )
    .expect("verify rsp c");
    assert_ne!(rsp_view_a, rsp_view_c);

    // Differing covered byte must compare unequal.
    let mut payload_diff_covered = payload_aa;
    payload_diff_covered[7] = b'C';
    let hdr_diff_covered = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        topic_id,
        st,
        &payload_diff_covered,
        &spans,
    )
    .expect("protect diff covered");
    let mut frame_diff_covered = [0u8; 40];
    assert_eq!(
        assemble(
            &hdr_diff_covered,
            &payload_diff_covered,
            &mut frame_diff_covered
        ),
        40
    );
    let view_diff_covered = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &frame_diff_covered,
        &spans,
    )
    .expect("verify diff covered");
    assert_ne!(view_aa, view_diff_covered);

    // Differing span layout over identical bytes must compare unequal.
    let layout_split = [
        CoveredSpan { offset: 0, len: 1 },
        CoveredSpan { offset: 1, len: 1 },
    ];
    let layout_single = [CoveredSpan { offset: 0, len: 2 }];
    let layout_payload = b"AB";
    let layout_hdr = E2eProfile1::protect_origin_spans(
        OriginKind::Topic,
        topic_id,
        st,
        layout_payload,
        &layout_single,
    )
    .expect("protect layout");
    let mut layout_frame = [0u8; 34];
    assert_eq!(assemble(&layout_hdr, layout_payload, &mut layout_frame), 34);
    let view_split = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &layout_frame,
        &layout_split,
    )
    .expect("verify split");
    let view_single = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &layout_frame,
        &layout_single,
    )
    .expect("verify single");
    assert_ne!(view_split, view_single);

    // Differing declared outer extent with identical spans and covered bytes must compare unequal.
    let payload_longer = [b'A', 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, b'B', 0x00, 0x00];
    let hdr_longer =
        E2eProfile1::protect_origin_spans(OriginKind::Topic, topic_id, st, &payload_longer, &spans)
            .expect("protect longer");
    let mut frame_longer = [0u8; 42];
    assert_eq!(
        assemble(&hdr_longer, &payload_longer, &mut frame_longer),
        42
    );
    let view_longer = E2eProfile1::verify_spans(
        FrameKind::Topic,
        topic_id,
        &[topic_id],
        &frame_longer,
        &spans,
    )
    .expect("verify longer");
    assert_ne!(view_aa, view_longer);
}
