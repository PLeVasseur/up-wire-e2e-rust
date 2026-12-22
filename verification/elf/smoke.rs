// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-wire-e2e C2: the crate's unit-test and doctest vectors plus exhaustive
//! small-domain sweeps of CRC-64/XZ, SHA-256, Data-ID derivation, the replay window and Profile 1
//! protect/verify, ported to a no_std check callback (`check(name, ok)`). Executed only under
//! emulation (QEMU_EMULATED_ONLY).
use core::hint::black_box;
use up_wire_e2e::checksum::{sha256, Crc64Block, Crc64Xz};
use up_wire_e2e::data_id::{CanonicalEndpoint, DataId, DataIdTuple};
use up_wire_e2e::profile1::{E2eError, E2eProfile1, FrameKind, ProtectedHeader, ReplyDescriptor, ReplyExpectation};
use up_wire_e2e::replay::{ReplayRefusal, ReplayRoute, ReplayWindow, SequenceStamp};

const CHECK: u64 = 0x995d_c9bb_df19_39fa;

fn ep(authority: &[u8], type_id: u64, instance_id: u64, resource_id: u64) -> CanonicalEndpoint<'_> {
    CanonicalEndpoint { authority, type_id, instance_id, major_version: 1, resource_id }
}

/// Header octets followed by the payload, in `out`; returns the frame length.
fn assemble(header: &ProtectedHeader, payload: &[u8], out: &mut [u8; 160]) -> usize {
    let head = header.as_bytes();
    let mut n = 0;
    for (slot, b) in out.iter_mut().zip(head.iter().chain(payload.iter())) {
        *slot = *b;
        n += 1;
    }
    n
}

/// The response row rule (`E2E.checkResponseFields`), stated independently of the crate.
fn row_rule(result: u8, status: u16, refusal: u8) -> Result<(), E2eError> {
    let (status_ok, refusal_ok) = match result {
        0 => (status == 0, refusal == 0),
        1 => ((1..=16).contains(&status), refusal == 0),
        2 | 3 => (status == 10, (1..=7).contains(&refusal)),
        _ => return Err(E2eError::InvalidResultCode),
    };
    if !status_ok {
        Err(E2eError::InvalidStatusCode)
    } else if !refusal_ok {
        Err(E2eError::InvalidRefusalCode)
    } else {
        Ok(())
    }
}

fn same_error(a: Result<(), E2eError>, b: Result<(), E2eError>) -> bool {
    match (a, b) {
        (Ok(()), Ok(())) => true,
        (Err(x), Err(y)) => x as u8 == y as u8,
        _ => false,
    }
}

fn smoke_checksum(check: &mut dyn FnMut(&'static str, bool)) {
    let msg = b"123456789";
    check("crc check value", Crc64Xz::compute(black_box(msg)) == CHECK);
    check("crc empty", Crc64Xz::compute(&[]) == 0);
    for split in 0..=msg.len() {
        let (h, t) = msg.split_at(split);
        check("crc pair split", Crc64Xz::compute_pair(h, t) == CHECK);
        check("crc update chain", Crc64Xz::initial().update(h).update(t).finalize() == CHECK);
        let block = Crc64Block::seal(h, t);
        check("block verify", block.verify());
        check("block covered", block.covered() == (h, t));
        let (sh, tag, st) = block.serialize();
        check("block serialize", sh == h && st == t && u64::from_be_bytes(tag) == CHECK);
        check("block tag flip", !Crc64Block { tag: block.tag ^ 1, ..block }.verify());
    }
    let mut buf = [0u8; 32];
    for (i, b) in buf.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    let base = Crc64Xz::compute(&buf);
    for i in 0..buf.len() {
        for bit in 0..8 {
            let mut alt = buf;
            alt[i] ^= 1 << bit;
            check("crc single-bit detected", Crc64Xz::compute(&alt) != base);
            check("octet fault single", Crc64Xz::single_octet_fault(&buf, &alt));
            let mut two = alt;
            two[(i + 1) % buf.len()] ^= 0x80;
            check("octet fault double", !Crc64Xz::single_octet_fault(&buf, &two));
        }
    }
    check("octet fault same", !Crc64Xz::single_octet_fault(&buf, &buf));
    check("octet fault length", !Crc64Xz::single_octet_fault(&buf, &buf[..31]));
    check("octet fault empty", !Crc64Xz::single_octet_fault(&[], &[]));
    let empty = sha256(b"");
    check("sha256 empty", empty[..4] == [0xe3, 0xb0, 0xc4, 0x42] && empty[28..] == [0x78, 0x52, 0xb8, 0x55]);
    let abc = sha256(b"abc");
    check("sha256 abc", abc[..4] == [0xba, 0x78, 0x16, 0xbf] && abc[28..] == [0xf2, 0x00, 0x15, 0xad]);
    let two = sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
    check("sha256 448-bit", two[..4] == [0x24, 0x8d, 0x6a, 0x61] && two[28..] == [0x19, 0xdb, 0x06, 0xc1]);
    let long = sha256(
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    );
    check("sha256 896-bit", long[..4] == [0xcf, 0x5b, 0x16, 0xa7] && long[28..] == [0x7a, 0xfe, 0xe9, 0xd1]);
    // Every length across the one-, two- and three-block padding boundaries.
    let mut long_buf = [0u8; 130];
    for (i, b) in long_buf.iter_mut().enumerate() {
        *b = buf[i % 32];
    }
    let mut prev = [0u8; 32];
    for n in 0..=130usize {
        let d = sha256(&long_buf[..n]);
        check("sha256 lengths distinct", d != prev);
        prev = d;
    }
}

fn smoke_data_id(check: &mut dyn FnMut(&'static str, bool)) {
    let src = ep(b"veh.example", 0x1234, 1, 0x8001);
    let tuple = DataIdTuple::for_publish(src, 0x8001);
    check("publish tuple", tuple.is_some());
    if let Some(t) = tuple {
        check("publish kind", t.kind_tag() == 1);
        check("publish sender", t.sender().authority_len() == 11 && t.sender().authority_bytes() == b"veh.example");
        check("publish fields", t.sender().field_octets() == [0x12, 0x34, 0x00, 0x01, 0x01, 0x80, 0x01]);
        check("publish route", t.route_octets() == [0x80, 0x01]);
        check("publish sink", t.sink().is_none());
        let (buf, len) = t.materialize();
        check("publish digest", t.derive_id().raw == DataId::from_digest(&sha256(&buf[..len])).raw);
        check("publish tail zero", buf[len..].iter().all(|b| *b == 0));
        let id = DataId::derive_publish(src, 0x8001).map(|d| d.raw);
        check("derive publish", id == Some(t.derive_id().raw));
        check("derive wire tag", DataId::derive_from_wire_tag(1, src, 0x8001, None).map(|d| d.raw) == id);
        check("big endian", id.map(|r| DataId::new(r).to_big_endian()) == id.map(u32::to_be_bytes));
    }
    for tag in [0u8, 5, 6, 255] {
        check("unknown tag", DataIdTuple::from_wire_tag(tag, src, 0x8001, None).is_none());
        check("unknown tag domain", !DataIdTuple::is_valid_wire_resource_domain(tag, 0x8001, 0x8001, None));
    }
    check("publish with sink", DataIdTuple::from_wire_tag(1, src, 0x8001, Some(src)).is_none());
    check("publish method route", DataIdTuple::for_publish(src, 0x7fff).is_none());
    check("non-ascii", ep(&[0x80], 1, 1, 0x8000).encode_bytes().is_none());
    check("129-byte authority", ep(&[b'a'; 129], 1, 1, 0x8000).encode_bytes().is_none());
    check("128-byte authority", ep(&[b'a'; 128], 1, 1, 0x8000).encode_bytes().is_some());
    let big_src = ep(&[b's'; 128], 10, 1, 0);
    let big_sink = ep(&[b'd'; 128], 20, 2, 0x0042);
    match DataIdTuple::for_request(big_src, 0x0042, big_sink) {
        Some(t) => {
            let (buf, len) = t.materialize();
            check("292-byte tuple", len == 292);
            check("292-byte digest", t.derive_id().raw == DataId::from_digest(&sha256(&buf)).raw);
        }
        None => check("292-byte tuple", false),
    }
    check("request without sink", DataId::derive_from_wire_tag(2, big_src, 0x0042, None).is_none());
    let rsp = ep(b"server.local", 20, 2, 0x0042);
    check("response", DataIdTuple::for_response(rsp, 0x0042).is_some() && DataId::derive_response(rsp, 0x0042).is_some());
    let dst = ep(b"dst.local", 30, 3, 0);
    check(
        "notification",
        DataIdTuple::for_notification(src, 0x8001, dst).is_some_and(|t| t.kind_tag() == 4 && t.sink().is_some()),
    );
    check("derive notification", DataId::derive_notification(src, 0x8001, dst).is_some());
    check("derive request", DataId::derive_request(ep(b"c", 1, 1, 0), 7, rsp).is_some());
    // Resource-domain rule over a boundary grid of kinds, resources and sink presence.
    let grid = [0u64, 1, 0x42, 0x7fff, 0x8000, 0x8001, 0xfffe, 0xffff];
    let topic = |n: u64| (0x8000..0xffff).contains(&n);
    let method = |n: u64| (1..=0x7fff).contains(&n);
    for tag in 0..=5u8 {
        for s in grid {
            for r in grid {
                for sink in [None, Some(0), Some(7), Some(0x8001)] {
                    let expect = match (tag, sink) {
                        (1, None) => topic(s) && topic(r),
                        (4, Some(d)) => topic(s) && topic(r) && d == 0,
                        (2, Some(d)) => s == 0 && method(r) && method(d),
                        (3, None) => method(s) && method(r),
                        _ => false,
                    };
                    check("domain grid", DataIdTuple::is_valid_wire_resource_domain(tag, s, r, sink) == expect);
                }
            }
            check("topic range", DataIdTuple::is_topic_resource(s) == topic(s));
            check("method range", DataIdTuple::is_method_resource(s) == method(s));
        }
    }
}

fn smoke_replay(check: &mut dyn FnMut(&'static str, bool)) {
    let w0 = ReplayWindow::start(10);
    check("start", w0.floor() == 10 && w0.high() == 10 && w0.seen_mask() == u64::MAX);
    check("start bits", w0.is_seen(0) && !w0.is_seen(64));
    check("below floor", matches!(w0.judge(ReplayRoute::Topic, 9).refusal, Some(ReplayRefusal::BelowFloor)));
    check("duplicate start", matches!(w0.judge(ReplayRoute::Request, 10).refusal, Some(ReplayRefusal::Duplicate)));
    let adv = w0.judge(ReplayRoute::Topic, 13);
    check("advance", adv.refusal.is_none() && adv.gap && adv.lost == 0 && adv.window.high() == 13);
    check("holes", adv.window.is_missing(11) && adv.window.is_missing(12) && adv.window.pending_holes() == 2);
    let late = adv.window.judge(ReplayRoute::Topic, 11);
    check("late topic", matches!(late.refusal, Some(ReplayRefusal::LateTopic)) && !late.window.is_missing(11));
    check("late topic duplicate", matches!(late.window.judge(ReplayRoute::Topic, 11).refusal, Some(ReplayRefusal::Duplicate)));
    let req = late.window.judge(ReplayRoute::Request, 12);
    check("late request delivered", req.refusal.is_none() && req.window.pending_holes() == 0);
    let jump = adv.window.judge(ReplayRoute::Request, 100);
    check("jump loss", jump.refusal.is_none() && jump.gap && jump.window.high() == 100 && jump.lost == 25);
    let far = w0.judge(ReplayRoute::Topic, 200).window;
    check("out of window", matches!(far.judge(ReplayRoute::Topic, 136).refusal, Some(ReplayRefusal::OutOfWindow)));
    check("history", w0.apply_history(ReplayRoute::Topic, &[13, 11, 12]).pending_holes() == 0);
    // `apply_history` equals folding `judge`, along a deterministic counter walk.
    for route in [ReplayRoute::Topic, ReplayRoute::Request] {
        let mut seq = [0u64; 48];
        let mut cur = 1000u64;
        for (i, slot) in seq.iter_mut().enumerate() {
            let k = (i * 7 + 3) % 11;
            *slot = if k < 4 { cur + k as u64 } else if k < 8 { cur - (k as u64 * 9) } else { cur + 70 };
            cur = cur.max(*slot);
        }
        let mut w = ReplayWindow::start(1000);
        for c in seq {
            let d = w.judge(route, c);
            check("judge monotone", d.window.high() >= w.high() && d.window.floor() <= d.window.high());
            w = d.window;
        }
        let h = ReplayWindow::start(1000).apply_history(route, &seq);
        check("history fold", h.floor() == w.floor() && h.high() == w.high() && h.seen_mask() == w.seen_mask());
    }
    let codes = [
        (ReplayRefusal::Stale, Some(1)),
        (ReplayRefusal::Duplicate, Some(2)),
        (ReplayRefusal::OutOfWindow, Some(3)),
        (ReplayRefusal::BelowFloor, Some(4)),
        (ReplayRefusal::Contended, Some(5)),
        (ReplayRefusal::Retired, Some(6)),
        (ReplayRefusal::Older, Some(7)),
        (ReplayRefusal::LateTopic, None),
    ];
    for (r, code) in codes {
        check("wire code", r.wire_code() == code);
    }
    let bound = 1u64 << 48;
    for c in [0, 1, bound - 1, bound, u64::MAX] {
        for s in [0, 99, bound - 1, bound] {
            let got = SequenceStamp::from_parts(c, s, 0x1234_5678);
            let ok = c < bound && s < bound;
            check("stamp bounds", got.is_some() == ok);
            if let Some(st) = got {
                check("stamp value", st.counter == c && st.incarnation == (u128::from(s) << 32 | 0x1234_5678));
                check("stamp valid", st.is_wire_valid());
            }
        }
    }
    check("stamp invalid", !SequenceStamp::new(1 << 48, 0).is_wire_valid() && !SequenceStamp::new(0, 1 << 80).is_wire_valid());
}

fn smoke_profile1(check: &mut dyn FnMut(&'static str, bool)) {
    let id = DataId::new(0x1122_3344);
    let declared = [DataId::new(0xdead_beef), id];
    let payload = b"hello-e2e";
    let mut frame = [0u8; 160];
    let Ok(hdr) = E2eProfile1::protect_origin(id, 42, 1000, 0xabcd_ef01, false, payload) else {
        check("protect topic", false);
        return;
    };
    check("topic header", matches!(hdr.frame_kind(), FrameKind::Topic) && hdr.byte_len() == 32);
    check("topic fields", hdr.data_id().raw == id.raw && hdr.declared_extent() == 41);
    let len = assemble(&hdr, payload, &mut frame);
    let ok = E2eProfile1::verify_serialized(FrameKind::Topic, id, &declared, &frame[..len]);
    check("topic verify", matches!(ok, Ok(s) if s.counter == 42 && s.incarnation == (1000u128 << 32) | 0xabcd_ef01));
    check("topic stamp", hdr.stamp().counter == 42 && hdr.stored_crc() == E2eProfile1::stored_crc(FrameKind::Topic, &frame[..len]));
    check(
        "topic undeclared",
        matches!(E2eProfile1::verify_serialized(FrameKind::Topic, id, &[DataId::new(1)], &frame[..len]), Err(E2eError::UndeclaredId)),
    );
    check(
        "topic mismatch",
        matches!(
            E2eProfile1::verify_serialized(FrameKind::Topic, DataId::new(0xdead_beef), &declared, &frame[..len]),
            Err(E2eError::IdentityMismatch)
        ),
    );
    for i in 0..len {
        for bit in [0x01u8, 0x80] {
            let mut bad = frame;
            bad[i] ^= bit;
            check(
                "topic corrupt octet",
                matches!(E2eProfile1::verify_serialized(FrameKind::Topic, id, &declared, &bad[..len]), Err(E2eError::Corrupt)),
            );
        }
    }
    check("topic truncated", E2eProfile1::verify_serialized(FrameKind::Topic, id, &declared, &frame[..len - 1]).is_err());
    check("counter range", matches!(E2eProfile1::protect_origin(id, 1 << 48, 0, 0, false, b""), Err(E2eError::CounterOutOfRange)));
    check("start range", matches!(E2eProfile1::protect_origin(id, 0, 1 << 48, 0, true, b""), Err(E2eError::StartOutOfRange)));
    let client = DataId::new(0x99aa_bbcc);
    let server = DataId::new(0x5566_7788);
    let Ok(req) = E2eProfile1::protect_origin(client, 5, 200, 99, true, b"req") else {
        check("protect request", false);
        return;
    };
    check("request header", matches!(req.frame_kind(), FrameKind::Request) && req.byte_len() == 48);
    let rlen = assemble(&req, b"req", &mut frame);
    check("request method fields", E2eProfile1::check_method_fields(FrameKind::Request, &frame[..rlen]));
    let Ok(sent) = E2eProfile1::verify_serialized(FrameKind::Request, client, &[client], &frame[..rlen]) else {
        check("verify request", false);
        return;
    };
    for i in 0..rlen {
        let mut bad = frame;
        bad[i] ^= 0x10;
        check("request corrupt octet", E2eProfile1::verify_serialized(FrameKind::Request, client, &[client], &bad[..rlen]).is_err());
    }
    // Every response row of a small domain: protect_reply succeeds exactly for the legal rows.
    for result in 0..=5u8 {
        for status in [0u16, 1, 3, 9, 10, 11, 16, 17, 65535] {
            for refusal in 0..=9u8 {
                let rule = row_rule(result, status, refusal);
                check("response fields", same_error(E2eProfile1::check_response_fields(result, status, refusal), rule));
                let tuple = E2eProfile1::is_valid_response_tuple(result.into(), status.into(), refusal.into());
                check("response tuple", tuple == rule.is_ok());
                let desc = ReplyDescriptor { server_id: server, client_id: client, sent_stamp: sent, result_code: result, status_code: status, refusal_code: refusal };
                match E2eProfile1::protect_reply(&desc, b"rsp") {
                    Ok(h) => {
                        let n = assemble(&h, b"rsp", &mut frame);
                        let verified = E2eProfile1::verify_serialized(FrameKind::Response, server, &[server], &frame[..n]);
                        check("reply verify", rule.is_ok() && verified.is_ok() && h.byte_len() == 48);
                        let expect = ReplyExpectation { client_id: client, sent_stamp: sent, outer_commstatus: i32::from(status) };
                        check("reply echoes", E2eProfile1::echoes_request(&expect, &frame[..n]));
                        let negative = ReplyExpectation { outer_commstatus: -1, ..expect };
                        check("reply negative outer", !E2eProfile1::echoes_request(&negative, &frame[..n]));
                    }
                    Err(e) => check("reply refused", same_error(Err(e), rule)),
                }
            }
        }
    }
    let stale = ReplyDescriptor { server_id: server, client_id: client, sent_stamp: SequenceStamp::new(0, 1 << 80), result_code: 0, status_code: 0, refusal_code: 0 };
    check("incarnation range", matches!(E2eProfile1::protect_reply(&stale, b""), Err(E2eError::IncarnationOutOfRange)));
    for (kind, size, offset) in [(FrameKind::Topic, 32, 24), (FrameKind::Request, 48, 40), (FrameKind::Response, 48, 40)] {
        check("frame kind sizes", kind.header_size() == size && kind.crc_offset() == offset);
    }
}

pub fn uvh_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    smoke_checksum(check);
    smoke_data_id(check);
    smoke_replay(check);
    smoke_profile1(check);
}
