// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
//! QEMU smoke for up-wire-e2e (`QEMU_EMULATED_ONLY`): unit vectors, canonical authority checks,
//! `WireEnvelope` framing composition, and exhaustive small-domain sweeps of CRC-64/XZ, SHA-256,
//! Data-ID derivation, the replay window, and Profile 1 protect/verify/admit.

use core::hint::black_box;
use up_core::wire::{decode_framed, encode_framed, WireCodec};
use up_core::{UStatusCode, WireFormatId};
use up_wire_e2e::{
    sha256, AdmitError, CanonicalEndpoint, CoveredFrame, CoveredSpan, Crc64Block, Crc64Xz, DataId,
    DataIdError, DataIdTuple, E2eEnvelope, E2eError, E2eProfile1, EchoError, EndpointError,
    FrameKind, Incarnation, OriginKind, ProtectedHeader, RefusalKind, ReplayRefusal, ReplayRoute,
    ReplayWindow, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields, RouteResources,
    SequenceCounter, SequenceStamp, SlotExpectation, StartMillis,
};

const CHECK: u64 = 0x995d_c9bb_df19_39fa;

fn ep(authority: &[u8], type_id: u16, instance_id: u16, resource_id: u16) -> CanonicalEndpoint<'_> {
    CanonicalEndpoint {
        authority,
        type_id,
        instance_id,
        major_version: 1,
        resource_id,
    }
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

fn counter(raw: u64) -> SequenceCounter {
    SequenceCounter::new(raw & 0xffff_ffff_ffff).unwrap_or(ZERO)
}

const ZERO: SequenceCounter = match SequenceCounter::new(0) {
    Ok(zero) => zero,
    Err(_) => loop {},
};

struct U32BeCodec;

impl WireCodec for U32BeCodec {
    type Message = u32;

    fn wire_format(&self) -> WireFormatId {
        WireFormatId(1)
    }

    fn encode(&self, msg: &u32, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let bytes = msg.to_be_bytes();
        let dst = out.get_mut(..4).ok_or(UStatusCode::RESOURCE_EXHAUSTED)?;
        dst.copy_from_slice(&bytes);
        Ok(4)
    }

    fn decode_into(&self, bytes: &[u8], out: &mut u32) -> Result<(), UStatusCode> {
        let raw: [u8; 4] = bytes
            .try_into()
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        *out = u32::from_be_bytes(raw);
        Ok(())
    }
}

fn smoke_checksum(check: &mut dyn FnMut(&'static str, bool)) {
    let msg = b"123456789";
    check("crc check value", Crc64Xz::compute(black_box(msg)) == CHECK);
    check("crc empty", Crc64Xz::compute(&[]) == 0);
    for split in 0..=msg.len() {
        let (h, t) = msg.split_at(split);
        check("crc pair split", Crc64Xz::compute_pair(h, t) == CHECK);
        check(
            "crc update chain",
            Crc64Xz::initial().update(h).update(t).finalize() == CHECK,
        );
        let block = Crc64Block::seal(h, t);
        check("block verify", block.verify());
        check("block covered", block.covered() == (h, t));
        let (sh, tag, st) = block.serialize();
        check(
            "block serialize",
            sh == h && st == t && u64::from_be_bytes(tag) == CHECK,
        );
        check(
            "block tag flip",
            !Crc64Block {
                tag: block.tag ^ 1,
                ..block
            }
            .verify(),
        );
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
            check(
                "octet fault single",
                Crc64Xz::single_octet_fault(&buf, &alt),
            );
            let mut two = alt;
            two[(i + 1) % buf.len()] ^= 0x80;
            check(
                "octet fault double",
                !Crc64Xz::single_octet_fault(&buf, &two),
            );
        }
    }
    check("octet fault same", !Crc64Xz::single_octet_fault(&buf, &buf));
    check(
        "octet fault length",
        !Crc64Xz::single_octet_fault(&buf, &buf[..31]),
    );
    check("octet fault empty", !Crc64Xz::single_octet_fault(&[], &[]));
    let Some(empty) = sha256(b"") else {
        check("sha256 empty", false);
        return;
    };
    check(
        "sha256 empty",
        empty[..4] == [0xe3, 0xb0, 0xc4, 0x42] && empty[28..] == [0x78, 0x52, 0xb8, 0x55],
    );
    let Some(abc) = sha256(b"abc") else {
        check("sha256 abc", false);
        return;
    };
    check(
        "sha256 abc",
        abc[..4] == [0xba, 0x78, 0x16, 0xbf] && abc[28..] == [0xf2, 0x00, 0x15, 0xad],
    );
    let Some(two) = sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") else {
        check("sha256 448-bit", false);
        return;
    };
    check(
        "sha256 448-bit",
        two[..4] == [0x24, 0x8d, 0x6a, 0x61] && two[28..] == [0x19, 0xdb, 0x06, 0xc1],
    );
    let Some(long) = sha256(
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    ) else {
        check("sha256 896-bit", false);
        return;
    };
    check(
        "sha256 896-bit",
        long[..4] == [0xcf, 0x5b, 0x16, 0xa7] && long[28..] == [0x7a, 0xfe, 0xe9, 0xd1],
    );
    // Every length across the one-, two- and three-block padding boundaries.
    let mut long_buf = [0u8; 130];
    for (i, b) in long_buf.iter_mut().enumerate() {
        *b = buf[i % 32];
    }
    let mut prev = [0u8; 32];
    for n in 0..=130usize {
        let Some(d) = sha256(&long_buf[..n]) else {
            check("sha256 lengths distinct", false);
            return;
        };
        check("sha256 lengths distinct", d != prev);
        prev = d;
    }
}

fn smoke_data_id(check: &mut dyn FnMut(&'static str, bool)) {
    let src = ep(b"veh.example", 0x1234, 1, 0x8001);
    match DataIdTuple::for_publish(src, 0x8001) {
        Ok(t) => {
            check("publish kind", t.kind_tag() == 1);
            check(
                "publish sender",
                t.sender().authority_len() == 11 && t.sender().authority_bytes() == b"veh.example",
            );
            check(
                "publish fields",
                t.sender().field_octets() == [0x12, 0x34, 0x00, 0x01, 0x01, 0x80, 0x01],
            );
            check("publish route", t.route_octets() == [0x80, 0x01]);
            check("publish sink", t.sink().is_none());
            let bytes = t.materialize();
            check(
                "publish length",
                bytes.as_bytes().len() == 16 + 1 + 19 + 2 + 1,
            );
            let id = t.derive_id();
            check(
                "publish digest",
                sha256(bytes.as_bytes()).is_some_and(|d| id == DataId::from_digest(&d)),
            );
            check(
                "derive publish",
                DataId::derive_publish(src, 0x8001) == Ok(id),
            );
            check(
                "derive wire tag",
                DataId::derive_from_wire_tag(1, src, 0x8001, None) == Ok(id),
            );
            check(
                "big endian",
                DataId::new(id.raw).to_big_endian() == id.raw.to_be_bytes(),
            );
        }
        Err(_) => check("publish tuple", false),
    }
    let topic_route = RouteResources {
        source: 0x8001,
        route: 0x8001,
        sink: None,
    };
    for tag in [0u8, 5, 6, 255] {
        let refused = DataIdTuple::from_wire_tag(tag, src, 0x8001, None);
        check("unknown tag", refused == Err(DataIdError::UnknownKind));
        check(
            "unknown tag domain",
            DataIdTuple::check_wire_resources(tag, topic_route) == Err(DataIdError::UnknownKind),
        );
    }
    check(
        "publish with sink",
        DataIdTuple::from_wire_tag(1, src, 0x8001, Some(src)) == Err(DataIdError::UnexpectedSink),
    );
    check(
        "publish method route",
        DataIdTuple::for_publish(src, 0x7fff) == Err(DataIdError::RouteResource),
    );
    let endpoints = [
        (ep(&[0x80], 1, 1, 0x8000), EndpointError::AuthorityNotAscii),
        (
            ep(&[b'a'; 129], 1, 1, 0x8000),
            EndpointError::AuthorityTooLong,
        ),
        (
            ep(b"Upper.Case", 1, 1, 0x8000),
            EndpointError::InvalidAuthority,
        ),
        (ep(b"*", 1, 1, 0x8000), EndpointError::InvalidAuthority),
        (ep(b"a/b", 1, 1, 0x8000), EndpointError::InvalidAuthority),
        (ep(b"[::1]", 1, 1, 0x8000), EndpointError::InvalidAuthority),
        (ep(b"a", 0xffff, 1, 0x8000), EndpointError::ReservedType),
        (ep(b"a", 1, 0, 0x8000), EndpointError::ReservedInstance),
        (ep(b"a", 1, 0xffff, 0x8000), EndpointError::ReservedInstance),
        (
            CanonicalEndpoint {
                major_version: 0xff,
                ..src
            },
            EndpointError::ReservedMajorVersion,
        ),
        (ep(b"a", 1, 1, 0xffff), EndpointError::ReservedResource),
    ];
    for (endpoint, error) in endpoints {
        check("endpoint refusal", endpoint.encode_bytes() == Err(error));
    }
    check(
        "canonical ipv6 authority",
        ep(b"[2001:0db8:0000:0000:0000:0000:0000:0001]", 1, 1, 0x8000)
            .encode_bytes()
            .is_ok(),
    );
    check(
        "canonical ipvfuture authority",
        ep(b"[v1.abc]", 1, 1, 0x8000).encode_bytes().is_ok(),
    );
    let bad = CanonicalEndpoint {
        instance_id: 0,
        ..src
    };
    check(
        "bad source named",
        DataId::derive_publish(bad, 0x8001)
            == Err(DataIdError::Source(EndpointError::ReservedInstance)),
    );
    check(
        "128-byte authority",
        ep(&[b'a'; 128], 1, 1, 0x8000).encode_bytes().is_ok(),
    );
    let big_src = ep(&[b's'; 128], 10, 1, 0);
    let big_sink = ep(&[b'd'; 128], 20, 2, 0x0042);
    match DataIdTuple::for_request(big_src, 0x0042, big_sink) {
        Ok(t) => {
            let bytes = t.materialize();
            check("292-byte tuple", bytes.as_bytes().len() == 292);
            check(
                "292-byte digest",
                sha256(bytes.as_bytes()).is_some_and(|d| t.derive_id() == DataId::from_digest(&d)),
            );
        }
        Err(_) => check("292-byte tuple", false),
    }
    check(
        "request without sink",
        DataId::derive_from_wire_tag(2, big_src, 0x0042, None) == Err(DataIdError::MissingSink),
    );
    let rsp = ep(b"server.local", 20, 2, 0x0042);
    check(
        "response",
        DataIdTuple::for_response(rsp, 0x0042).is_ok()
            && DataId::derive_response(rsp, 0x0042).is_ok(),
    );
    let dst = ep(b"dst.local", 30, 3, 0);
    check(
        "notification",
        DataIdTuple::for_notification(src, 0x8001, dst)
            .is_ok_and(|t| t.kind_tag() == 4 && t.sink().is_some()),
    );
    check(
        "derive notification",
        DataId::derive_notification(src, 0x8001, dst).is_ok(),
    );
    check(
        "derive request",
        DataId::derive_request(ep(b"c", 1, 1, 0), 7, rsp).is_ok(),
    );
    // Resource-domain rule over a boundary grid of kinds, resources and sink presence.
    let grid = [0u16, 1, 0x42, 0x7fff, 0x8000, 0x8001, 0xfffe, 0xffff];
    let topic = |n: u16| (0x8000..0xffff).contains(&n);
    let method = |n: u16| (1..=0x7fff).contains(&n);
    for tag in 0..=5u8 {
        for source in grid {
            for route in grid {
                for sink in [None, Some(0), Some(7), Some(0x8001)] {
                    let expect = match (tag, sink) {
                        (1, None) => topic(source) && topic(route),
                        (4, Some(d)) => topic(source) && topic(route) && d == 0,
                        (2, Some(d)) => source == 0 && method(route) && method(d),
                        (3, None) => method(source) && method(route),
                        _ => false,
                    };
                    let resources = RouteResources {
                        source,
                        route,
                        sink,
                    };
                    check(
                        "domain grid",
                        DataIdTuple::check_wire_resources(tag, resources).is_ok() == expect,
                    );
                }
            }
            check(
                "topic range",
                DataIdTuple::is_topic_resource(source) == topic(source),
            );
            check(
                "method range",
                DataIdTuple::is_method_resource(source) == method(source),
            );
        }
    }
}

fn smoke_replay(check: &mut dyn FnMut(&'static str, bool)) {
    let start = || ReplayWindow::start(counter(10));
    let mut w = start();
    check(
        "start",
        w.floor() == counter(10) && w.high() == counter(10) && w.seen_mask() == u64::MAX,
    );
    check("start bits", w.is_seen(0) && !w.is_seen(64));
    check(
        "below floor",
        w.judge(ReplayRoute::Topic, counter(9)) == Err(ReplayRefusal::BelowFloor),
    );
    check(
        "duplicate start",
        w.judge(ReplayRoute::Request, counter(10)) == Err(ReplayRefusal::Duplicate),
    );
    check("refusals change nothing", w == start());
    let advance = w.judge(ReplayRoute::Topic, counter(13));
    check(
        "advance",
        advance.is_ok_and(|d| d.gap && d.lost == 0) && w.high() == counter(13),
    );
    check(
        "holes",
        w.is_missing(counter(11)) && w.is_missing(counter(12)) && w.pending_holes() == 2,
    );
    let late = w.judge(ReplayRoute::Topic, counter(11));
    check(
        "late topic",
        late == Err(ReplayRefusal::LateTopic) && !w.is_missing(counter(11)),
    );
    check(
        "late topic keeps high",
        w.high() == counter(13) && w.floor() == counter(10),
    );
    check(
        "late topic duplicate",
        w.judge(ReplayRoute::Topic, counter(11)) == Err(ReplayRefusal::Duplicate),
    );
    check(
        "late request delivered",
        w.judge(ReplayRoute::Request, counter(12)).is_ok() && w.pending_holes() == 0,
    );
    let mut jumped = start();
    let _ = jumped.judge(ReplayRoute::Topic, counter(13));
    let jump = jumped.judge(ReplayRoute::Request, counter(100));
    check(
        "jump loss",
        jump.is_ok_and(|d| d.gap && d.lost == 25) && jumped.high() == counter(100),
    );
    check(
        "out of window",
        jumped.judge(ReplayRoute::Topic, counter(36)) == Err(ReplayRefusal::OutOfWindow),
    );
    let mut folded = start();
    folded.apply_history(ReplayRoute::Topic, &[counter(13), counter(11), counter(12)]);
    check("history", folded.pending_holes() == 0);
    // `apply_history` equals repeated `judge`, along a deterministic counter walk.
    for route in [ReplayRoute::Topic, ReplayRoute::Request] {
        let mut seq = [ZERO; 48];
        let mut cur = 1000u64;
        for (i, slot) in seq.iter_mut().enumerate() {
            let k = (i * 7 + 3) % 11;
            *slot = counter(if k < 4 {
                cur + k as u64
            } else if k < 8 {
                cur - (k as u64 * 9)
            } else {
                cur + 70
            });
            cur = cur.max(slot.get());
        }
        let mut w = ReplayWindow::start(counter(1000));
        for c in seq {
            let (floor, high, mask) = (w.floor(), w.high(), w.seen_mask());
            let judged = w.judge(route, c);
            check("judge monotone", w.high() >= high && w.floor() == floor);
            let unchanged = w.high() == high && w.seen_mask() == mask;
            check(
                "refusal leaves the window",
                match judged {
                    Ok(_) => true,
                    Err(ReplayRefusal::LateTopic) => w.high() == high,
                    Err(_) => unchanged,
                },
            );
        }
        let mut h = ReplayWindow::start(counter(1000));
        h.apply_history(route, &seq);
        check("history fold", h == w);
    }
    let kinds = [
        (ReplayRefusal::Stale, Some(1)),
        (ReplayRefusal::Duplicate, Some(2)),
        (ReplayRefusal::OutOfWindow, Some(3)),
        (ReplayRefusal::BelowFloor, Some(4)),
        (ReplayRefusal::Contended, Some(5)),
        (ReplayRefusal::Retired, Some(6)),
        (ReplayRefusal::Older, Some(7)),
        (ReplayRefusal::LateTopic, None),
    ];
    for (r, code) in kinds {
        check(
            "refusal kind",
            r.refusal_kind().map(RefusalKind::wire_code) == code,
        );
    }
    for code in 0..=u8::MAX {
        let kind = RefusalKind::from_wire_code(code);
        check(
            "kind range",
            kind.is_some() == (1..=7).contains(&code)
                && kind.map_or(true, |k| k.wire_code() == code),
        );
    }
    let bound = 1u64 << 48;
    for raw in [0, 1, bound - 1, bound, u64::MAX] {
        check(
            "counter bound",
            SequenceCounter::new(raw).is_ok() == (raw < bound),
        );
        check(
            "start bound",
            StartMillis::new(raw).is_ok() == (raw < bound),
        );
        if let Ok(start) = StartMillis::new(raw) {
            let started = Incarnation::from_start(start, 0x1234_5678);
            check(
                "incarnation value",
                started.get() == (u128::from(raw) << 32 | 0x1234_5678),
            );
            check(
                "incarnation valid",
                Incarnation::new(started.get()) == Ok(started),
            );
        }
    }
    check(
        "incarnation bound",
        Incarnation::new(1 << 80) == Err(E2eError::IncarnationOutOfRange),
    );
}

fn smoke_profile1(check: &mut dyn FnMut(&'static str, bool)) {
    let id = DataId::new(0x1122_3344);
    let declared = [DataId::new(0xdead_beef), id];
    let payload = b"hello-e2e";
    let mut frame = [0u8; 160];
    let Ok(epoch) = Incarnation::new((1000 << 32) | 0xabcd_ef01) else {
        check("incarnation", false);
        return;
    };
    let stamp = SequenceStamp::new(counter(42), epoch);
    let Ok(hdr) = E2eProfile1::protect_origin(OriginKind::Topic, id, stamp, payload) else {
        check("protect topic", false);
        return;
    };
    check(
        "topic header",
        hdr.frame_kind() == FrameKind::Topic && hdr.byte_len() == 32,
    );
    check(
        "topic fields",
        hdr.data_id() == id && hdr.declared_extent() == 41,
    );
    let len = assemble(&hdr, payload, &mut frame);
    let verify = |kind, expected, ids: &[DataId], bytes: &[u8]| {
        E2eProfile1::verify_serialized(kind, expected, ids, bytes).map(|v| v.stamp())
    };
    let view = E2eProfile1::verify_serialized(FrameKind::Topic, id, &declared, &frame[..len]);
    check(
        "topic verify",
        view.is_ok_and(|v| v.payload() == payload && v.stamp() == stamp && v.data_id() == id),
    );
    check(
        "topic stamp",
        hdr.stamp() == stamp && E2eProfile1::extract_stamp(&frame[..len]) == Some(stamp),
    );
    check(
        "topic crc",
        E2eProfile1::stored_crc(FrameKind::Topic, &frame[..len]) == Some(hdr.stored_crc()),
    );
    check(
        "short stamp",
        E2eProfile1::extract_stamp(&frame[..23]).is_none(),
    );
    check(
        "short crc",
        E2eProfile1::stored_crc(FrameKind::Topic, &frame[..31]).is_none(),
    );
    let split = CoveredFrame {
        frame: &frame[..len],
        payload,
    };
    check(
        "split integrity",
        E2eProfile1::check_integrity(FrameKind::Topic, split).is_ok(),
    );
    let wrong = CoveredFrame {
        payload: b"hello-e2f",
        ..split
    };
    check(
        "split corrupt",
        E2eProfile1::check_integrity(FrameKind::Topic, wrong) == Err(E2eError::Corrupt),
    );
    check(
        "topic undeclared",
        verify(FrameKind::Topic, id, &[DataId::new(1)], &frame[..len])
            == Err(E2eError::UndeclaredId),
    );
    check(
        "topic mismatch",
        verify(
            FrameKind::Topic,
            DataId::new(0xdead_beef),
            &declared,
            &frame[..len],
        ) == Err(E2eError::IdentityMismatch),
    );
    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: id,
        declared: &declared,
    };
    let mut window = ReplayWindow::start(counter(40));
    for i in 0..len {
        for bit in [0x01u8, 0x80] {
            let mut bad = frame;
            bad[i] ^= bit;
            check(
                "topic corrupt octet",
                verify(FrameKind::Topic, id, &declared, &bad[..len]) == Err(E2eError::Corrupt),
            );
            check(
                "corrupt not admitted",
                window.admit(slot, &bad[..len]) == Err(AdmitError::Frame(E2eError::Corrupt)),
            );
        }
    }
    let Ok(other) = Incarnation::new(epoch.get() + 1) else {
        check("incarnation", false);
        return;
    };
    let restarted = SlotExpectation {
        incarnation: other,
        ..slot
    };
    check(
        "other incarnation",
        window.admit(restarted, &frame[..len]) == Err(AdmitError::OtherIncarnation(epoch)),
    );
    check(
        "refused frames leave the window",
        window == ReplayWindow::start(counter(40)),
    );
    check(
        "admit",
        window
            .admit(slot, &frame[..len])
            .is_ok_and(|a| a.payload() == payload && a.delivery().gap),
    );
    check("admit moved", window.high() == counter(42));
    check(
        "replay refused",
        window.admit(slot, &frame[..len]) == Err(AdmitError::Replay(ReplayRefusal::Duplicate)),
    );
    check(
        "topic truncated",
        verify(FrameKind::Topic, id, &declared, &frame[..len - 1]).is_err(),
    );

    // WireEnvelope framing composition (`encode_framed` + `decode_framed`).
    let env = E2eEnvelope::origin(OriginKind::Topic, id, &declared, stamp);
    let mut framed = [0u8; 64];
    match encode_framed(&U32BeCodec, &env, &0xCAFE_BABEu32, &mut framed) {
        Ok(n) => {
            check("envelope framed len", n == 36);
            let mut decoded = 0u32;
            check(
                "envelope framed decode",
                decode_framed(&U32BeCodec, &env, &framed[..n], &mut decoded).is_ok()
                    && decoded == 0xCAFE_BABE,
            );
            framed[34] ^= 0x01;
            check(
                "envelope tamper refused",
                decode_framed(&U32BeCodec, &env, &framed[..n], &mut decoded)
                    == Err(UStatusCode::DATA_LOSS),
            );
        }
        Err(_) => check("envelope framed encode", false),
    }

    let client = DataId::new(0x99aa_bbcc);
    let server = DataId::new(0x5566_7788);
    let sent = SequenceStamp::new(counter(5), other);
    let Ok(req) = E2eProfile1::protect_origin(OriginKind::Request, client, sent, b"req") else {
        check("protect request", false);
        return;
    };
    check(
        "request header",
        req.frame_kind() == FrameKind::Request && req.byte_len() == 48,
    );
    let rlen = assemble(&req, b"req", &mut frame);
    check(
        "verify request",
        verify(FrameKind::Request, client, &[client], &frame[..rlen]) == Ok(sent),
    );
    for i in 0..rlen {
        let mut bad = frame;
        bad[i] ^= 0x10;
        check(
            "request corrupt octet",
            verify(FrameKind::Request, client, &[client], &bad[..rlen]).is_err(),
        );
    }
    // Every response row of a small domain: a row decodes exactly when it is legal, and the
    // decoded outcome encodes back to the same row through a sealed reply.
    for result in 0..=5u8 {
        for status in [0u16, 1, 3, 9, 10, 11, 16, 17, 65535] {
            for refusal in 0..=9u8 {
                let row = ResponseFields {
                    result,
                    status,
                    refusal,
                };
                let decoded = row.decode();
                check(
                    "response fields",
                    decoded.map(|_| ()) == row_rule(result, status, refusal),
                );
                let Ok(outcome) = decoded else {
                    continue;
                };
                check("row round trip", outcome.to_fields() == row);
                let reply = ReplyDescriptor {
                    server_id: server,
                    client_id: client,
                    sent_stamp: sent,
                    outcome,
                };
                let Ok(h) = E2eProfile1::protect_reply(&reply, b"rsp") else {
                    check("protect reply", false);
                    continue;
                };
                let n = assemble(&h, b"rsp", &mut frame);
                let Ok(v) = E2eProfile1::verify_serialized(
                    FrameKind::Response,
                    server,
                    &[server],
                    &frame[..n],
                ) else {
                    check("reply verify", false);
                    continue;
                };
                check("reply outcome", v.reply_outcome() == Some(outcome));
                check("reply length", h.byte_len() == 48);
                let outer = UStatusCode::from_raw(i32::from(status));
                let call = ReplyExpectation {
                    client_id: client,
                    sent_stamp: sent,
                    outer_commstatus: outer,
                };
                check("reply echoes", v.check_echo(&call).is_ok());
                let negative = ReplyExpectation {
                    outer_commstatus: UStatusCode::from_raw(-1),
                    ..call
                };
                check(
                    "reply negative outer",
                    v.check_echo(&negative) == Err(EchoError::StatusMismatch),
                );
                let wide = ReplyExpectation {
                    outer_commstatus: UStatusCode::from_raw(65_536 + i32::from(status)),
                    ..call
                };
                check(
                    "reply wide outer",
                    v.check_echo(&wide) == Err(EchoError::StatusMismatch),
                );
            }
        }
    }
    let value = ReplyOutcome::Value.to_fields();
    check(
        "value row",
        (value.result, value.status, value.refusal) == (0, 0, 0),
    );
    for (kind, size, offset) in [
        (FrameKind::Topic, 32, 24),
        (FrameKind::Request, 48, 40),
        (FrameKind::Response, 48, 40),
    ] {
        check(
            "frame kind sizes",
            kind.header_size() == size && kind.crc_offset() == offset,
        );
    }

    // Multi-span Profile 1: adjacent spans equal contiguous CRC; non-adjacent spans ignore padding.
    let adj = [
        CoveredSpan { offset: 0, len: 4 },
        CoveredSpan { offset: 4, len: 5 },
    ];
    let Ok(adj_hdr) =
        E2eProfile1::protect_origin_spans(OriginKind::Topic, id, stamp, payload, &adj)
    else {
        check("multi-span adjacent protect", false);
        return;
    };
    check(
        "multi-span adjacent eq",
        adj_hdr.as_bytes() == hdr.as_bytes(),
    );
    let mut padded = [0u8; 16];
    padded[0..4].copy_from_slice(b"ABCD");
    padded[4..8].copy_from_slice(&[0xaa, 0xbb, 0xcc, 0xdd]);
    padded[8..12].copy_from_slice(b"WXYZ");
    padded[12..16].copy_from_slice(&[0x11, 0x22, 0x33, 0x44]);
    let non_adj = [
        CoveredSpan { offset: 0, len: 4 },
        CoveredSpan { offset: 8, len: 4 },
    ];
    let Ok(na_hdr) =
        E2eProfile1::protect_origin_spans(OriginKind::Topic, id, stamp, &padded, &non_adj)
    else {
        check("multi-span non-adjacent protect", false);
        return;
    };
    let na_len = assemble(&na_hdr, &padded, &mut frame);
    frame[32 + 5] ^= 0xff;
    frame[32 + 14] ^= 0xff;
    check(
        "multi-span padding ignored",
        E2eProfile1::verify_spans(FrameKind::Topic, id, &declared, &frame[..na_len], &non_adj)
            .is_ok_and(|v| v.span(0) == Some(b"ABCD") && v.span(1) == Some(b"WXYZ")),
    );
    frame[32 + 9] ^= 0x01;
    check(
        "multi-span bit flip caught",
        E2eProfile1::verify_spans(FrameKind::Topic, id, &declared, &frame[..na_len], &non_adj)
            == Err(E2eError::Corrupt),
    );
}

pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    smoke_checksum(check);
    smoke_data_id(check);
    smoke_replay(check);
    smoke_profile1(check);
}
