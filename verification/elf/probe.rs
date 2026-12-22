// SPDX-License-Identifier: Apache-2.0
//! check-target-elf probe for up-wire-e2e C2: opaque inputs keep every public operation of
//! `checksum`, `data_id`, `replay` and `profile1` (and every derived `Clone`) in the linked image.
//!
//! Results are observed as scalars (`black_box` of a `u8`/`u32`/`u64`/`bool`, or an inlined XOR
//! fold over bytes), never by escaping a whole aggregate, so the probe itself adds no `memcpy`.

use core::hint::black_box;
use up_wire_e2e::checksum::{sha256, Crc64Block, Crc64Xz};
use up_wire_e2e::data_id::{CanonicalEndpoint, DataId, DataIdTuple, EncodedEndpoint};
use up_wire_e2e::profile1::{
    E2eError, E2eProfile1, FrameKind, ProtectedHeader, ReplyDescriptor, ReplyExpectation,
};
use up_wire_e2e::replay::{ReplayDecision, ReplayRefusal, ReplayRoute, ReplayWindow, SequenceStamp};

#[inline(always)]
fn fold(bytes: &[u8]) -> u8 {
    let mut acc = 0u8;
    for b in bytes {
        acc ^= *b;
    }
    acc
}

#[inline(always)]
fn ep<'a>(authority: &'a [u8], ids: &[u64; 5], resource_id: u64) -> CanonicalEndpoint<'a> {
    CanonicalEndpoint { authority, type_id: ids[0], instance_id: ids[1], major_version: ids[2], resource_id }
}

#[inline(always)]
fn see_id(id: Option<DataId>) {
    black_box(id.map(|d| u32::from_be_bytes(d.to_big_endian())));
}

#[inline(always)]
fn see_endpoint(e: Option<EncodedEndpoint<'_>>) {
    if let Some(e) = e {
        black_box(e.authority_len());
        black_box(fold(e.authority_bytes()));
        black_box(fold(&e.field_octets()));
    }
}

#[inline(always)]
fn see_tuple(t: &Option<DataIdTuple<'_>>) {
    if let Some(t) = t {
        black_box(t.kind_tag());
    }
}

#[inline(always)]
fn see_error(e: E2eError) {
    black_box(match e {
        E2eError::Corrupt => 0u8,
        E2eError::UndeclaredId => 1,
        E2eError::IdentityMismatch => 2,
        _ => 3,
    });
}

/// Out of line, so the materialized tuple is this frame's only 296-byte buffer.
#[inline(never)]
fn see_materialized(t: &Option<DataIdTuple<'_>>) -> u8 {
    match t {
        Some(t) => {
            let bytes = t.materialize();
            fold(&bytes.0) ^ (bytes.1 as u8)
        }
        None => 0,
    }
}

#[inline(always)]
fn see_stamp(s: SequenceStamp) {
    black_box(s.counter);
    black_box(s.incarnation as u64);
}

#[inline(always)]
fn see_header(r: &Result<ProtectedHeader, E2eError>) {
    match r {
        Ok(h) => {
            let copy: ProtectedHeader = h.clone();
            black_box(copy.byte_len());
            black_box(matches!(h.frame_kind(), FrameKind::Topic));
            black_box(h.byte_len());
            black_box(fold(h.as_bytes()));
            black_box(h.data_id().to_big_endian());
            black_box(h.declared_extent());
            see_stamp(h.stamp());
            black_box(h.stored_crc());
        }
        Err(e) => see_error(*e),
    }
}

/// Out of line, so the sealed header is built directly in this frame's only `Result`.
#[inline(never)]
fn see_origin(id: DataId, counter: u64, start_ms: u64, entropy: u32, is_req: bool, payload: &[u8]) {
    see_header(&E2eProfile1::protect_origin(id, counter, start_ms, entropy, is_req, payload));
}

/// Out of line, like [`see_origin`].
#[inline(never)]
fn see_reply(reply: &ReplyDescriptor, payload: &[u8]) {
    see_header(&E2eProfile1::protect_reply(reply, payload));
}

#[no_mangle]
pub fn audit_checksum(head: &[u8], tail: &[u8], v64: u64) {
    let c = Crc64Xz::initial().clone().update(head).update(tail);
    black_box(Crc64Xz::step_bit(v64));
    black_box(Crc64Xz::feed_byte(v64, v64 as u8));
    black_box(c.finalize());
    black_box(Crc64Xz::compute(head));
    black_box(Crc64Xz::compute_pair(head, tail));
    black_box(Crc64Xz::single_octet_fault(head, tail));
    let blk = Crc64Block::seal(head, tail).clone();
    black_box(blk.verify());
    let (h, p) = blk.covered();
    black_box(fold(h) ^ fold(p));
    let (h, t, p) = blk.serialize();
    black_box(fold(h) ^ fold(&t) ^ fold(p));
    black_box(fold(&sha256(head)));
}

#[no_mangle]
pub fn audit_data_id(auth: &[u8], sink_auth: &[u8], ids: &[u64; 5], kind_tag: u8, has_sink: bool) {
    let (resource, route) = (ids[3], ids[4]);
    see_endpoint(ep(auth, ids, black_box(resource)).clone().encode_bytes().map(|e| e.clone()));
    let sink = if has_sink { Some(ep(sink_auth, ids, black_box(route))) } else { None };
    let sink_res = if has_sink { Some(route) } else { None };
    black_box(DataIdTuple::is_topic_resource(resource));
    black_box(DataIdTuple::is_method_resource(resource));
    black_box(DataIdTuple::is_valid_wire_resource_domain(kind_tag, resource, route, sink_res));
    see_id(DataId::derive_publish(ep(auth, ids, black_box(resource)), route));
    see_id(DataId::derive_request(ep(auth, ids, black_box(resource)), route, ep(sink_auth, ids, black_box(route))));
    see_id(DataId::derive_response(ep(auth, ids, black_box(resource)), route));
    see_id(DataId::derive_notification(ep(auth, ids, black_box(resource)), route, ep(sink_auth, ids, black_box(route))));
    see_id(DataId::derive_from_wire_tag(kind_tag, ep(auth, ids, black_box(resource)), route, sink));
    see_tuple(&DataIdTuple::for_publish(ep(auth, ids, black_box(resource)), route));
    see_tuple(&DataIdTuple::for_request(ep(auth, ids, black_box(resource)), route, ep(sink_auth, ids, black_box(route))));
    see_tuple(&DataIdTuple::for_response(ep(auth, ids, black_box(resource)), route));
    see_tuple(&DataIdTuple::for_notification(ep(auth, ids, black_box(resource)), route, ep(sink_auth, ids, black_box(route))));
    let sink = if has_sink { Some(ep(sink_auth, ids, black_box(route))) } else { None };
    // `derive_id` itself is reached through the in-crate `derive_*` entry points above.
    let tuple = DataIdTuple::from_wire_tag(kind_tag, ep(auth, ids, black_box(resource)), route, sink);
    if let Some(t) = &tuple {
        black_box(t.clone().kind_tag());
        black_box(t.kind_tag());
        see_endpoint(Some(t.sender()));
        black_box(fold(&t.route_octets()));
        see_endpoint(t.sink());
    }
    black_box(see_materialized(&tuple));
    let digest = sha256(auth);
    see_id(Some(DataId::new(route as u32)));
    see_id(Some(DataId::from_digest(&digest)));
}

#[no_mangle]
pub fn audit_replay(floor_start: u64, counter: u64, start_ms: u64, entropy: u32, is_req: bool, history: &[u64]) {
    let route = if is_req { ReplayRoute::Request } else { ReplayRoute::Topic }.clone();
    let stamp = SequenceStamp::new(counter, start_ms as u128).clone();
    black_box(stamp.is_wire_valid());
    if let Some(s) = SequenceStamp::from_parts(counter, start_ms, entropy) {
        see_stamp(s);
    }
    black_box(black_box(ReplayRefusal::Stale).clone().wire_code());
    black_box(black_box(ReplayRefusal::LateTopic).wire_code());
    let w = ReplayWindow::start(floor_start).clone();
    black_box(w.floor());
    black_box(w.high());
    black_box(w.seen_mask());
    black_box(w.is_seen(counter));
    black_box(w.evicted(counter));
    black_box(w.is_missing(counter));
    black_box(w.pending_holes());
    let dec: ReplayDecision = w.judge(route, counter).clone();
    black_box(dec.window.high() ^ dec.lost ^ u64::from(dec.gap));
    black_box(dec.refusal.map(|why| why.wire_code()));
    let after = w.apply_history(route, history);
    black_box(after.floor() ^ after.high() ^ after.seen_mask());
}

#[no_mangle]
pub fn audit_profile1(frame: &[u8], payload: &[u8], declared: &[DataId], nums: &[u64; 4], codes: &[u16; 4], sel: u8) {
    let [id_raw, counter, start_ms, entropy] = *nums;
    let [result_code, status_code, refusal_code, outer] = *codes;
    let kind = if sel == 0 {
        FrameKind::Topic
    } else if sel == 1 {
        FrameKind::Request
    } else {
        FrameKind::Response
    }
    .clone();
    let id = DataId::new(id_raw as u32);
    let _ = black_box(E2eProfile1.clone());
    see_error(black_box(E2eError::Corrupt).clone());
    black_box(kind.header_size());
    black_box(kind.crc_offset());
    black_box(E2eProfile1::stored_crc(kind, frame));
    see_stamp(E2eProfile1::extract_stamp(frame));
    black_box(E2eProfile1::is_valid_response_tuple(
        u128::from(result_code),
        u128::from(status_code),
        u128::from(refusal_code),
    ));
    if let Err(e) = E2eProfile1::check_response_fields(result_code as u8, status_code, refusal_code as u8) {
        see_error(e);
    }
    black_box(E2eProfile1::check_method_fields(kind, frame));
    black_box(E2eProfile1::check_integrity(kind, frame, payload, true));
    if let Err(e) = E2eProfile1::classify_id(id, declared, id) {
        see_error(e);
    }
    match E2eProfile1::verify_serialized(kind, id, declared, frame) {
        Ok(s) => see_stamp(s),
        Err(e) => see_error(e),
    }
    let exp = ReplyExpectation {
        client_id: id,
        sent_stamp: SequenceStamp::new(counter, start_ms as u128),
        outer_commstatus: i32::from(outer as i16),
    }
    .clone();
    black_box(E2eProfile1::echoes_request(&exp, frame));
    see_origin(id, counter, start_ms, entropy as u32, sel == 1, payload);
    let reply = ReplyDescriptor {
        server_id: id,
        client_id: id,
        sent_stamp: SequenceStamp::new(counter, start_ms as u128),
        result_code: result_code as u8,
        status_code,
        refusal_code: refusal_code as u8,
    }
    .clone();
    see_reply(&reply, payload);
}

/// Entry driven by the harness runtime; `black_box` keeps every probe live.
pub fn uvh_audit_entry() {
    let head: &[u8] = black_box(b"1234");
    let tail: &[u8] = black_box(b"56789");
    audit_checksum(head, tail, black_box(0x0123_4567_89ab_cdef));
    let ids: &[u64; 5] = black_box(&[1, 2, 3, 0x8001, 0]);
    audit_data_id(head, tail, ids, black_box(0), black_box(false));
    let history: &[u64] = black_box(&[3, 5, 4, 70]);
    audit_replay(black_box(1), black_box(2), black_box(3), black_box(4), black_box(true), history);
    let frame: &[u8] = black_box(&[0u8; 48]);
    let ids = [DataId::new(7), DataId::new(9)];
    let declared: &[DataId] = black_box(&ids);
    let nums: &[u64; 4] = black_box(&[7, 1, 2, 3]);
    let codes: &[u16; 4] = black_box(&[0, 0, 0, 0]);
    audit_profile1(frame, tail, declared, nums, codes, black_box(2));
}
