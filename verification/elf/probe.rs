// SPDX-License-Identifier: Apache-2.0
//! `up-elf-check` probe for up-wire-e2e: opaque inputs keep every public operation live in
//! the linked bare-metal image across all 5 targets under the 4096 B stack budget.

use core::hint::black_box;
use up_core::{UCode, UStatusCode, WireEnvelope};
use up_wire_e2e::{
    sha256, AdmitError, CanonicalEndpoint, CoveredFrame, CoveredSpan, Crc64Block, Crc64Xz, DataId,
    DataIdError, DataIdTuple, E2eEnvelope, E2eError, E2eProfile1, EchoError, EncodedEndpoint,
    EndpointError, FrameKind, Incarnation, OriginKind, ProtectedHeader, RefusalKind, ReplayRefusal,
    ReplayRoute, ReplayWindow, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields,
    RouteResources, SequenceCounter, SequenceStamp, SlotExpectation, StartMillis, VerifiedPayload,
    VerifiedSpans,
};

#[inline(always)]
fn fold(bytes: &[u8]) -> u8 {
    let mut acc = 0u8;
    for b in bytes {
        acc ^= *b;
    }
    acc
}

#[inline(always)]
fn ep<'a>(authority: &'a [u8], ids: &[u16; 5], resource_id: u16) -> CanonicalEndpoint<'a> {
    CanonicalEndpoint {
        authority,
        type_id: ids[0],
        instance_id: ids[1],
        major_version: ids[2].to_be_bytes()[1],
        resource_id,
    }
}

#[inline(always)]
fn see_id(id: Result<DataId, DataIdError>) {
    match id {
        Ok(d) => {
            black_box(u32::from_be_bytes(d.to_big_endian()));
        }
        Err(e) => see_data_id_error(&e),
    }
}

#[inline(always)]
fn see_data_id_error(e: &DataIdError) {
    let owned: DataIdError = <DataIdError as Clone>::clone(black_box(e));
    black_box(match owned {
        DataIdError::UnknownKind => 0u8,
        DataIdError::Source(EndpointError::AuthorityTooLong) => 1,
        DataIdError::Source(EndpointError::InvalidAuthority) => 4,
        DataIdError::Sink(_) => 2,
        _ => 3,
    });
}

#[inline(always)]
fn see_echo_error(e: &EchoError) {
    let owned: EchoError = <EchoError as Clone>::clone(black_box(e));
    black_box(match owned {
        EchoError::NotAResponse => 0u8,
        EchoError::ClientMismatch => 1,
        EchoError::StampMismatch => 2,
        EchoError::StatusMismatch => 3,
    });
}

#[inline(always)]
fn see_endpoint(e: EncodedEndpoint<'_>) {
    black_box(e.authority_len());
    black_box(fold(e.authority_bytes()));
    black_box(fold(&e.field_octets()));
}

#[inline(always)]
fn see_tuple(t: &Result<DataIdTuple<'_>, DataIdError>) {
    match t {
        Ok(t) => {
            black_box(t.kind_tag());
        }
        Err(e) => see_data_id_error(e),
    }
}

#[inline(always)]
fn see_error(e: E2eError) {
    black_box(e.to_status_code().raw_code());
    black_box(match e {
        E2eError::Corrupt => 0u8,
        E2eError::UndeclaredId => 1,
        E2eError::IdentityMismatch => 2,
        E2eError::InvalidSpan => 4,
        _ => 3,
    });
}

/// Out of line, so the materialized tuple is this frame's only 296-byte buffer.
#[inline(never)]
fn see_materialized(t: &Result<DataIdTuple<'_>, DataIdError>) -> u8 {
    match t {
        Ok(t) => fold(t.materialize().as_bytes()),
        Err(_) => 0,
    }
}

#[inline(always)]
fn see_stamp(s: SequenceStamp) {
    black_box(s.counter.get());
    black_box(s.incarnation.get().to_be_bytes()[15]);
}

#[inline(always)]
fn see_header(r: &Result<ProtectedHeader, E2eError>) {
    match r {
        Ok(h) => {
            let copy: ProtectedHeader = *h;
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

#[inline(always)]
fn see_verified(v: VerifiedPayload<'_>, call: &ReplyExpectation) {
    black_box(fold(v.payload()));
    black_box(matches!(v.frame_kind(), FrameKind::Topic));
    black_box(v.data_id().to_big_endian());
    see_stamp(v.stamp());
    if let Some(outcome) = v.reply_outcome() {
        let row = outcome.to_fields();
        black_box((row.result, row.status, row.refusal));
    }
    match v.check_echo(call) {
        Ok(()) => {
            black_box(true);
        }
        Err(e) => {
            black_box(false);
            see_echo_error(&e);
        }
    }
}

/// Out of line, so the sealed header is built directly in this frame's only `Result`.
#[inline(never)]
fn see_origin(kind: OriginKind, id: DataId, stamp: SequenceStamp, payload: &[u8]) {
    see_header(&E2eProfile1::protect_origin(kind, id, stamp, payload));
}

/// Out of line, like [`see_origin`].
#[inline(never)]
fn see_reply(reply: &ReplyDescriptor, payload: &[u8]) {
    see_header(&E2eProfile1::protect_reply(reply, payload));
}

#[inline(always)]
fn see_verified_spans(v: VerifiedSpans<'_, '_>, call: &ReplyExpectation) {
    black_box(v.span_count());
    if let Some(sp) = v.span(0) {
        black_box(fold(sp));
    }
    black_box(matches!(v.frame_kind(), FrameKind::Topic));
    black_box(v.data_id().to_big_endian());
    see_stamp(v.stamp());
    if let Some(outcome) = v.reply_outcome() {
        let row = outcome.to_fields();
        black_box((row.result, row.status, row.refusal));
    }
    match v.check_echo(call) {
        Ok(()) => {
            black_box(true);
        }
        Err(e) => {
            black_box(false);
            see_echo_error(&e);
        }
    }
}

#[inline(never)]
fn see_origin_spans(
    kind: OriginKind,
    id: DataId,
    stamp: SequenceStamp,
    payload: &[u8],
    spans: &[CoveredSpan],
) {
    see_header(&E2eProfile1::protect_origin_spans(
        kind, id, stamp, payload, spans,
    ));
}

#[inline(never)]
fn see_reply_spans(reply: &ReplyDescriptor, payload: &[u8], spans: &[CoveredSpan]) {
    see_header(&E2eProfile1::protect_reply_spans(reply, payload, spans));
}

#[inline(never)]
#[no_mangle]
pub fn audit_checksum(head: &[u8], tail: &[u8], v64: u64) {
    let c = Crc64Xz::initial().update(head).update(tail);
    black_box(Crc64Xz::step_bit(v64));
    black_box(Crc64Xz::feed_byte(v64, v64.to_be_bytes()[7]));
    black_box(c.finalize());
    black_box(Crc64Xz::compute(head));
    black_box(Crc64Xz::compute_pair(head, tail));
    black_box(Crc64Xz::single_octet_fault(head, tail));
    let blk = Crc64Block::seal(head, tail);
    black_box(blk.verify());
    let (h, p) = blk.covered();
    black_box(fold(h) ^ fold(p));
    let (h, t, p) = blk.serialize();
    black_box(fold(h) ^ fold(&t) ^ fold(p));
    if let Some(d) = sha256(head) {
        black_box(fold(&d));
    }
}

#[inline(never)]
#[no_mangle]
pub fn audit_data_id(auth: &[u8], sink_auth: &[u8], ids: &[u16; 5], kind_tag: u8, has_sink: bool) {
    let (resource, route) = (ids[3], ids[4]);
    let source = ep(auth, ids, black_box(resource));
    let dest = ep(sink_auth, ids, black_box(route));
    match source.encode_bytes() {
        Ok(e) => see_endpoint(e),
        Err(e) => {
            black_box(matches!(e, EndpointError::ReservedType));
        }
    }
    let resources = RouteResources {
        source: resource,
        route,
        sink: if has_sink { Some(route) } else { None },
    };
    black_box(DataIdTuple::is_topic_resource(resource));
    black_box(DataIdTuple::is_method_resource(resource));
    black_box(DataIdTuple::check_wire_resources(kind_tag, resources).is_ok());
    see_id(DataId::derive_publish(source, route));
    see_id(DataId::derive_request(source, route, dest));
    see_id(DataId::derive_response(source, route));
    see_id(DataId::derive_notification(source, route, dest));
    let sink = if has_sink { Some(dest) } else { None };
    see_id(DataId::derive_from_wire_tag(kind_tag, source, route, sink));
    see_tuple(&DataIdTuple::for_publish(source, route));
    see_tuple(&DataIdTuple::for_request(source, route, dest));
    see_tuple(&DataIdTuple::for_response(source, route));
    see_tuple(&DataIdTuple::for_notification(source, route, dest));
    let tuple = DataIdTuple::from_wire_tag(kind_tag, source, route, sink);
    if let Ok(t) = &tuple {
        black_box(t.kind_tag());
        see_endpoint(t.sender());
        black_box(fold(&t.route_octets()));
        if let Some(s) = t.sink() {
            see_endpoint(s);
        }
    }
    black_box(see_materialized(&tuple));
    if let Some(digest) = sha256(auth) {
        see_id(Ok(DataId::from_digest(&digest)));
    }
    see_id(Ok(DataId::new(u32::from(route))));
}

/// A checked stamp from raw numbers, reaching both ways to build an incarnation.
#[inline(always)]
fn stamp_of(counter: u64, start_ms: u64, entropy: u32) -> Option<SequenceStamp> {
    let Ok(counter) = SequenceCounter::new(counter) else {
        return None;
    };
    let Ok(start) = StartMillis::new(start_ms) else {
        return None;
    };
    black_box(start.get());
    let packed = Incarnation::from_start(start, entropy);
    let Ok(checked) = Incarnation::new(packed.get()) else {
        return None;
    };
    Some(SequenceStamp::new(counter, checked))
}

#[inline(never)]
#[no_mangle]
pub fn audit_replay(start: u64, nums: &[u64; 2], is_req: bool, history: &[SequenceCounter]) {
    let route = if is_req {
        ReplayRoute::Request
    } else {
        ReplayRoute::Topic
    };
    for refusal in [
        black_box(ReplayRefusal::Stale),
        black_box(ReplayRefusal::LateTopic),
    ] {
        black_box(refusal.refusal_kind().map(RefusalKind::wire_code));
    }
    let (Ok(start), Ok(counter)) = (SequenceCounter::new(start), SequenceCounter::new(nums[0]))
    else {
        return;
    };
    let mut w = ReplayWindow::start(start);
    black_box(w.floor().get());
    black_box(w.high().get());
    black_box(w.seen_mask());
    black_box(w.is_seen(nums[1]));
    black_box(w.evicted(nums[1]));
    black_box(w.is_missing(counter));
    black_box(w.pending_holes());
    match w.judge(route, counter) {
        Ok(d) => {
            black_box(d.lost ^ u64::from(d.gap));
        }
        Err(e) => {
            black_box(matches!(e, ReplayRefusal::LateTopic));
        }
    }
    w.apply_history(route, history);
    black_box(w.floor().get() ^ w.high().get() ^ w.seen_mask());
}

/// The receiver's combined path: verify, then judge.
#[inline(never)]
#[no_mangle]
pub fn audit_admit(
    frame: &[u8],
    declared: &[DataId],
    id: u32,
    start: u64,
    is_req: bool,
    call: &ReplyExpectation,
) {
    let Ok(start) = SequenceCounter::new(start) else {
        return;
    };
    let route = if is_req {
        ReplayRoute::Request
    } else {
        ReplayRoute::Topic
    };
    let slot = SlotExpectation {
        route,
        incarnation: call.sent_stamp.incarnation,
        source_id: DataId::new(id),
        declared,
    };
    let mut w = ReplayWindow::start(start);
    match w.admit(slot, frame) {
        Ok(a) => {
            black_box(a.delivery().lost);
            black_box(fold(a.payload()));
            see_verified(a.verified(), call);
        }
        Err(e) => {
            black_box(match e {
                AdmitError::Frame(_) => 0u8,
                AdmitError::OtherIncarnation(_) => 1,
                AdmitError::Replay(_) => 2,
            });
        }
    }
    black_box(w.high().get() ^ w.seen_mask());
}

#[inline(never)]
#[no_mangle]
pub fn audit_envelope(
    id: DataId,
    declared: &[DataId],
    sent_stamp: SequenceStamp,
    payload: &[u8],
    frame: &[u8],
) {
    let env = E2eEnvelope::origin(OriginKind::Topic, id, declared, sent_stamp);
    black_box((
        env.header_len(),
        env.trailer_len(),
        env.frame_kind().header_size(),
        env.expected_id().raw,
        env.declared().len(),
    ));
    let mut hdr = [0u8; 32];
    let mut tail = [];
    black_box(env.seal(&mut hdr, payload, &mut tail).is_ok());
    black_box(env.verify(frame).is_ok());

    let reply_desc = ReplyDescriptor {
        server_id: id,
        client_id: id,
        sent_stamp,
        outcome: ReplyOutcome::Value,
    };
    let reply_env = E2eEnvelope::reply(reply_desc, declared);
    let mut rhdr = [0u8; 48];
    black_box(reply_env.seal(&mut rhdr, payload, &mut tail).is_ok());
    black_box(reply_env.verify(frame).is_ok());
}

#[inline(never)]
#[no_mangle]
pub fn audit_profile1(
    frame: &[u8],
    payload: &[u8],
    declared: &[DataId],
    nums: &[u64; 4],
    codes: &[u16; 4],
    sel: u8,
) {
    let [id_raw, counter, start_ms, entropy] = *nums;
    let [result, status, refusal, outer] = *codes;
    let kind = if sel == 0 {
        FrameKind::Topic
    } else if sel == 1 {
        FrameKind::Request
    } else {
        FrameKind::Response
    };
    let id = DataId::new(u32::from_be_bytes([
        id_raw.to_be_bytes()[4],
        id_raw.to_be_bytes()[5],
        id_raw.to_be_bytes()[6],
        id_raw.to_be_bytes()[7],
    ]));
    let _ = black_box(E2eProfile1);
    see_error(black_box(E2eError::Corrupt));
    black_box(kind.header_size());
    black_box(kind.crc_offset());
    black_box(E2eProfile1::stored_crc(kind, frame));
    if let Some(s) = E2eProfile1::extract_stamp(frame) {
        see_stamp(s);
    }
    black_box(E2eProfile1::check_integrity(kind, CoveredFrame { frame, payload }).is_ok());
    if let Err(e) = E2eProfile1::classify_id(id, declared, id) {
        see_error(e);
    }
    let refusal_u8 = refusal.to_be_bytes()[1];
    black_box(RefusalKind::from_wire_code(refusal_u8).map(RefusalKind::wire_code));
    let row = ResponseFields {
        result: result.to_be_bytes()[1],
        status,
        refusal: refusal_u8,
    };
    let outcome = match row.decode() {
        Ok(outcome) => outcome,
        Err(e) => {
            see_error(e);
            ReplyOutcome::Value
        }
    };
    let entropy_u32 = u32::from_be_bytes([
        entropy.to_be_bytes()[4],
        entropy.to_be_bytes()[5],
        entropy.to_be_bytes()[6],
        entropy.to_be_bytes()[7],
    ]);
    let Some(sent_stamp) = stamp_of(counter, start_ms, entropy_u32) else {
        return;
    };
    let call = ReplyExpectation {
        client_id: id,
        sent_stamp,
        outer_commstatus: UStatusCode::from_raw(i32::from(outer)),
    };
    match E2eProfile1::verify_serialized(kind, id, declared, frame) {
        Ok(v) => see_verified(v, &call),
        Err(e) => see_error(e),
    }
    let origin = if sel == 1 {
        OriginKind::Request
    } else {
        OriginKind::Topic
    };
    see_origin(origin, id, sent_stamp, payload);
    let reply = ReplyDescriptor {
        server_id: id,
        client_id: id,
        sent_stamp,
        outcome,
    };
    see_reply(&reply, payload);
    let spans = [
        CoveredSpan { offset: 0, len: 2 },
        CoveredSpan { offset: 3, len: 2 },
    ];
    black_box(E2eProfile1::check_integrity_spans(kind, frame, &spans).is_ok());
    match E2eProfile1::verify_spans(kind, id, declared, frame, &spans) {
        Ok(vs) => see_verified_spans(vs, &call),
        Err(e) => see_error(e),
    }
    see_origin_spans(origin, id, sent_stamp, payload, &spans);
    see_reply_spans(&reply, payload, &spans);
}

/// Entry driven by the `up-elf-check` runtime; opaque inputs keep every public operation live.
pub fn up_audit_entry() {
    see_data_id_error(black_box(&DataIdError::Source(
        EndpointError::AuthorityTooLong,
    )));
    see_echo_error(black_box(&EchoError::StatusMismatch));
    let head: &[u8] = black_box(b"1234");
    let tail: &[u8] = black_box(b"56789");
    audit_checksum(head, tail, black_box(0x0123_4567_89ab_cdef));
    let ids: &[u16; 5] = black_box(&[1, 2, 3, 0x8001, 0]);
    audit_data_id(head, tail, ids, black_box(0), black_box(false));
    let (Ok(c3), Ok(c5), Ok(c70), Some(sent_stamp)) = (
        SequenceCounter::new(3),
        SequenceCounter::new(5),
        SequenceCounter::new(70),
        stamp_of(black_box(3), black_box(4), black_box(5)),
    ) else {
        return;
    };
    let counters = [c3, c5, c70];
    let history: &[SequenceCounter] = black_box(&counters);
    audit_replay(black_box(1), black_box(&[2, 3]), black_box(true), history);
    let frame: &[u8] = black_box(&[0u8; 48]);
    let ids = [DataId::new(7), DataId::new(9)];
    let declared: &[DataId] = black_box(&ids);
    let call = ReplyExpectation {
        client_id: DataId::new(7),
        sent_stamp,
        outer_commstatus: UStatusCode::from_code(UCode::Ok),
    };
    audit_admit(
        frame,
        declared,
        black_box(7),
        black_box(1),
        black_box(false),
        &call,
    );
    audit_envelope(DataId::new(7), declared, sent_stamp, tail, frame);
    let nums: &[u64; 4] = black_box(&[7, 1, 2, 3]);
    let codes: &[u16; 4] = black_box(&[0, 0, 0, 0]);
    audit_profile1(frame, tail, declared, nums, codes, black_box(2));
}
