// SPDX-License-Identifier: Apache-2.0
//! Live end-to-end cross-wire interoperability tests composing:
//! - `up-core` (`WireCodec`, `WireEnvelope`, `encode_framed`, `decode_framed`, `Loopback`, `Tx`, `Rx`)
//! - `up-wire-xcdrv2` (`Xcdr2Codec`, `Xcdr2Wire`, `Xcdr2BodyBuf`)
//! - `up-wire-protobuf-core` (`ProtobufUuidCodec`, `ProtobufStatusCodec`, `ProtobufUUriCodec`,
//!   `ProtobufAttributesCodec`, `ProtobufMessageCodec`, `UriDescriptor::PackedAdapter`)
//! - `up-wire-e2e` (`E2eEnvelope`, `E2eProfile1`, `ReplayWindow`, `ReplyDescriptor`)

use up_core::attributes::{
    EncodingId, MethodAddress, ReplyAddress, TopicAddress, UAttributes, UAttributesRef, UMessage,
    UMessageType, UPriority,
};
use up_core::frame::{AdmissionPath, TransportOrigin};
use up_core::profiles::CompactBus;
use up_core::time::TtlMs;
use up_core::wire::{WireCodec, decode_framed, encode_framed};
use up_core::{
    AuthorityName, EntityId, RefusalCode, RouteDirection, RouteSetup, RouteSpec, Rx, Tx, UCode,
    UStatusCode, UUID, UUri,
};
use up_wire_e2e::{
    AdmitError, CanonicalEndpoint, DataId, E2eEnvelope, E2eError, E2eProfile1, FrameKind,
    Incarnation, OriginKind, RefusalKind, ReplayRefusal, ReplayRoute, ReplayWindow,
    ReplyDescriptor, ReplyExpectation, ReplyOutcome, SequenceCounter, SequenceStamp,
    SlotExpectation, StartMillis,
};
use up_wire_e2e_diag_wire_interop::{
    AdmittedDecodeError, INTEROP_PROTOBUF_FORMAT, INTEROP_XCDR2_FORMAT, SessionSummary,
    TELEMETRY_BODY_LEN, TELEMETRY_BOUNDS, TELEMETRY_FIELDS, TELEMETRY_FRAME_LEN, admit_and_decode,
    recv_admitted_from_bus, run_no_std_mixed_loopback_session, seal_message, send_framed_over_bus,
    verified_payload, verify_and_decode,
};
use up_wire_protobuf_core::{
    MAX_UUID_LEN, OwnedMessage, OwnedStatus, PROTOBUF_WIRE_FORMAT_ID, ProtobufAttributesCodec,
    ProtobufMessageCodec, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec, UriDescriptor,
};
use up_wire_xcdrv2::{Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Primitive, Xcdr2Wire};

type TestResult = Result<(), Box<dyn core::error::Error>>;

fn v7(ts: u64, seq: u64) -> UUID {
    UUID::from_words((ts << 16) | 0x7000, 0x8000_0000_0000_0000 | seq)
}

fn make_uri(auth: &str, type_id: u16, inst: u16, res: u16) -> Result<UUri, UStatusCode> {
    let host = AuthorityName::from_utf8_bytes(auth.as_bytes())
        .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
    Ok(UUri::new(
        host,
        EntityId::from_parts(type_id, inst),
        1,
        res,
    )?)
}

fn pack_telemetry(
    codec: &Xcdr2Codec<'_, 32>,
    active: bool,
    torque_nm: i16,
    timestamp_ms: u64,
    wheels: [u16; 4],
    steering_mdeg: i32,
) -> Result<Xcdr2BodyBuf<32>, Box<dyn core::error::Error>> {
    let active_enc = Xcdr2Primitive::Boolean.encode_scalar(u64::from(active))?;
    let torque_enc = Xcdr2Primitive::I16.encode_signed(i64::from(torque_nm))?;
    let ts_enc = Xcdr2Primitive::U64.encode_scalar(timestamp_ms)?;
    let mut wheel_bytes = [0u8; 8];
    for (idx, speed) in wheels.iter().enumerate() {
        let start = idx * 2;
        if let Some(dst) = wheel_bytes.get_mut(start..start + 2) {
            dst.copy_from_slice(&speed.to_le_bytes());
        }
    }
    let steer_enc = Xcdr2Primitive::I32.encode_signed(i64::from(steering_mdeg))?;
    let mut body = Xcdr2BodyBuf::<32>::new();
    codec.pack(
        &[
            active_enc.as_bytes(),
            torque_enc.as_bytes(),
            ts_enc.as_bytes(),
            &wheel_bytes,
            steer_enc.as_bytes(),
        ],
        &mut body,
    )?;
    assert_eq!(body.len(), TELEMETRY_BODY_LEN);
    Ok(body)
}

fn assert_telemetry_values(
    codec: &Xcdr2Codec<'_, 32>,
    body: &Xcdr2BodyBuf<32>,
    active: bool,
    torque_nm: i16,
    timestamp_ms: u64,
    wheels: [u16; 4],
    steering_mdeg: i32,
) -> TestResult {
    let view = codec.view(body)?;
    assert_eq!(view.members().remaining(), 5);
    assert_eq!(
        Xcdr2Primitive::Boolean.decode_scalar(view.member(0).ok_or("missing active member")?)?,
        u64::from(active)
    );
    assert_eq!(
        Xcdr2Primitive::I16.decode_signed(view.member(1).ok_or("missing torque member")?)?,
        i64::from(torque_nm)
    );
    assert_eq!(
        Xcdr2Primitive::U64.decode_unsigned(view.member(2).ok_or("missing timestamp member")?)?,
        timestamp_ms
    );
    let wheel_raw = view.member(3).ok_or("missing wheel_rpm member")?;
    assert_eq!(wheel_raw.len(), 8);
    for (idx, expected) in wheels.iter().enumerate() {
        let slice = wheel_raw
            .get(idx * 2..idx * 2 + 2)
            .ok_or("wheel slice bounds")?;
        assert_eq!(
            Xcdr2Primitive::U16.decode_unsigned(slice)?,
            u64::from(*expected)
        );
    }
    assert_eq!(
        Xcdr2Primitive::I32.decode_signed(view.member(4).ok_or("missing steering member")?)?,
        i64::from(steering_mdeg)
    );
    assert_eq!(view.member(5), None);
    Ok(())
}

fn copy_owned_message<const T: usize, const R: usize, const P: usize>(
    src: &OwnedMessage<T, R, P>,
) -> Result<OwnedMessage<T, R, P>, UStatusCode> {
    let mut dst = OwnedMessage::<T, R, P>::EMPTY;
    dst.copy_from_umessage(&src.as_umessage())?;
    Ok(dst)
}

fn make_all_four_umessages() -> Result<
    (
        OwnedMessage<64, 64, 64>,
        OwnedMessage<64, 64, 64>,
        OwnedMessage<64, 64, 64>,
        OwnedMessage<64, 64, 64>,
    ),
    Box<dyn core::error::Error>,
> {
    let pub_id = v7(0x0190_e4c3_1a2b, 1);
    let notif_id = v7(0x0190_e4c3_1a2b, 2);
    let req_id = v7(0x0190_e4c3_1a2b, 3);
    let resp_id = v7(0x0190_e4c3_1a2c, 4);

    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let reply = make_uri("vcu-2", 0x20CD, 3, 0x0000)?;
    let method = make_uri("vcu-3", 0x30EF, 2, 0x0007)?;
    let pub_sink = UUri::new(
        AuthorityName::from_utf8_bytes(b"remote-ecu").map_err(|_| UStatusCode::INVALID_ARGUMENT)?,
        EntityId::from_parts(0xFFFF, 0xFFFF),
        0xFF,
        0xFFFF,
    )?;
    let trace = b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";
    let token = b"bearer.jwt.token.interop";

    let pub_attr = UAttributesRef::publish(pub_id, TopicAddress::new(&topic)?)?
        .with_sink(&pub_sink)
        .with_priority(UPriority::CS2)
        .with_ttl(5_000)
        .with_traceparent(trace)
        .with_encoding(EncodingId(2));
    assert_eq!(pub_attr.validate(true), Ok(()));
    let mut pub_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    pub_msg.copy_from_umessage(&UMessage::new(pub_attr, Some(b"temp=21.5C")))?;

    let notif_attr = UAttributesRef::notification(
        notif_id,
        TopicAddress::new(&topic)?,
        ReplyAddress::new(&reply)?,
    )?
    .with_priority(UPriority::CS3)
    .with_ttl(1_500)
    .with_traceparent(trace);
    assert_eq!(notif_attr.validate(false), Ok(()));
    let mut notif_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    notif_msg.copy_from_umessage(&UMessage::new(notif_attr, None))?;

    let req_attr = UAttributesRef::request_typed(
        req_id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(10_000).ok_or("positive ttl")?,
    )?
    .with_priority(UPriority::CS5)
    .with_permission_level(7)
    .with_token(token)
    .with_traceparent(trace)
    .with_encoding(EncodingId(2));
    assert_eq!(req_attr.validate(true), Ok(()));
    let mut req_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    req_msg.copy_from_umessage(&UMessage::new(req_attr.clone(), Some(b"cmd=engage")))?;

    let resp_attr = UAttributesRef::response(resp_id, &req_attr)?
        .with_commstatus(UStatusCode::from_code(UCode::DeadlineExceeded))
        .with_encoding(EncodingId(2));
    assert_eq!(resp_attr.validate(true), Ok(()));
    let mut resp_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    resp_msg.copy_from_umessage(&UMessage::new(resp_attr, Some(b"ack=timeout")))?;

    Ok((pub_msg, notif_msg, req_msg, resp_msg))
}

// ============================================================================
// 1. XCDR2 + E2E Profile 1 (`encode_framed` / `decode_framed` + `ReplayWindow`)
// ============================================================================

#[test]
fn xcdrv2_e2e_roundtrip_exhaustive_tamper_and_rpc_framing() -> TestResult {
    let wire = Xcdr2Wire::new(TELEMETRY_BOUNDS, &TELEMETRY_FIELDS)?;
    let codec = Xcdr2Codec::<32>::new(wire, INTEROP_XCDR2_FORMAT)?;
    assert_eq!(codec.wire_format(), INTEROP_XCDR2_FORMAT);

    let source = CanonicalEndpoint {
        authority: b"veh.example",
        type_id: 0x10AB,
        instance_id: 1,
        major_version: 1,
        resource_id: 0x8001,
    };
    let topic_id = DataId::derive_publish(source, 0x8001)?;
    let other_id = DataId::new(0x0BAD_F00D);
    let declared = [topic_id, other_id];
    let epoch = Incarnation::from_start(StartMillis::new(4_000)?, 0x1357_2468);
    let stamp = SequenceStamp::new(SequenceCounter::new(77)?, epoch);

    let payload = pack_telemetry(
        &codec,
        true,
        -315,
        1_700_000_123_456,
        [100, 102, 104, 106],
        -4200,
    )?;
    let sentinel = pack_telemetry(&codec, false, 999, 99, [9, 8, 7, 6], 1234)?;

    // Topic framing: 32 B E2E header + 32 B XCDR2 frame = 64 B total.
    let topic_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &declared, stamp);
    let mut buf = [0xAAu8; 96];
    let written = encode_framed(&codec, &topic_env, &payload, &mut buf)?;
    assert_eq!(
        written,
        FrameKind::Topic.header_size() + TELEMETRY_FRAME_LEN
    );
    // Unused tail of `buf` is zeroed by `encode_framed`.
    assert!(
        buf.get(written..)
            .is_some_and(|t| t.iter().all(|b| *b == 0))
    );

    // Verify inner payload bytes match direct XCDR2 encoding bit-for-bit.
    let mut direct = [0u8; 64];
    let direct_len = codec.encode(&payload, &mut direct)?;
    assert_eq!(direct_len, TELEMETRY_FRAME_LEN);
    let frame = buf.get(..written).ok_or("frame slice")?;
    let verified = verified_payload(&topic_env, frame)?;
    assert_eq!(verified, direct.get(..direct_len).ok_or("direct slice")?);

    // Round-trip decode via `decode_framed`.
    let mut decoded = sentinel.clone();
    verify_and_decode(&codec, &topic_env, frame, &mut decoded)?;
    assert_eq!(decoded, payload);
    assert_telemetry_values(
        &codec,
        &decoded,
        true,
        -315,
        1_700_000_123_456,
        [100, 102, 104, 106],
        -4200,
    )?;

    // Exhaustive single-bit tamper check across EVERY header byte (0..32) AND
    // EVERY XCDR2 payload byte (32..64).
    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: topic_id,
        declared: &declared,
    };
    let mut window = ReplayWindow::start(SequenceCounter::new(76)?);
    for byte_idx in 0..written {
        for bit_mask in [0x01u8, 0x80u8] {
            let mut tampered = [0u8; 96];
            if let Some(dst) = tampered.get_mut(..written) {
                dst.copy_from_slice(frame);
            }
            if let Some(target) = tampered.get_mut(byte_idx) {
                *target ^= bit_mask;
            }
            let tampered_slice = tampered.get(..written).ok_or("tampered slice")?;

            let mut out = sentinel.clone();
            assert_eq!(
                decode_framed(&codec, &topic_env, tampered_slice, &mut out),
                Err(UStatusCode::DATA_LOSS)
            );
            assert_eq!(out, sentinel);

            assert_eq!(
                admit_and_decode(&codec, &mut window, slot, tampered_slice, &mut out),
                Err(AdmittedDecodeError::Admit(AdmitError::Frame(
                    E2eError::Corrupt
                )))
            );
            assert_eq!(out, sentinel);
            assert_eq!(window.high(), SequenceCounter::new(76)?);
        }
    }

    // Valid-CRC identity refusal: wrong expected ID vs undeclared sender.
    let mismatch_env = E2eEnvelope::origin(OriginKind::Topic, other_id, &declared, stamp);
    let mut out = sentinel.clone();
    assert_eq!(
        decode_framed(&codec, &mismatch_env, frame, &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, sentinel);

    let undeclared_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &[], stamp);
    assert_eq!(
        decode_framed(&codec, &undeclared_env, frame, &mut out),
        Err(UStatusCode::PERMISSION_DENIED)
    );
    assert_eq!(out, sentinel);

    // Valid-CRC inner XCDR2 structural fault (invalid Boolean byte `2` inside sealed E2E payload):
    // E2E verification succeeds, XCDR2 decoder rejects fail-closed with zero mutation.
    let mut bad_xcdr_payload = [0u8; TELEMETRY_FRAME_LEN];
    bad_xcdr_payload.copy_from_slice(direct.get(..TELEMETRY_FRAME_LEN).ok_or("direct")?);
    if let Some(bool_byte) = bad_xcdr_payload.get_mut(8) {
        *bool_byte = 2;
    }
    let bad_hdr =
        E2eProfile1::protect_origin(OriginKind::Topic, topic_id, stamp, &bad_xcdr_payload)?;
    let mut bad_e2e = [0u8; 64];
    if let Some(h) = bad_e2e.get_mut(..32) {
        h.copy_from_slice(bad_hdr.as_bytes());
    }
    if let Some(p) = bad_e2e.get_mut(32..64) {
        p.copy_from_slice(&bad_xcdr_payload);
    }
    assert_eq!(
        decode_framed(&codec, &topic_env, &bad_e2e, &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, sentinel);

    // RPC Request (48 B header) and RPC Reply (48 B header + echo check) wrapping XCDR2 payloads.
    let client_id = DataId::new(0xAAAA_BBBB);
    let server_id = DataId::new(0xCCCC_DDDD);
    let rpc_declared = [client_id, server_id];
    let req_env = E2eEnvelope::origin(OriginKind::Request, client_id, &rpc_declared, stamp);
    let mut req_buf = [0xFFu8; 96];
    let req_len = seal_message(&codec, &req_env, &payload, &mut req_buf)?;
    assert_eq!(
        req_len,
        FrameKind::Request.header_size() + TELEMETRY_FRAME_LEN
    );
    let req_frame = req_buf.get(..req_len).ok_or("req frame")?;
    let mut req_dec = sentinel.clone();
    verify_and_decode(&codec, &req_env, req_frame, &mut req_dec)?;
    assert_eq!(req_dec, payload);

    // Flip every byte of the 48-byte RPC Request header and verify rejection.
    for hdr_idx in 0..FrameKind::Request.header_size() {
        let mut tampered = [0u8; 96];
        if let Some(dst) = tampered.get_mut(..req_len) {
            dst.copy_from_slice(req_frame);
        }
        if let Some(b) = tampered.get_mut(hdr_idx) {
            *b ^= 0x04;
        }
        let mut keep = sentinel.clone();
        assert_eq!(
            decode_framed(
                &codec,
                &req_env,
                tampered.get(..req_len).ok_or("req tampered")?,
                &mut keep
            ),
            Err(UStatusCode::DATA_LOSS)
        );
        assert_eq!(keep, sentinel);
    }

    let reply_desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: stamp,
        outcome: ReplyOutcome::Value,
    };
    let reply_env = E2eEnvelope::reply(reply_desc, &rpc_declared);
    let mut reply_buf = [0xFFu8; 96];
    let reply_len = seal_message(&codec, &reply_env, &sentinel, &mut reply_buf)?;
    assert_eq!(
        reply_len,
        FrameKind::Response.header_size() + TELEMETRY_FRAME_LEN
    );
    let reply_frame = reply_buf.get(..reply_len).ok_or("reply frame")?;
    let mut reply_dec = payload.clone();
    verify_and_decode(&codec, &reply_env, reply_frame, &mut reply_dec)?;
    assert_eq!(reply_dec, sentinel);
    let verified_reply =
        E2eProfile1::verify_serialized(FrameKind::Response, server_id, &rpc_declared, reply_frame)?;
    assert_eq!(
        verified_reply.check_echo(&ReplyExpectation {
            client_id,
            sent_stamp: stamp,
            outer_commstatus: UStatusCode::OK,
        }),
        Ok(())
    );
    assert_eq!(verified_reply.reply_outcome(), Some(ReplyOutcome::Value));
    Ok(())
}

#[test]
fn xcdrv2_e2e_replay_duplicate_stale_and_undersized_buffers() -> TestResult {
    let wire = Xcdr2Wire::new(TELEMETRY_BOUNDS, &TELEMETRY_FIELDS)?;
    let codec = Xcdr2Codec::<32>::new(wire, INTEROP_XCDR2_FORMAT)?;

    let sender_id = DataId::new(0x0102_0304);
    let declared = [sender_id];
    let epoch = Incarnation::from_start(StartMillis::new(9_000)?, 0xCAFE);
    let wrong_epoch = Incarnation::from_start(StartMillis::new(9_001)?, 0xCAFE);

    let msg_a = pack_telemetry(&codec, true, 120, 1001, [1, 2, 3, 4], 50)?;
    let msg_b = pack_telemetry(&codec, false, -120, 1002, [5, 6, 7, 8], -50)?;
    let sentinel = pack_telemetry(&codec, true, 777, 9999, [9, 9, 9, 9], 777)?;

    let make_topic_frame = |ctr: u64,
                            inc: Incarnation,
                            body: &Xcdr2BodyBuf<32>|
     -> Result<([u8; 64], usize), Box<dyn core::error::Error>> {
        let env = E2eEnvelope::origin(
            OriginKind::Topic,
            sender_id,
            &declared,
            SequenceStamp::new(SequenceCounter::new(ctr)?, inc),
        );
        let mut buf = [0u8; 64];
        let len = encode_framed(&codec, &env, body, &mut buf)?;
        assert_eq!(len, FrameKind::Topic.header_size() + TELEMETRY_FRAME_LEN);
        Ok((buf, len))
    };

    let slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: sender_id,
        declared: &declared,
    };
    let mut window = ReplayWindow::start(SequenceCounter::new(100)?);

    // 1. Fresh counter 101 delivers cleanly.
    let (f101, n101) = make_topic_frame(101, epoch, &msg_a)?;
    let mut out = sentinel.clone();
    let d101 = admit_and_decode(
        &codec,
        &mut window,
        slot,
        f101.get(..n101).ok_or("f101")?,
        &mut out,
    )
    .map_err(|e| format!("unexpected error: {e:?}"))?;
    assert_eq!((d101.lost, d101.gap), (0, false));
    assert_eq!(out, msg_a);

    // 2. Duplicate counter 101 rejected without mutating `out` or `window`.
    let mut keep = sentinel.clone();
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f101.get(..n101).ok_or("f101")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::Duplicate
        )))
    );
    assert_eq!(keep, sentinel);
    assert_eq!(window.high(), SequenceCounter::new(101)?);

    // 3. Stale counter 99 (strictly below join floor 100) rejected with BelowFloor.
    let (f99, n99) = make_topic_frame(99, epoch, &msg_b)?;
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f99.get(..n99).ok_or("f99")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::BelowFloor
        )))
    );
    assert_eq!(keep, sentinel);

    // 4. Jump to counter 105 (gap: 102, 103, 104 unseen).
    let (f105, n105) = make_topic_frame(105, epoch, &msg_b)?;
    let d105 = admit_and_decode(
        &codec,
        &mut window,
        slot,
        f105.get(..n105).ok_or("f105")?,
        &mut out,
    )
    .map_err(|e| format!("unexpected error: {e:?}"))?;
    assert_eq!((d105.lost, d105.gap), (0, true));
    assert_eq!(out, msg_b);

    // 5. Late unseen in-window topic counter 103 -> LateTopic (marks seen, no delivery),
    //    then re-submitting 103 -> Duplicate.
    let (f103, n103) = make_topic_frame(103, epoch, &msg_a)?;
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f103.get(..n103).ok_or("f103")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::LateTopic
        )))
    );
    assert_eq!(keep, sentinel);
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f103.get(..n103).ok_or("f103")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::Duplicate
        )))
    );
    assert_eq!(keep, sentinel);

    // 6. Jump to counter 170 (now 170 - 106 = 64 >= WINDOW_WIDTH) -> counter 106 rejected as OutOfWindow.
    let (f170, n170) = make_topic_frame(170, epoch, &msg_a)?;
    let d170 = admit_and_decode(
        &codec,
        &mut window,
        slot,
        f170.get(..n170).ok_or("f170")?,
        &mut out,
    )
    .map_err(|e| format!("unexpected error: {e:?}"))?;
    assert!(d170.gap);
    assert_eq!(out, msg_a);

    let (f106, n106) = make_topic_frame(106, epoch, &msg_b)?;
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f106.get(..n106).ok_or("f106")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::OutOfWindow
        )))
    );
    assert_eq!(keep, sentinel);

    // 7. Wrong sender incarnation rejected with OtherIncarnation before touching window.
    let (f_other_inc, n_other_inc) = make_topic_frame(171, wrong_epoch, &msg_b)?;
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut window,
            slot,
            f_other_inc.get(..n_other_inc).ok_or("f_other_inc")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::OtherIncarnation(
            wrong_epoch
        )))
    );
    assert_eq!(keep, sentinel);
    assert_eq!(window.high(), SequenceCounter::new(170)?);

    // 8. Contrast RPC Request route: unseen late in-window counter 103 IS delivered once,
    //    then its repeat is rejected as Duplicate.
    let req_slot = SlotExpectation {
        route: ReplayRoute::Request,
        incarnation: epoch,
        source_id: sender_id,
        declared: &declared,
    };
    let mut req_window = ReplayWindow::start(SequenceCounter::new(100)?);
    let make_req_frame = |ctr: u64,
                          body: &Xcdr2BodyBuf<32>|
     -> Result<([u8; 80], usize), Box<dyn core::error::Error>> {
        let env = E2eEnvelope::origin(
            OriginKind::Request,
            sender_id,
            &declared,
            SequenceStamp::new(SequenceCounter::new(ctr)?, epoch),
        );
        let mut buf = [0u8; 80];
        let len = encode_framed(&codec, &env, body, &mut buf)?;
        assert_eq!(len, FrameKind::Request.header_size() + TELEMETRY_FRAME_LEN);
        Ok((buf, len))
    };
    let (r105, nr105) = make_req_frame(105, &msg_b)?;
    let (r103, nr103) = make_req_frame(103, &msg_a)?;
    let _ = admit_and_decode(
        &codec,
        &mut req_window,
        req_slot,
        r105.get(..nr105).ok_or("r105")?,
        &mut out,
    )
    .map_err(|e| format!("unexpected error: {e:?}"))?;
    let late_ok = admit_and_decode(
        &codec,
        &mut req_window,
        req_slot,
        r103.get(..nr103).ok_or("r103")?,
        &mut out,
    )
    .map_err(|e| format!("unexpected error: {e:?}"))?;
    assert_eq!((late_ok.lost, late_ok.gap), (0, false));
    assert_eq!(out, msg_a);
    assert_eq!(
        admit_and_decode(
            &codec,
            &mut req_window,
            req_slot,
            r103.get(..nr103).ok_or("r103")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::Duplicate
        )))
    );
    assert_eq!(keep, sentinel);

    // 9. Undersized buffer fail-closed and zero-mutation checks.
    let env = E2eEnvelope::origin(
        OriginKind::Topic,
        sender_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(1)?, epoch),
    );
    // Shorter than 32-byte E2E header: returns RESOURCE_EXHAUSTED and leaves buffer untouched.
    for short_len in [0usize, 1, 16, 31] {
        let mut short_buf = [0xA5u8; 31];
        let sub = short_buf.get_mut(..short_len).ok_or("short sub")?;
        assert_eq!(
            encode_framed(&codec, &env, &msg_a, sub),
            Err(UStatusCode::RESOURCE_EXHAUSTED)
        );
        assert!(sub.iter().all(|&b| b == 0xA5));
    }
    // Fits header (>= 32) but too small for header + 32-byte XCDR2 frame (32..=63):
    // returns OUT_OF_RANGE from Xcdr2Codec and wipes the output buffer to all zeros.
    for mid_len in [32usize, 40, 63] {
        let mut mid_buf = [0x5Au8; 63];
        let sub = mid_buf.get_mut(..mid_len).ok_or("mid sub")?;
        assert_eq!(
            encode_framed(&codec, &env, &msg_a, sub),
            Err(UStatusCode::OUT_OF_RANGE)
        );
        assert!(sub.iter().all(|&b| b == 0));
    }
    // Short / truncated decode inputs leave destination untouched.
    for trunc_len in [0usize, 15, 31] {
        let mut keep_dec = sentinel.clone();
        assert_eq!(
            decode_framed(
                &codec,
                &env,
                f101.get(..trunc_len).ok_or("trunc")?,
                &mut keep_dec
            ),
            Err(UStatusCode::INVALID_ARGUMENT)
        );
        assert_eq!(keep_dec, sentinel);
    }
    for trunc_len in [32usize, 48, 63] {
        let mut keep_dec = sentinel.clone();
        assert_eq!(
            decode_framed(
                &codec,
                &env,
                f101.get(..trunc_len).ok_or("trunc")?,
                &mut keep_dec
            ),
            Err(UStatusCode::DATA_LOSS)
        );
        assert_eq!(keep_dec, sentinel);
    }
    Ok(())
}

// ============================================================================
// 2. Protobuf (`UUID`, `UStatus`, `UUri`, `UAttributes`, `UMessage`) + E2E
// ============================================================================

#[test]
fn protobuf_primitives_uuid_status_uuri_with_e2e_envelope() -> TestResult {
    let sender_id = DataId::new(0x5566_7788);
    let declared = [sender_id];
    let epoch = Incarnation::from_start(StartMillis::new(2_500)?, 0x0102_0304);
    let stamp = SequenceStamp::new(SequenceCounter::new(1)?, epoch);
    let env = E2eEnvelope::origin(OriginKind::Topic, sender_id, &declared, stamp);

    // --- 2a. UUID + E2E ---
    assert_eq!(ProtobufUuidCodec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    let uuid = v7(
        0x0190_e4c3_1a2b,
        0x0e4f_5a6b_7c8d_9e0f & 0x3FFF_FFFF_FFFF_FFFF,
    );
    let mut wire = [0xAAu8; 64];
    let len = encode_framed(&ProtobufUuidCodec, &env, &uuid, &mut wire)?;
    assert_eq!(len, FrameKind::Topic.header_size() + MAX_UUID_LEN);
    assert!(wire.get(len..).is_some_and(|t| t.iter().all(|b| *b == 0)));
    let mut dec_uuid = UUID::NIL;
    decode_framed(
        &ProtobufUuidCodec,
        &env,
        wire.get(..len).ok_or("uuid wire")?,
        &mut dec_uuid,
    )?;
    assert_eq!(dec_uuid, uuid);

    // Tamper UUID payload byte -> DATA_LOSS, destination untouched.
    let mut bad_uuid_wire = wire;
    if let Some(b) = bad_uuid_wire.get_mut(len - 1) {
        *b ^= 0x01;
    }
    let sentinel_uuid = v7(0x0190_0000_0001, 42);
    let mut kept_uuid = sentinel_uuid;
    assert_eq!(
        decode_framed(
            &ProtobufUuidCodec,
            &env,
            bad_uuid_wire.get(..len).ok_or("bad uuid")?,
            &mut kept_uuid
        ),
        Err(UStatusCode::DATA_LOSS)
    );
    assert_eq!(kept_uuid, sentinel_uuid);

    // Nil UUID encode fails closed and wipes buffer.
    let mut nil_buf = [0x5Au8; 64];
    assert_eq!(
        encode_framed(&ProtobufUuidCodec, &env, &UUID::NIL, &mut nil_buf),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert!(nil_buf.iter().all(|&b| b == 0));

    // --- 2b. UStatus + E2E ---
    let status_codec = ProtobufStatusCodec::<64>;
    assert_eq!(status_codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    let status_cases = [
        OwnedStatus::<64>::EMPTY,
        OwnedStatus::<64>::from_code(UStatusCode::from_raw(-1)),
        OwnedStatus::<64>::with_message(UStatusCode::OK, Some(""))?,
        OwnedStatus::<64>::with_message(UStatusCode::NOT_FOUND, Some("route missing"))?,
        OwnedStatus::<64>::with_message(UStatusCode::from_raw(42), Some("café-e2e"))?,
    ];
    for expected in status_cases {
        let mut sbuf = [0xCCu8; 128];
        let slen = encode_framed(&status_codec, &env, &expected, &mut sbuf)?;
        assert!(sbuf.get(slen..).is_some_and(|t| t.iter().all(|b| *b == 0)));
        let mut dec_status = OwnedStatus::<64>::with_message(UStatusCode::INTERNAL, Some("stale"))?;
        decode_framed(
            &status_codec,
            &env,
            sbuf.get(..slen).ok_or("status wire")?,
            &mut dec_status,
        )?;
        assert_eq!(dec_status, expected);
        assert_eq!(dec_status.as_status(), expected.as_status());
    }
    // Capacity overflow inside valid E2E frame leaves smaller OwnedStatus untouched.
    let long_status = OwnedStatus::<64>::with_message(UStatusCode::ABORTED, Some("longer-than-4"))?;
    let mut long_buf = [0u8; 128];
    let long_len = encode_framed(&status_codec, &env, &long_status, &mut long_buf)?;
    let small_status_codec = ProtobufStatusCodec::<4>;
    let kept_init = OwnedStatus::<4>::with_message(UStatusCode::NOT_FOUND, Some("keep"))?;
    let mut small_out = kept_init;
    assert_eq!(
        decode_framed(
            &small_status_codec,
            &env,
            long_buf.get(..long_len).ok_or("long status")?,
            &mut small_out
        ),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert_eq!(small_out, kept_init);

    // --- 2c. UUri + E2E (Current AND Stage-5 PackedAdapter) ---
    let uuri_codec = ProtobufUUriCodec::CURRENT;
    assert_eq!(uuri_codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    assert_eq!(uuri_codec.descriptor(), UriDescriptor::Current);
    let uri_cases = [
        make_uri("vehicle-1", 0x10AB, 2, 0x8001)?,
        UUri::local(0x0001, 1, 1, 0)?,
        UUri::any(),
    ];
    for expected in &uri_cases {
        let mut ubuf = [0xDDu8; 256];
        let ulen = encode_framed(&uuri_codec, &env, expected, &mut ubuf)?;
        assert!(ubuf.get(ulen..).is_some_and(|t| t.iter().all(|b| *b == 0)));
        let mut dec_uri = UUri::local(9, 9, 9, 9)?;
        decode_framed(
            &uuri_codec,
            &env,
            ubuf.get(..ulen).ok_or("uuri wire")?,
            &mut dec_uri,
        )?;
        assert_eq!(&dec_uri, expected);

        // Tamper header byte 0 -> DATA_LOSS, destination untouched.
        let mut bad_ubuf = ubuf;
        if let Some(b) = bad_ubuf.get_mut(0) {
            *b ^= 0x80;
        }
        let sentinel_uri = UUri::local(7, 7, 7, 7)?;
        let mut kept_uri = sentinel_uri.clone();
        assert_eq!(
            decode_framed(
                &uuri_codec,
                &env,
                bad_ubuf.get(..ulen).ok_or("bad uuri")?,
                &mut kept_uri
            ),
            Err(UStatusCode::DATA_LOSS)
        );
        assert_eq!(kept_uri, sentinel_uri);
    }

    // Stage-5 PackedAdapter UUri decode after E2E verification:
    // authority="" (0A 00), packed ue_id = (1 << 16) | 1 = 65537 (10 81 80 04),
    // ue_version_major = 1 (18 01), resource_id = 0 (20 00).
    let stage5_uuri_payload = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
    let stage5_hdr =
        E2eProfile1::protect_origin(OriginKind::Topic, sender_id, stamp, &stage5_uuri_payload)?;
    let mut stage5_wire = [0u8; 42];
    if let Some(h) = stage5_wire.get_mut(..32) {
        h.copy_from_slice(stage5_hdr.as_bytes());
    }
    if let Some(p) = stage5_wire.get_mut(32..42) {
        p.copy_from_slice(&stage5_uuri_payload);
    }
    let packed_uuri = ProtobufUUriCodec::PACKED_ADAPTER;
    let mut decoded_packed_uri = UUri::local(9, 9, 9, 9)?;
    decode_framed(&packed_uuri, &env, &stage5_wire, &mut decoded_packed_uri)?;
    assert_eq!(decoded_packed_uri, UUri::local(1, 1, 1, 0)?);

    // PackedAdapter encode fails closed with UNIMPLEMENTED and wipes buffer.
    let mut unimpl_buf = [0x77u8; 64];
    assert_eq!(
        encode_framed(&packed_uuri, &env, &decoded_packed_uri, &mut unimpl_buf),
        Err(UStatusCode::UNIMPLEMENTED)
    );
    assert!(unimpl_buf.iter().all(|&b| b == 0));
    Ok(())
}

#[test]
fn protobuf_uattributes_and_umessage_all_four_types_with_e2e_replay_and_packed_adapter()
-> TestResult {
    let (pub_msg, notif_msg, req_msg, resp_msg) = make_all_four_umessages()?;

    let topic_id = DataId::new(0x1001_0001);
    let client_id = DataId::new(0x1001_0002);
    let server_id = DataId::new(0x1001_0003);
    let declared = [topic_id, client_id, server_id];
    let epoch = Incarnation::from_start(StartMillis::new(12_345)?, 0xABCD_EF01);

    let attr_codec = ProtobufAttributesCodec::<64, 64>::CURRENT;
    let msg_codec = ProtobufMessageCodec::<64, 64, 64>::CURRENT;
    assert_eq!(attr_codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    assert_eq!(msg_codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);

    // 1. Round-trip UAttributes AND UMessage for all four uProtocol message types
    //    using matching E2E Profile 1 frame layouts (Topic, Topic, Request, Reply).
    let req_stamp = SequenceStamp::new(SequenceCounter::new(503)?, epoch);
    let envs = [
        (
            "Publish",
            &pub_msg,
            E2eEnvelope::origin(
                OriginKind::Topic,
                topic_id,
                &declared,
                SequenceStamp::new(SequenceCounter::new(501)?, epoch),
            ),
            FrameKind::Topic,
        ),
        (
            "Notification",
            &notif_msg,
            E2eEnvelope::origin(
                OriginKind::Topic,
                topic_id,
                &declared,
                SequenceStamp::new(SequenceCounter::new(502)?, epoch),
            ),
            FrameKind::Topic,
        ),
        (
            "Request",
            &req_msg,
            E2eEnvelope::origin(OriginKind::Request, client_id, &declared, req_stamp),
            FrameKind::Request,
        ),
        (
            "Response",
            &resp_msg,
            E2eEnvelope::reply(
                ReplyDescriptor {
                    server_id,
                    client_id,
                    sent_stamp: req_stamp,
                    outcome: ReplyOutcome::Failed(
                        RefusalCode::from_code(UCode::DeadlineExceeded).ok_or("refusal code")?,
                    ),
                },
                &declared,
            ),
            FrameKind::Response,
        ),
    ];

    let mut sentinel_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    sentinel_msg.copy_from_umessage(&UMessage::new(
        UAttributesRef::empty().with_ttl(88_888),
        Some(b"sentinel"),
    ))?;

    for (label, owned_msg, env, expected_kind) in &envs {
        assert_eq!(env.frame_kind(), *expected_kind, "{label} frame kind");

        // 1a. UAttributes + E2E round-trip.
        let mut abuf = [0xEEu8; 512];
        let alen = encode_framed(&attr_codec, env, owned_msg.attributes(), &mut abuf)?;
        assert!(abuf.get(alen..).is_some_and(|t| t.iter().all(|b| *b == 0)));
        let mut dec_attr = UAttributes::<64, 64>::EMPTY;
        decode_framed(
            &attr_codec,
            env,
            abuf.get(..alen).ok_or("attr wire")?,
            &mut dec_attr,
        )?;
        assert_eq!(&dec_attr, owned_msg.attributes(), "{label} attributes eq");

        // 1b. Full UMessage + E2E round-trip.
        let mut mbuf = [0xEEu8; 512];
        let mlen = encode_framed(&msg_codec, env, owned_msg, &mut mbuf)?;
        assert!(mbuf.get(mlen..).is_some_and(|t| t.iter().all(|b| *b == 0)));
        let mwire = mbuf.get(..mlen).ok_or("msg wire")?;
        let mut dec_msg = OwnedMessage::<64, 64, 64>::EMPTY;
        decode_framed(&msg_codec, env, mwire, &mut dec_msg)?;
        assert_eq!(&dec_msg, *owned_msg, "{label} OwnedMessage eq");
        assert_eq!(
            dec_msg.as_umessage(),
            owned_msg.as_umessage(),
            "{label} borrowed UMessage eq"
        );
        assert_eq!(dec_msg.payload(), owned_msg.payload(), "{label} payload eq");
        assert_eq!(
            dec_msg.attributes().kind(),
            owned_msg.attributes().kind(),
            "{label} kind eq"
        );
        assert_eq!(
            dec_msg.attributes().source(),
            owned_msg.attributes().source(),
            "{label} source eq"
        );
        assert_eq!(
            dec_msg.attributes().sink(),
            owned_msg.attributes().sink(),
            "{label} sink eq"
        );
        assert_eq!(
            dec_msg.attributes().token(),
            owned_msg.attributes().token(),
            "{label} token eq"
        );
        assert_eq!(
            dec_msg.attributes().traceparent(),
            owned_msg.attributes().traceparent(),
            "{label} traceparent eq"
        );

        // Response echo check against outer commstatus.
        if *expected_kind == FrameKind::Response {
            let verified =
                E2eProfile1::verify_serialized(FrameKind::Response, server_id, &declared, mwire)?;
            let outer_comm = dec_msg
                .attributes()
                .commstatus()
                .ok_or("response commstatus")?;
            assert_eq!(
                verified.check_echo(&ReplyExpectation {
                    client_id,
                    sent_stamp: req_stamp,
                    outer_commstatus: outer_comm,
                }),
                Ok(())
            );
        }

        // Single-bit header tamper and payload tamper leave destination untouched.
        for tamper_pos in [0usize, expected_kind.crc_offset(), mlen - 1] {
            let mut tampered = mbuf;
            if let Some(b) = tampered.get_mut(tamper_pos) {
                *b ^= 0x01;
            }
            let mut keep = copy_owned_message(&sentinel_msg)?;
            assert_eq!(
                decode_framed(
                    &msg_codec,
                    env,
                    tampered.get(..mlen).ok_or("tampered msg")?,
                    &mut keep
                ),
                Err(UStatusCode::DATA_LOSS)
            );
            assert_eq!(keep, sentinel_msg);
        }
    }

    // 2. Replay window enforcement on Protobuf UMessage Topic & RPC Request streams.
    let mut topic_window = ReplayWindow::start(SequenceCounter::new(500)?);
    let topic_slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: topic_id,
        declared: &declared,
    };
    let pub_env = E2eEnvelope::origin(
        OriginKind::Topic,
        topic_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(501)?, epoch),
    );
    let mut pub_wire = [0u8; 512];
    let pub_len = encode_framed(&msg_codec, &pub_env, &pub_msg, &mut pub_wire)?;
    let pub_slice = pub_wire.get(..pub_len).ok_or("pub slice")?;

    let mut out_msg = OwnedMessage::<64, 64, 64>::EMPTY;
    let d1 = admit_and_decode(
        &msg_codec,
        &mut topic_window,
        topic_slot,
        pub_slice,
        &mut out_msg,
    )
    .map_err(|e| format!("unexpected admit err: {e:?}"))?;
    assert_eq!((d1.lost, d1.gap), (0, false));
    assert_eq!(out_msg, pub_msg);

    // Duplicate replay rejected without mutating `keep`.
    let mut keep = copy_owned_message(&sentinel_msg)?;
    assert_eq!(
        admit_and_decode(
            &msg_codec,
            &mut topic_window,
            topic_slot,
            pub_slice,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::Duplicate
        )))
    );
    assert_eq!(keep, sentinel_msg);

    // Stale below-floor Protobuf frame rejected.
    let stale_env = E2eEnvelope::origin(
        OriginKind::Topic,
        topic_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(499)?, epoch),
    );
    let mut stale_wire = [0u8; 512];
    let stale_len = encode_framed(&msg_codec, &stale_env, &notif_msg, &mut stale_wire)?;
    assert_eq!(
        admit_and_decode(
            &msg_codec,
            &mut topic_window,
            topic_slot,
            stale_wire.get(..stale_len).ok_or("stale")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::BelowFloor
        )))
    );
    assert_eq!(keep, sentinel_msg);

    // Advance topic window to 570, then confirm counter 506 (64 behind) fails OutOfWindow.
    let adv_env = E2eEnvelope::origin(
        OriginKind::Topic,
        topic_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(570)?, epoch),
    );
    let mut adv_wire = [0u8; 512];
    let adv_len = encode_framed(&msg_codec, &adv_env, &notif_msg, &mut adv_wire)?;
    let d_adv = admit_and_decode(
        &msg_codec,
        &mut topic_window,
        topic_slot,
        adv_wire.get(..adv_len).ok_or("adv")?,
        &mut out_msg,
    )
    .map_err(|e| format!("unexpected adv err: {e:?}"))?;
    assert!(d_adv.gap);
    assert_eq!(out_msg, notif_msg);

    let oow_env = E2eEnvelope::origin(
        OriginKind::Topic,
        topic_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(506)?, epoch),
    );
    let mut oow_wire = [0u8; 512];
    let oow_len = encode_framed(&msg_codec, &oow_env, &pub_msg, &mut oow_wire)?;
    assert_eq!(
        admit_and_decode(
            &msg_codec,
            &mut topic_window,
            topic_slot,
            oow_wire.get(..oow_len).ok_or("oow")?,
            &mut keep
        ),
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(
            ReplayRefusal::OutOfWindow
        )))
    );
    assert_eq!(keep, sentinel_msg);

    // RPC Request replay triggers advisory refusal reply wrapped via E2eEnvelope::reply
    // carrying a Protobuf UStatus payload, verified with `check_echo`.
    let mut req_window = ReplayWindow::start(SequenceCounter::new(502)?);
    let req_slot = SlotExpectation {
        route: ReplayRoute::Request,
        incarnation: epoch,
        source_id: client_id,
        declared: &declared,
    };
    let req_env = E2eEnvelope::origin(OriginKind::Request, client_id, &declared, req_stamp);
    let mut req_wire = [0u8; 512];
    let req_len = encode_framed(&msg_codec, &req_env, &req_msg, &mut req_wire)?;
    let req_slice = req_wire.get(..req_len).ok_or("req slice")?;
    let _ = admit_and_decode(
        &msg_codec,
        &mut req_window,
        req_slot,
        req_slice,
        &mut out_msg,
    )
    .map_err(|e| format!("unexpected req admit: {e:?}"))?;
    assert_eq!(out_msg, req_msg);
    let dup_err = admit_and_decode(&msg_codec, &mut req_window, req_slot, req_slice, &mut keep);
    let refusal_kind = match dup_err {
        Err(AdmittedDecodeError::Admit(AdmitError::Replay(refusal))) => {
            refusal.refusal_kind().ok_or("refusal kind")?
        }
        other => return Err(format!("expected Duplicate replay refusal, got {other:?}").into()),
    };
    assert_eq!(refusal_kind, RefusalKind::Duplicate);
    assert_eq!(keep, sentinel_msg);

    let refusal_reply_env = E2eEnvelope::reply(
        ReplyDescriptor {
            server_id,
            client_id,
            sent_stamp: req_stamp,
            outcome: ReplyOutcome::AdvisoryRefusal(refusal_kind),
        },
        &declared,
    );
    let refusal_status =
        OwnedStatus::<64>::with_message(UStatusCode::ABORTED, Some("duplicate rpc"))?;
    let mut refusal_buf = [0u8; 128];
    let refusal_len = encode_framed(
        &ProtobufStatusCodec::<64>,
        &refusal_reply_env,
        &refusal_status,
        &mut refusal_buf,
    )?;
    let refusal_slice = refusal_buf.get(..refusal_len).ok_or("refusal slice")?;
    let verified_refusal =
        E2eProfile1::verify_serialized(FrameKind::Response, server_id, &declared, refusal_slice)?;
    assert_eq!(
        verified_refusal.check_echo(&ReplyExpectation {
            client_id,
            sent_stamp: req_stamp,
            outer_commstatus: UStatusCode::ABORTED,
        }),
        Ok(())
    );
    assert_eq!(
        verified_refusal.reply_outcome(),
        Some(ReplyOutcome::AdvisoryRefusal(RefusalKind::Duplicate))
    );
    let mut dec_refusal_status = OwnedStatus::<64>::EMPTY;
    decode_framed(
        &ProtobufStatusCodec::<64>,
        &refusal_reply_env,
        refusal_slice,
        &mut dec_refusal_status,
    )?;
    assert_eq!(dec_refusal_status, refusal_status);

    // 3. Stage-5 PackedAdapter UAttributes AND UMessage decode AFTER E2E verification.
    let stage5_attr = [
        0x10, 0x01, // Publish
        0x1A, 0x0A, 0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00,
    ];
    let stage5_msg = [
        0x0A, 0x0E, 0x10, 0x01, 0x1A, 0x0A, 0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20,
        0x00, 0x12, 0x02, 0xCA, 0xFE,
    ];

    let s5_attr_stamp = SequenceStamp::new(SequenceCounter::new(600)?, epoch);
    let s5_attr_hdr =
        E2eProfile1::protect_origin(OriginKind::Topic, topic_id, s5_attr_stamp, &stage5_attr)?;
    let mut s5_attr_wire = [0u8; 46];
    if let Some(h) = s5_attr_wire.get_mut(..32) {
        h.copy_from_slice(s5_attr_hdr.as_bytes());
    }
    if let Some(p) = s5_attr_wire.get_mut(32..46) {
        p.copy_from_slice(&stage5_attr);
    }
    let s5_attr_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &declared, s5_attr_stamp);
    let mut packed_attr_out = UAttributes::<64, 64>::EMPTY;
    decode_framed(
        &ProtobufAttributesCodec::<64, 64>::PACKED_ADAPTER,
        &s5_attr_env,
        &s5_attr_wire,
        &mut packed_attr_out,
    )?;
    assert_eq!(packed_attr_out.kind(), Some(UMessageType::Publish));
    assert_eq!(packed_attr_out.source(), Some(&UUri::local(1, 1, 1, 0)?));

    let s5_msg_stamp = SequenceStamp::new(SequenceCounter::new(601)?, epoch);
    let s5_msg_hdr =
        E2eProfile1::protect_origin(OriginKind::Topic, topic_id, s5_msg_stamp, &stage5_msg)?;
    let mut s5_msg_wire = [0u8; 52];
    if let Some(h) = s5_msg_wire.get_mut(..32) {
        h.copy_from_slice(s5_msg_hdr.as_bytes());
    }
    if let Some(p) = s5_msg_wire.get_mut(32..52) {
        p.copy_from_slice(&stage5_msg);
    }
    let s5_msg_env = E2eEnvelope::origin(OriginKind::Topic, topic_id, &declared, s5_msg_stamp);
    let packed_msg_codec = ProtobufMessageCodec::<64, 64, 64>::PACKED_ADAPTER;

    // Decode Stage-5 UMessage via `decode_framed` AND via `ReplayWindow::admit`.
    let mut packed_msg_out = OwnedMessage::<64, 64, 64>::EMPTY;
    decode_framed(
        &packed_msg_codec,
        &s5_msg_env,
        &s5_msg_wire,
        &mut packed_msg_out,
    )?;
    assert_eq!(packed_msg_out.payload(), Some(&[0xCA, 0xFE][..]));
    assert_eq!(
        packed_msg_out.attributes().kind(),
        Some(UMessageType::Publish)
    );
    assert_eq!(
        packed_msg_out.attributes().source(),
        Some(&UUri::local(1, 1, 1, 0)?)
    );

    let mut packed_window = ReplayWindow::start(SequenceCounter::new(600)?);
    let mut packed_admitted = OwnedMessage::<64, 64, 64>::EMPTY;
    let d_s5 = admit_and_decode(
        &packed_msg_codec,
        &mut packed_window,
        topic_slot,
        &s5_msg_wire,
        &mut packed_admitted,
    )
    .map_err(|e| format!("unexpected s5 admit: {e:?}"))?;
    assert_eq!((d_s5.lost, d_s5.gap), (0, false));
    assert_eq!(packed_admitted, packed_msg_out);

    // Tampered Stage-5 frame rejected by E2E before PackedAdapter runs.
    let mut s5_bad = s5_msg_wire;
    if let Some(b) = s5_bad.get_mut(51) {
        *b ^= 0x01;
    }
    let mut keep_s5 = copy_owned_message(&sentinel_msg)?;
    assert_eq!(
        decode_framed(&packed_msg_codec, &s5_msg_env, &s5_bad, &mut keep_s5),
        Err(UStatusCode::DATA_LOSS)
    );
    assert_eq!(keep_s5, sentinel_msg);

    // PackedAdapter encode fails closed with UNIMPLEMENTED and wipes buffer.
    let mut unimpl_buf = [0x99u8; 128];
    assert_eq!(
        encode_framed(&packed_msg_codec, &s5_msg_env, &pub_msg, &mut unimpl_buf),
        Err(UStatusCode::UNIMPLEMENTED)
    );
    assert!(unimpl_buf.iter().all(|&b| b == 0));

    // Undersized encode buffer & decode payload-capacity overflow fail closed atomically.
    let mut hdr_too_short = [0xA5u8; 31];
    assert_eq!(
        encode_framed(&msg_codec, &pub_env, &pub_msg, &mut hdr_too_short),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert!(hdr_too_short.iter().all(|&b| b == 0xA5));

    let mut body_too_short = [0xA5u8; 40];
    assert_eq!(
        encode_framed(&msg_codec, &pub_env, &pub_msg, &mut body_too_short),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert!(body_too_short.iter().all(|&b| b == 0));

    let small_msg_codec = ProtobufMessageCodec::<64, 64, 4>::CURRENT;
    let mut small_init = OwnedMessage::<64, 64, 4>::EMPTY;
    small_init.copy_from_umessage(&UMessage::new(
        UAttributesRef::empty().with_ttl(42),
        Some(b"ok"),
    ))?;
    let mut small_out = copy_owned_message(&small_init)?;
    assert_eq!(
        decode_framed(&small_msg_codec, &pub_env, pub_slice, &mut small_out),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert_eq!(small_out, small_init);
    Ok(())
}

// ============================================================================
// 3. Multi-message mixed XCDR2 + Protobuf streaming session over `Loopback`
// ============================================================================

#[test]
fn loopback_no_std_mixed_xcdrv2_and_protobuf_streaming_session() -> TestResult {
    // Runs the `#![no_std]`, zero-`alloc`, `#![forbid(unsafe_code)]` streaming
    // session compiled in `up_wire_e2e_diag_wire_interop`.
    let summary = run_no_std_mixed_loopback_session()?;
    assert_eq!(
        summary,
        SessionSummary {
            xcdr2_admitted: 3,
            protobuf_admitted: 3,
            replays_rejected: 1,
            tampers_rejected: 1,
            free_slots_after: 8,
        }
    );
    Ok(())
}

#[test]
fn loopback_mixed_batch_queue_and_zero_copy_send_with() -> TestResult {
    // Queue a mixed sequence of XCDR2 and Protobuf frames onto ONE `Loopback`
    // before draining (proving multi-slot FIFO queuing, zero-copy `Tx::send_with`,
    // `Tx::send`, `Rx::recv`, `encode_framed`, `decode_framed`, and independent
    // per-sender `ReplayWindow` state).
    let xcdr_wire = Xcdr2Wire::new(TELEMETRY_BOUNDS, &TELEMETRY_FIELDS)?;
    let xcdr_codec = Xcdr2Codec::<32>::new(xcdr_wire, INTEROP_XCDR2_FORMAT)?;
    let pb_codec = ProtobufMessageCodec::<64, 64, 64>::CURRENT;

    let xcdr_topic = UUri::local(0x2001, 1, 1, 0x8010)?;
    let pb_topic = UUri::local(0x2001, 1, 1, 0x8011)?;
    let xcdr_topic_addr = TopicAddress::new(&xcdr_topic)?;
    let pb_topic_addr = TopicAddress::new(&pb_topic)?;

    let mut bus = CompactBus::<8, 512>::new(TransportOrigin(7));
    let setup = RouteSetup::new(
        AdmissionPath::DirectTrustedSealed,
        RouteDirection::Bidirectional,
        64,
        512,
    )?;
    let xcdr_route = bus.prepare_tx(
        RouteSpec::new(&xcdr_topic, None, INTEROP_XCDR2_FORMAT),
        setup,
    )?;
    let pb_route = bus.prepare_tx(
        RouteSpec::new(&pb_topic, None, INTEROP_PROTOBUF_FORMAT),
        setup,
    )?;

    let xcdr_id = DataId::new(0x0A0B_0C0D);
    let pb_id = DataId::new(0x0E0F_1011);
    let declared = [xcdr_id, pb_id];
    let epoch = Incarnation::from_start(StartMillis::new(50_000)?, 0x4455_6677);

    let (pub_msg, notif_msg, req_msg, resp_msg) = make_all_four_umessages()?;
    let xcdr_1 = pack_telemetry(&xcdr_codec, true, 100, 10_001, [10, 20, 30, 40], 111)?;
    let xcdr_2 = pack_telemetry(&xcdr_codec, false, -200, 10_002, [50, 60, 70, 80], -222)?;

    let mut scratch = [0u8; 512];

    // Enqueue 6 mixed frames simultaneously in the single 8-slot Loopback:
    //   1. XCDR2 #1 via zero-copy `Tx::send_with` (directly into 64B-aligned slot!)
    let env_x1 = E2eEnvelope::origin(
        OriginKind::Topic,
        xcdr_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(1)?, epoch),
    );
    let meta_x1_attr = UAttributesRef::publish(v7(0x0190_0001_0000, 1), xcdr_topic_addr)?
        .with_encoding(EncodingId(INTEROP_XCDR2_FORMAT.0));
    let meta_x1 = up_core::FrameMetaRef::for_len(
        &meta_x1_attr,
        Some(FrameKind::Topic.header_size() + TELEMETRY_FRAME_LEN),
        INTEROP_XCDR2_FORMAT,
    )?;
    bus.send_with(xcdr_route, &meta_x1, |slot| {
        encode_framed(&xcdr_codec, &env_x1, &xcdr_1, slot)
    })?;

    //   2. Protobuf Publish #1 via `Tx::send`
    let env_p1 = E2eEnvelope::origin(
        OriginKind::Topic,
        pb_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(1)?, epoch),
    );
    let _ = send_framed_over_bus(
        &mut bus,
        pb_route,
        pb_topic_addr,
        v7(0x0190_0001_0000, 2),
        EncodingId(INTEROP_PROTOBUF_FORMAT.0),
        &pb_codec,
        &env_p1,
        &pub_msg,
        &mut scratch,
    )?;

    //   3. Protobuf Notification #2 via `Tx::send`
    let env_p2 = E2eEnvelope::origin(
        OriginKind::Topic,
        pb_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(2)?, epoch),
    );
    let _ = send_framed_over_bus(
        &mut bus,
        pb_route,
        pb_topic_addr,
        v7(0x0190_0001_0000, 3),
        EncodingId(INTEROP_PROTOBUF_FORMAT.0),
        &pb_codec,
        &env_p2,
        &notif_msg,
        &mut scratch,
    )?;

    //   4. XCDR2 #2 via `Tx::send`
    let env_x2 = E2eEnvelope::origin(
        OriginKind::Topic,
        xcdr_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(2)?, epoch),
    );
    let _ = send_framed_over_bus(
        &mut bus,
        xcdr_route,
        xcdr_topic_addr,
        v7(0x0190_0001_0000, 4),
        EncodingId(INTEROP_XCDR2_FORMAT.0),
        &xcdr_codec,
        &env_x2,
        &xcdr_2,
        &mut scratch,
    )?;

    //   5. Protobuf Request #3 via `Tx::send`
    let env_p3 = E2eEnvelope::origin(
        OriginKind::Topic,
        pb_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(3)?, epoch),
    );
    let _ = send_framed_over_bus(
        &mut bus,
        pb_route,
        pb_topic_addr,
        v7(0x0190_0001_0000, 5),
        EncodingId(INTEROP_PROTOBUF_FORMAT.0),
        &pb_codec,
        &env_p3,
        &req_msg,
        &mut scratch,
    )?;

    //   6. Protobuf Response #4 via `Tx::send`
    let env_p4 = E2eEnvelope::origin(
        OriginKind::Topic,
        pb_id,
        &declared,
        SequenceStamp::new(SequenceCounter::new(4)?, epoch),
    );
    let _ = send_framed_over_bus(
        &mut bus,
        pb_route,
        pb_topic_addr,
        v7(0x0190_0001_0000, 6),
        EncodingId(INTEROP_PROTOBUF_FORMAT.0),
        &pb_codec,
        &env_p4,
        &resp_msg,
        &mut scratch,
    )?;

    // 6 of 8 slots are currently occupied in the single Loopback instance.
    assert_eq!(bus.free_slots(), 2);

    let mut xcdr_win = ReplayWindow::start(SequenceCounter::new(0)?);
    let mut pb_win = ReplayWindow::start(SequenceCounter::new(0)?);
    let xcdr_slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: xcdr_id,
        declared: &declared,
    };
    let pb_slot = SlotExpectation {
        route: ReplayRoute::Topic,
        incarnation: epoch,
        source_id: pb_id,
        declared: &declared,
    };

    // Drain XCDR2 #1 directly via `Rx::recv` + `decode_framed`, then XCDR2 #2 via `recv_admitted_from_bus`.
    let mark_x1 = bus.drain_mark();
    let mut dec_x1 = Xcdr2BodyBuf::<32>::new();
    let got_x1 = bus.recv(xcdr_route, mark_x1, |rx_msg| {
        let frame = rx_msg.payload().ok_or(UStatusCode::INVALID_ARGUMENT)?;
        let admitted = xcdr_win
            .admit(xcdr_slot, frame)
            .map_err(|_| UStatusCode::DATA_LOSS)?;
        assert_eq!(
            (admitted.delivery().lost, admitted.delivery().gap),
            (0, false)
        );
        decode_framed(&xcdr_codec, &env_x1, frame, &mut dec_x1)
    })?;
    assert_eq!(got_x1, Some(()));
    assert_eq!(dec_x1, xcdr_1);
    assert_eq!(xcdr_win.high(), SequenceCounter::new(1)?);

    let mut dec_x2 = Xcdr2BodyBuf::<32>::new();
    let res_x2 = recv_admitted_from_bus(
        &mut bus,
        xcdr_route,
        &xcdr_codec,
        &mut xcdr_win,
        xcdr_slot,
        &mut dec_x2,
    )?;
    match res_x2 {
        Some(Ok(d)) => assert_eq!((d.lost, d.gap), (0, false)),
        other => return Err(format!("expected Ok delivery, got {other:?}").into()),
    }
    assert_eq!(dec_x2, xcdr_2);
    assert_eq!(xcdr_win.high(), SequenceCounter::new(2)?);
    // XCDR2 route is now empty.
    let mut unused_x = Xcdr2BodyBuf::<32>::new();
    assert_eq!(
        recv_admitted_from_bus(
            &mut bus,
            xcdr_route,
            &xcdr_codec,
            &mut xcdr_win,
            xcdr_slot,
            &mut unused_x
        )?,
        None
    );

    // Drain all 4 Protobuf UMessage frames in FIFO order and verify full fidelity.
    for (expected_pb, expected_hi) in [
        (&pub_msg, 1u64),
        (&notif_msg, 2u64),
        (&req_msg, 3u64),
        (&resp_msg, 4u64),
    ] {
        let mut dec = OwnedMessage::<64, 64, 64>::EMPTY;
        let res = recv_admitted_from_bus(
            &mut bus,
            pb_route,
            &pb_codec,
            &mut pb_win,
            pb_slot,
            &mut dec,
        )?;
        match res {
            Some(Ok(d)) => assert_eq!((d.lost, d.gap), (0, false)),
            other => return Err(format!("expected Ok delivery, got {other:?}").into()),
        }
        assert_eq!(&dec, expected_pb);
        assert_eq!(pb_win.high(), SequenceCounter::new(expected_hi)?);
    }
    // Protobuf route is now empty and all 8 slots are released and wiped.
    let mut unused_p = OwnedMessage::<64, 64, 64>::EMPTY;
    assert_eq!(
        recv_admitted_from_bus(
            &mut bus,
            pb_route,
            &pb_codec,
            &mut pb_win,
            pb_slot,
            &mut unused_p
        )?,
        None
    );
    assert_eq!(bus.free_slots(), 8);

    bus.retire_tx(xcdr_route)?;
    bus.retire_tx(pb_route)?;
    Ok(())
}
