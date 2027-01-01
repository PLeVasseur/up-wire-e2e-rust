// SPDX-License-Identifier: Apache-2.0
//! `#![no_std]` zero-allocation cross-wire interoperability helpers composing
//! `up-core`, `up-wire-e2e`, `up-wire-xcdrv2`, and `up-wire-protobuf-core`.
//!
//! Compiling this library crate under `#![no_std]` and `#![forbid(unsafe_code)]`
//! with zero `alloc` statically proves that cross-wire framing, verification,
//! replay protection, and `up_core::Loopback` `Tx`/`Rx` streaming require zero
//! heap allocation and zero `unsafe`.

#![no_std]
#![forbid(unsafe_code)]

use up_core::frame::{AdmissionPath, TransportOrigin};
use up_core::profiles::CompactBus;
use up_core::wire::{WireCodec, WireEnvelope, decode_framed, encode_framed};
use up_core::{
    EncodingId, RouteDirection, RouteHandle, RouteSetup, RouteSpec, Rx, TopicAddress, Tx, UMessage,
    UStatusCode, UUID, UUri, WireFormatId,
};
use up_wire_e2e::{
    AdmitError, DataId, E2eEnvelope, Incarnation, OriginKind, ReplayDelivery, ReplayRefusal,
    ReplayRoute, ReplayWindow, SequenceCounter, SequenceStamp, SlotExpectation,
};
use up_wire_protobuf_core::{OwnedMessage, PROTOBUF_WIRE_FORMAT_ID, ProtobufMessageCodec};
use up_wire_xcdrv2::{
    CodecBounds, XCDR2_FORMAT_ID_MIN, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Field, Xcdr2Primitive,
    Xcdr2Wire,
};

/// Private-use XCDR2 wire format identifier used across interop sessions.
pub const INTEROP_XCDR2_FORMAT: WireFormatId = WireFormatId(XCDR2_FORMAT_ID_MIN);

/// Canonical Protobuf wire format identifier re-exported for session routing.
pub const INTEROP_PROTOBUF_FORMAT: WireFormatId = PROTOBUF_WIRE_FORMAT_ID;

/// Multi-field XCDR2 vehicle telemetry declaration exercising Booleans,
/// alignment gaps, signed/unsigned scalars across widths, and fixed arrays.
pub const TELEMETRY_FIELDS: [Xcdr2Field<'static>; 5] = [
    Xcdr2Field {
        mandatory: true,
        ..Xcdr2Field::scalar(b"active", Xcdr2Primitive::Boolean)
    },
    Xcdr2Field::scalar(b"torque_nm", Xcdr2Primitive::I16),
    Xcdr2Field::scalar(b"timestamp_ms", Xcdr2Primitive::U64),
    Xcdr2Field::array(b"wheel_rpm", Xcdr2Primitive::U16, &[4]),
    Xcdr2Field::scalar(b"steering_mdeg", Xcdr2Primitive::I32),
];

/// Bounds for [`TELEMETRY_FIELDS`] (8 B XCDR2 header + 24 B body = 32 B frame;
/// XCDR2 caps primitive alignment at 4 bytes).
pub const TELEMETRY_BOUNDS: CodecBounds = CodecBounds { max_size: 64 };

/// Exact XCDR2 body length for [`TELEMETRY_FIELDS`].
pub const TELEMETRY_BODY_LEN: usize = 24;

/// Exact XCDR2 serialized frame length for [`TELEMETRY_FIELDS`] (8 B header + 24 B body).
pub const TELEMETRY_FRAME_LEN: usize = 32;

/// Error returned when admitting a framed message through an E2E replay window
/// and decoding its inner payload through a [`WireCodec`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AdmittedDecodeError {
    /// E2E Profile 1 verification or replay-window admission failed before decode.
    Admit(AdmitError),
    /// Inner [`WireCodec::decode_into`] failed after E2E verification and admission.
    Decode(UStatusCode),
}

/// Encode `msg` with `codec` inside a real [`E2eEnvelope`] using [`encode_framed`].
pub fn seal_message<C>(
    codec: &C,
    envelope: &E2eEnvelope<'_>,
    msg: &C::Message,
    out: &mut [u8],
) -> Result<usize, UStatusCode>
where
    C: WireCodec,
{
    encode_framed(codec, envelope, msg, out)
}

/// Verify `frame` through [`E2eEnvelope`] and decode directly into `out` via [`decode_framed`].
pub fn verify_and_decode<C>(
    codec: &C,
    envelope: &E2eEnvelope<'_>,
    frame: &[u8],
    out: &mut C::Message,
) -> Result<(), UStatusCode>
where
    C: WireCodec,
{
    decode_framed(codec, envelope, frame, out)
}

/// Verify `frame` through `window.admit(slot, frame)` and decode the admitted
/// payload into `out` via `codec.decode_into`.
///
/// The replay window moves only after integrity, identity, and incarnation
/// checks pass; a corrupted or misrouted frame leaves both `window` and `out`
/// untouched.
pub fn admit_and_decode<C>(
    codec: &C,
    window: &mut ReplayWindow,
    slot: SlotExpectation<'_>,
    frame: &[u8],
    out: &mut C::Message,
) -> Result<ReplayDelivery, AdmittedDecodeError>
where
    C: WireCodec,
{
    let admitted = window
        .admit(slot, frame)
        .map_err(AdmittedDecodeError::Admit)?;
    codec
        .decode_into(admitted.payload(), out)
        .map_err(AdmittedDecodeError::Decode)?;
    Ok(admitted.delivery())
}

/// Verify `frame` via [`WireEnvelope::verify`] and return the verified inner payload slice.
pub fn verified_payload<'a>(
    envelope: &E2eEnvelope<'_>,
    frame: &'a [u8],
) -> Result<&'a [u8], UStatusCode> {
    envelope.verify(frame)
}

/// Summary counters returned by [`run_no_std_mixed_loopback_session`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SessionSummary {
    /// Count of admitted XCDR2 frames decoded from the loopback bus.
    pub xcdr2_admitted: usize,
    /// Count of admitted Protobuf `UMessage` frames decoded from the loopback bus.
    pub protobuf_admitted: usize,
    /// Count of duplicate/replayed frames rejected on the loopback bus.
    pub replays_rejected: usize,
    /// Count of tampered frames rejected on the loopback bus before replay window update.
    pub tampers_rejected: usize,
    /// Remaining free slots on the `Loopback` after draining (must equal total slots).
    pub free_slots_after: usize,
}

/// Send one E2E-protected, codec-encoded payload on `route` over a `#![no_std]`
/// [`CompactBus`] using [`encode_framed`] and [`Tx::send`].
#[allow(
    clippy::too_many_arguments,
    reason = "explicit no_std parameters keep zero-allocation framing transparent"
)]
pub fn send_framed_over_bus<const SLOTS: usize, const MTU: usize, C>(
    bus: &mut CompactBus<SLOTS, MTU>,
    route: RouteHandle,
    topic: TopicAddress<'_>,
    transport_id: UUID,
    encoding: EncodingId,
    codec: &C,
    envelope: &E2eEnvelope<'_>,
    msg: &C::Message,
    scratch: &mut [u8],
) -> Result<usize, UStatusCode>
where
    C: WireCodec,
{
    let frame_len = encode_framed(codec, envelope, msg, scratch)?;
    let wire_bytes = scratch.get(..frame_len).ok_or(UStatusCode::INTERNAL)?;
    let transport_msg = UMessage::publish(transport_id, topic)?.with_payload(encoding, wire_bytes);
    bus.send(route, &transport_msg, codec.wire_format())?;
    Ok(frame_len)
}

/// Receive one frame from `route` via [`Rx::recv`], admit it through `window`,
/// and decode its inner payload directly into `out` with zero heap allocation.
pub fn recv_admitted_from_bus<const SLOTS: usize, const MTU: usize, C>(
    bus: &mut CompactBus<SLOTS, MTU>,
    route: RouteHandle,
    codec: &C,
    window: &mut ReplayWindow,
    slot: SlotExpectation<'_>,
    out: &mut C::Message,
) -> Result<Option<Result<ReplayDelivery, AdmittedDecodeError>>, UStatusCode>
where
    C: WireCodec,
{
    let mark = bus.drain_mark();
    bus.recv(route, mark, |rx_msg| {
        let Some(frame) = rx_msg.payload() else {
            return Err(UStatusCode::INVALID_ARGUMENT);
        };
        Ok(admit_and_decode(codec, window, slot, frame, out))
    })
}

/// Run a complete `#![no_std]` zero-heap, zero-`unsafe` mixed XCDR2 + Protobuf
/// streaming session over a single [`CompactBus`] (`Loopback`).
///
/// Exercises `Tx::send`, `Rx::recv`, `encode_framed`, `decode_framed`,
/// `Xcdr2Codec`, `ProtobufMessageCodec`, `E2eEnvelope`, and `ReplayWindow`
/// (including live duplicate-replay and single-bit tamper rejection on the bus).
pub fn run_no_std_mixed_loopback_session() -> Result<SessionSummary, UStatusCode> {
    let xcdr_wire = Xcdr2Wire::new(TELEMETRY_BOUNDS, &TELEMETRY_FIELDS)
        .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
    let xcdr_codec = Xcdr2Codec::<32>::new(xcdr_wire, INTEROP_XCDR2_FORMAT)?;
    let pb_codec = ProtobufMessageCodec::<32, 64, 64>::CURRENT;

    let xcdr_topic = UUri::local(0x10AB, 1, 1, 0x8001)?;
    let pb_topic = UUri::local(0x10AB, 1, 1, 0x8002)?;
    let xcdr_topic_addr = TopicAddress::new(&xcdr_topic)?;
    let pb_topic_addr = TopicAddress::new(&pb_topic)?;

    let mut bus = CompactBus::<8, 256>::new(TransportOrigin(1));
    let setup = RouteSetup::new(
        AdmissionPath::DirectTrustedSealed,
        RouteDirection::Bidirectional,
        64,
        256,
    )?;
    let xcdr_route = bus.prepare_tx(
        RouteSpec::new(&xcdr_topic, None, INTEROP_XCDR2_FORMAT),
        setup,
    )?;
    let pb_route = bus.prepare_tx(
        RouteSpec::new(&pb_topic, None, INTEROP_PROTOBUF_FORMAT),
        setup,
    )?;

    let xcdr_id = DataId::new(0x1100_0001);
    let pb_id = DataId::new(0x2200_0002);
    let declared = [xcdr_id, pb_id];
    let epoch = Incarnation::new(0x0000_0042_0000_0001).map_err(|e| e.to_status_code())?;

    let mut xcdr_window =
        ReplayWindow::start(SequenceCounter::new(10).map_err(|e| e.to_status_code())?);
    let mut pb_window =
        ReplayWindow::start(SequenceCounter::new(20).map_err(|e| e.to_status_code())?);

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

    let mut scratch = [0u8; 256];
    let mut xcdr_admitted: usize = 0;
    let mut protobuf_admitted: usize = 0;
    let mut replays_rejected: usize = 0;
    let mut tampers_rejected: usize = 0;

    // Interleave 3 XCDR2 frames and 3 Protobuf UMessage frames over the same Loopback bus.
    let mut step: u64 = 0;
    while step < 3 {
        let step_u16 = u16::try_from(step).map_err(|_| UStatusCode::OUT_OF_RANGE)?;
        let step_i16 = i16::try_from(step).map_err(|_| UStatusCode::OUT_OF_RANGE)?;
        let step_i32 = i32::try_from(step).map_err(|_| UStatusCode::OUT_OF_RANGE)?;

        // 1) XCDR2 frame at counter 11 + step.
        let active = Xcdr2Primitive::Boolean
            .encode_scalar(u64::from(step_u16 % 2))
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        let torque = Xcdr2Primitive::I16
            .encode_signed(i64::from(-250 + step_i16 * 125))
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        let ts = Xcdr2Primitive::U64
            .encode_scalar(1_700_000_000_000 + step * 100)
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
        let wheel_base: u16 = 400 + step_u16 * 20;
        let mut wheel_bytes = [0u8; 8];
        let mut w_idx: usize = 0;
        while w_idx < 4 {
            let w_u16 = u16::try_from(w_idx).map_err(|_| UStatusCode::OUT_OF_RANGE)?;
            let le = (wheel_base + w_u16).to_le_bytes();
            let start = w_idx * 2;
            if let Some(dst) = wheel_bytes.get_mut(start..start + 2) {
                dst.copy_from_slice(&le);
            }
            w_idx += 1;
        }
        let steer = Xcdr2Primitive::I32
            .encode_signed(i64::from(1500 - step_i32 * 500))
            .map_err(|_| UStatusCode::INVALID_ARGUMENT)?;

        let mut xcdr_msg = Xcdr2BodyBuf::<32>::new();
        xcdr_codec
            .pack(
                &[
                    active.as_bytes(),
                    torque.as_bytes(),
                    ts.as_bytes(),
                    &wheel_bytes,
                    steer.as_bytes(),
                ],
                &mut xcdr_msg,
            )
            .map_err(|e| e.to_status_code())?;

        let xcdr_ctr = SequenceCounter::new(11 + step).map_err(|e| e.to_status_code())?;
        let xcdr_env = E2eEnvelope::origin(
            OriginKind::Topic,
            xcdr_id,
            &declared,
            SequenceStamp::new(xcdr_ctr, epoch),
        );
        let xcdr_tx_id = UUID::from_words(0x0190_0000_0000_7000 + step, 0x8000_0000_0000_0001);
        let xcdr_wire_len = send_framed_over_bus(
            &mut bus,
            xcdr_route,
            xcdr_topic_addr,
            xcdr_tx_id,
            EncodingId(INTEROP_XCDR2_FORMAT.0),
            &xcdr_codec,
            &xcdr_env,
            &xcdr_msg,
            &mut scratch,
        )?;

        // Also transmit a duplicate copy of step 0 to prove live replay rejection on the bus.
        if step == 0 {
            let dup_bytes = scratch.get(..xcdr_wire_len).ok_or(UStatusCode::INTERNAL)?;
            let dup_id = UUID::from_words(0x0190_0000_0000_70F0, 0x8000_0000_0000_0001);
            let dup_msg = UMessage::publish(dup_id, xcdr_topic_addr)?
                .with_payload(EncodingId(INTEROP_XCDR2_FORMAT.0), dup_bytes);
            bus.send(xcdr_route, &dup_msg, INTEROP_XCDR2_FORMAT)?;
        }

        // 2) Protobuf UMessage frame at counter 21 + step.
        let inner_id = UUID::from_words(0x0190_0000_0001_7000 + step, 0x8000_0000_0000_0010);
        let payload_samples: [&[u8]; 3] = [b"sample-0", b"sample-1", b"sample-2"];
        let sample_idx = usize::try_from(step).map_err(|_| UStatusCode::OUT_OF_RANGE)?;
        let sample = *payload_samples
            .get(sample_idx)
            .ok_or(UStatusCode::INTERNAL)?;
        let borrowed_pb =
            UMessage::publish(inner_id, pb_topic_addr)?.with_payload(EncodingId(2), sample);
        let mut owned_pb = OwnedMessage::<32, 64, 64>::EMPTY;
        owned_pb.copy_from_umessage(&borrowed_pb)?;

        let pb_ctr = SequenceCounter::new(21 + step).map_err(|e| e.to_status_code())?;
        let pb_env = E2eEnvelope::origin(
            OriginKind::Topic,
            pb_id,
            &declared,
            SequenceStamp::new(pb_ctr, epoch),
        );
        let pb_tx_id = UUID::from_words(0x0190_0000_0002_7000 + step, 0x8000_0000_0000_0002);
        let pb_wire_len = send_framed_over_bus(
            &mut bus,
            pb_route,
            pb_topic_addr,
            pb_tx_id,
            EncodingId(INTEROP_PROTOBUF_FORMAT.0),
            &pb_codec,
            &pb_env,
            &owned_pb,
            &mut scratch,
        )?;

        // Also inject a single-bit tampered Protobuf frame on step 1 to prove live tamper rejection.
        if step == 1 {
            if let Some(byte) = scratch.get_mut(pb_wire_len.saturating_sub(1)) {
                *byte ^= 0x01;
            }
            let bad_bytes = scratch.get(..pb_wire_len).ok_or(UStatusCode::INTERNAL)?;
            let bad_id = UUID::from_words(0x0190_0000_0002_70F1, 0x8000_0000_0000_0002);
            let bad_msg = UMessage::publish(bad_id, pb_topic_addr)?
                .with_payload(EncodingId(INTEROP_PROTOBUF_FORMAT.0), bad_bytes);
            bus.send(pb_route, &bad_msg, INTEROP_PROTOBUF_FORMAT)?;
        }

        // Drain XCDR2 route.
        let mut dec_xcdr = Xcdr2BodyBuf::<32>::new();
        let first_xcdr = recv_admitted_from_bus(
            &mut bus,
            xcdr_route,
            &xcdr_codec,
            &mut xcdr_window,
            xcdr_slot,
            &mut dec_xcdr,
        )?;
        match first_xcdr {
            Some(Ok(delivery)) if !delivery.gap && delivery.lost == 0 && dec_xcdr == xcdr_msg => {
                xcdr_admitted += 1;
            }
            _ => return Err(UStatusCode::DATA_LOSS),
        }
        if step == 0 {
            let mut sentinel = dec_xcdr.clone();
            let dup_res = recv_admitted_from_bus(
                &mut bus,
                xcdr_route,
                &xcdr_codec,
                &mut xcdr_window,
                xcdr_slot,
                &mut sentinel,
            )?;
            match dup_res {
                Some(Err(AdmittedDecodeError::Admit(AdmitError::Replay(
                    ReplayRefusal::Duplicate,
                )))) if sentinel == dec_xcdr => {
                    replays_rejected += 1;
                }
                _ => return Err(UStatusCode::INTERNAL),
            }
        }

        // Drain Protobuf route.
        let mut dec_pb = OwnedMessage::<32, 64, 64>::EMPTY;
        let first_pb = recv_admitted_from_bus(
            &mut bus,
            pb_route,
            &pb_codec,
            &mut pb_window,
            pb_slot,
            &mut dec_pb,
        )?;
        match first_pb {
            Some(Ok(delivery)) if !delivery.gap && delivery.lost == 0 && dec_pb == owned_pb => {
                protobuf_admitted += 1;
            }
            _ => return Err(UStatusCode::DATA_LOSS),
        }
        if step == 1 {
            let mut kept_pb = OwnedMessage::<32, 64, 64>::EMPTY;
            kept_pb.copy_from_umessage(&dec_pb.as_umessage())?;
            let bad_res = recv_admitted_from_bus(
                &mut bus,
                pb_route,
                &pb_codec,
                &mut pb_window,
                pb_slot,
                &mut kept_pb,
            )?;
            match bad_res {
                Some(Err(AdmittedDecodeError::Admit(AdmitError::Frame(
                    up_wire_e2e::E2eError::Corrupt,
                )))) if kept_pb == dec_pb => {
                    tampers_rejected += 1;
                }
                _ => return Err(UStatusCode::INTERNAL),
            }
        }

        step += 1;
    }

    Ok(SessionSummary {
        xcdr2_admitted: xcdr_admitted,
        protobuf_admitted,
        replays_rejected,
        tampers_rejected,
        free_slots_after: bus.free_slots(),
    })
}
