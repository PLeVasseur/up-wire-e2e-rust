-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline

/-!
# Non-vacuity witnesses

Instantiates every headline theorem in `UpWireE2eCore.Headline` on concrete extracted values with
inhabited premises (`CanonOf` and `CanonicalAuthorityBytes` on `"veh"` endpoints proved by
`decide`, plus negative authority validation on `"Upper.Case"`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires
open UpWireE2eCore UpWireE2eCore.Headline

namespace UpWireE2eCore.Witness

/-- `"1234"`. -/
def bytes4 : Slice U8 := Slice.from [49#u8, 50#u8, 51#u8, 52#u8] (by scalar_tac)
/-- `"56789"`. -/
def bytes5 : Slice U8 := Slice.from [53#u8, 54#u8, 55#u8, 56#u8, 57#u8] (by scalar_tac)
/-- The canonical authority `"veh"`. -/
def veh : Slice U8 := Slice.from [118#u8, 101#u8, 104#u8] (by scalar_tac)
/-- The all-ones initial CRC-64/XZ register. -/
def crc0 : checksum.Crc64Xz := { register := 18446744073709551615#u64 }
/-- `"1234"` sealed around `"56789"` with the CRC-64/XZ check value `0x995dc9bbdf1939fa`. -/
def block0 : checksum.Crc64Block :=
  { header := bytes4, tag := 11051210869376104954#u64, payload := bytes5 }
/-- A publish source: authority `"veh"`, type `0x1234`, instance 1, major 2, topic `0x8001`. -/
def src0 : data_id.CanonicalEndpoint :=
  { authority := veh, type_id := 4660#u16, instance_id := 1#u16, major_version := 2#u8,
    resource_id := 32769#u16 }
/-- The spec view of `src0`. -/
def srcU0 : E2E.Canonical :=
  { authority := "veh", typeId := 4660, instanceId := 1, major := 2, resource := 32769 }
/-- An RPC sink: method `7`. -/
def sink0 : data_id.CanonicalEndpoint :=
  { authority := veh, type_id := 4660#u16, instance_id := 1#u16, major_version := 2#u8,
    resource_id := 7#u16 }
/-- The spec view of `sink0`. -/
def sinkU0 : E2E.Canonical :=
  { authority := "veh", typeId := 4660, instanceId := 1, major := 2, resource := 7 }
/-- Publish resources: topic source and route, no sink. -/
def res0 : data_id.RouteResources := { source := 32769#u16, route := 32769#u16, sink := none }

theorem canonSrc0 : CanonOf src0 srcU0 := by
  simp only [CanonOf, src0, srcU0, oct, veh, Slice.from]; decide

theorem canonSink0 : CanonOf sink0 sinkU0 := by
  simp only [CanonOf, sink0, sinkU0, oct, veh, Slice.from]; decide

/-- The encoding of `src0` (`E2E.uriBytes`). -/
def enc0 : data_id.EncodedEndpoint :=
  { authority_octet_len := 3#u8, authority_slice := veh,
    encoded_fields := Array.make 7#usize [18#u8, 52#u8, 0#u8, 1#u8, 2#u8, 128#u8, 1#u8] }
/-- A Data-ID. -/
def id0 : data_id.DataId := { raw := 305419896#u32 }
/-- The declared sender set `[id0]`. -/
def declared0 : Slice data_id.DataId := Slice.from [id0] (by scalar_tac)
/-- A 32-byte digest. -/
def digest0 : Array U8 32#usize := Array.repeat 32#usize 7#u8
/-- The publish tuple of `src0` on route `0x8001`. -/
def tuple0 : data_id.DataIdTuple :=
  { kind_wire_tag := 1#u8, source_endpoint := enc0,
    route_wire_octets := Array.make 2#usize [128#u8, 1#u8], sink_endpoint := none }
/-- The eight leading octets of a materialized tuple. -/
def tupleBytes0 : data_id.DataIdTupleBytes := { octets := Array.repeat 292#usize 0#u8, active_len := 8#usize }
/-- Counter 42. -/
def ctr0 : stamp.SequenceCounter := { raw := 42#u64 }
/-- Start time 1000 ms. -/
def start0 : stamp.StartMillis := { raw := 1000#u64 }
/-- Incarnation 7. -/
def inc0 : stamp.Incarnation := { raw := 7#u128 }
/-- A wire-valid stamp. -/
def stamp0 : stamp.SequenceStamp := { counter := ctr0, incarnation := inc0 }
/-- A replay history: one in-order, one late and one duplicate counter. -/
def hist0 : Slice stamp.SequenceCounter := Slice.from [⟨13#u64⟩, ⟨11#u64⟩, ⟨12#u64⟩] (by scalar_tac)
/-- A window at floor 10, high 12, with counters 12 and 10 seen. -/
def win0 : replay.ReplayWindow := { epoch_floor := 10#u64, high_water := 12#u64, arrival_mask := 5#u64 }
/-- A delivery without loss. -/
def del0 : replay.ReplayDelivery := { lost := 0#u64, gap := false }
/-- A topic slot for `id0`. -/
def slot0 : replay.SlotExpectation :=
  { route := .Topic, incarnation := inc0, source_id := id0, declared := declared0 }
/-- A view of `"1234"`. The theorems hold for it although no such frame verifies. -/
def ver0 : profile1.VerifiedPayload := { frame_octets := bytes4, header_kind := .Response }
/-- An admitted frame over `ver0`. -/
def adm0 : replay.AdmittedFrame := { verified_frame := ver0, window_delivery := del0 }
/-- `"1234"` covering `"56789"`. -/
def cov0 : profile1.CoveredFrame := { frame := bytes4, payload := bytes5 }
/-- A single covered span `[0, 2)` inside a payload. -/
def span0 : profile1.CoveredSpan := { offset := 0#usize, len := 2#usize }
/-- A single-element span slice `[span0]`. -/
def spans0 : Slice profile1.CoveredSpan := Slice.from [span0] (by scalar_tac)
/-- A multi-span verified view over `bytes4`. -/
def verSpans0 : profile1.VerifiedSpans :=
  { frame_octets := bytes4, covered_spans := spans0, header_kind := .Response }
/-- A zeroed topic header. -/
def hdr0 : profile1.ProtectedHeader := { raw_octets := Array.repeat 48#usize 0#u8, header_kind := .Topic }
/-- The legal row of an ordinary failure with status 3. -/
def row0 : response.ResponseFields := { result := 1#u8, status := 3#u16, refusal := 0#u8 }
/-- A reply expectation for `id0` and `stamp0` with outer status OK. -/
def exp0 : response.ReplyExpectation := { client_id := id0, sent_stamp := stamp0, outer_commstatus := ⟨0#i32⟩ }
/-- A reply that reports `InvalidArgument`. -/
def rep0 : response.ReplyDescriptor :=
  { server_id := id0, client_id := id0, sent_stamp := stamp0, outcome := .Failed ⟨.InvalidArgument⟩ }
/-- An origin envelope mode for a topic frame. -/
def envMode0 : envelope.EnvelopeMode := .Origin .Topic id0 stamp0
/-- A topic `E2eEnvelope` expecting `id0`. -/
def env0 : envelope.E2eEnvelope := { mode := envMode0, declared := declared0 }
/-- A 32-byte zeroed header buffer for topic sealing. -/
def hdr32 : Slice U8 := Array.to_slice (Array.repeat 32#usize 0#u8)
/-- An empty slice for the zero-length Profile 1 trailer. -/
def empty0 : Slice U8 := Array.to_slice (Std.Array.empty U8)
/-- A non-canonical authority containing uppercase ASCII (`"Upper"`). -/
def upperAuth : Slice U8 := Slice.from [85#u8, 112#u8, 112#u8, 101#u8, 114#u8] (by scalar_tac)

/-! The `*WF` and canonical-authority hypotheses hold of these values, so implications are non-vacuous. -/

theorem stampWF0 : StampWF stamp0 := by
  constructor <;> simp [CounterWF, IncarnationWF, stamp0, ctr0, inc0]
theorem startWF0 : StartWF start0 := by simp [StartWF, start0]
theorem windowWF0 : WindowWF win0 := by constructor <;> simp [win0]
theorem replyWF0 : ReplyWF rep0 := ⟨stampWF0, by simp [OutcomeWF, rep0, absUCode]⟩
theorem vehAuthValid : CanonicalAuthorityBytes (oct veh) := by
  simp only [CanonicalAuthorityBytes, oct, veh, Slice.from]; decide
theorem upperAuthInvalid : ¬ CanonicalAuthorityBytes (oct upperAuth) := by
  simp only [CanonicalAuthorityBytes, oct, upperAuth, Slice.from]; decide

theorem crc64xz_clone_w : type_of% (crc64xz_clone_refines crc0) :=
  crc64xz_clone_refines crc0

theorem crc64xz_initial_w : type_of% (crc64xz_initial_refines) :=
  crc64xz_initial_refines

theorem crc64xz_step_bit_w : type_of% (crc64xz_step_bit_refines 5#u64) :=
  crc64xz_step_bit_refines 5#u64

theorem crc64xz_feed_byte_w : type_of% (crc64xz_feed_byte_refines 5#u64 1#u8) :=
  crc64xz_feed_byte_refines 5#u64 1#u8

theorem crc64xz_update_w : type_of% (crc64xz_update_refines crc0 bytes4) :=
  crc64xz_update_refines crc0 bytes4

theorem crc64xz_finalize_w : type_of% (crc64xz_finalize_refines crc0) :=
  crc64xz_finalize_refines crc0

theorem crc64xz_compute_w : type_of% (crc64xz_compute_refines bytes4) :=
  crc64xz_compute_refines bytes4

theorem crc64xz_compute_pair_w : type_of% (crc64xz_compute_pair_refines bytes4 bytes5) :=
  crc64xz_compute_pair_refines bytes4 bytes5

theorem crc64xz_single_octet_fault_w : type_of% (crc64xz_single_octet_fault_refines bytes4 bytes4) :=
  crc64xz_single_octet_fault_refines bytes4 bytes4

theorem crc64block_clone_w : type_of% (crc64block_clone_refines block0) :=
  crc64block_clone_refines block0

theorem crc64block_seal_w : type_of% (crc64block_seal_refines bytes4 bytes5) :=
  crc64block_seal_refines bytes4 bytes5

theorem crc64block_verify_w : type_of% (crc64block_verify_refines block0) :=
  crc64block_verify_refines block0

theorem crc64block_covered_w : type_of% (crc64block_covered_refines block0) :=
  crc64block_covered_refines block0

theorem crc64block_serialize_w : type_of% (crc64block_serialize_refines block0) :=
  crc64block_serialize_refines block0

theorem sha256_w : type_of% (sha256_refines bytes4) :=
  sha256_refines bytes4

theorem sequence_counter_clone_w : type_of% (sequence_counter_clone_refines ctr0) :=
  sequence_counter_clone_refines ctr0

theorem sequence_counter_new_w : type_of% (sequence_counter_new_refines 5#u64) :=
  sequence_counter_new_refines 5#u64

theorem sequence_counter_get_w : type_of% (sequence_counter_get_refines ctr0) :=
  sequence_counter_get_refines ctr0

theorem start_millis_clone_w : type_of% (start_millis_clone_refines start0) :=
  start_millis_clone_refines start0

theorem start_millis_new_w : type_of% (start_millis_new_refines 5#u64) :=
  start_millis_new_refines 5#u64

theorem start_millis_get_w : type_of% (start_millis_get_refines start0) :=
  start_millis_get_refines start0

theorem incarnation_clone_w : type_of% (incarnation_clone_refines inc0) :=
  incarnation_clone_refines inc0

theorem incarnation_new_w : type_of% (incarnation_new_refines 5#u128) :=
  incarnation_new_refines 5#u128

theorem incarnation_from_start_w : type_of% (incarnation_from_start_refines start0 7#u32) :=
  incarnation_from_start_refines start0 7#u32

theorem incarnation_get_w : type_of% (incarnation_get_refines inc0) :=
  incarnation_get_refines inc0

theorem sequence_stamp_clone_w : type_of% (sequence_stamp_clone_refines stamp0) :=
  sequence_stamp_clone_refines stamp0

theorem sequence_stamp_new_w : type_of% (sequence_stamp_new_refines ctr0 inc0) :=
  sequence_stamp_new_refines ctr0 inc0

theorem refusal_kind_clone_w : type_of% (refusal_kind_clone_refines response.RefusalKind.Stale) :=
  refusal_kind_clone_refines response.RefusalKind.Stale

theorem refusal_kind_wire_code_w : type_of% (refusal_kind_wire_code_refines response.RefusalKind.Stale) :=
  refusal_kind_wire_code_refines response.RefusalKind.Stale

theorem refusal_kind_from_wire_code_w : type_of% (refusal_kind_from_wire_code_refines 2#u8) :=
  refusal_kind_from_wire_code_refines 2#u8

theorem reply_outcome_clone_w : type_of% (reply_outcome_clone_refines response.ReplyOutcome.Value) :=
  reply_outcome_clone_refines response.ReplyOutcome.Value

theorem reply_outcome_to_fields_w : type_of% (reply_outcome_to_fields_refines response.ReplyOutcome.Value) :=
  reply_outcome_to_fields_refines response.ReplyOutcome.Value

theorem response_fields_clone_w : type_of% (response_fields_clone_refines row0) :=
  response_fields_clone_refines row0

theorem response_fields_decode_w : type_of% (response_fields_decode_refines row0) :=
  response_fields_decode_refines row0

theorem reply_expectation_clone_w : type_of% (reply_expectation_clone_refines exp0) :=
  reply_expectation_clone_refines exp0

theorem reply_descriptor_clone_w : type_of% (reply_descriptor_clone_refines rep0) :=
  reply_descriptor_clone_refines rep0

theorem echo_error_clone_w : type_of% (echo_error_clone_refines response.EchoError.StampMismatch) :=
  echo_error_clone_refines response.EchoError.StampMismatch

theorem canonical_endpoint_clone_w : type_of% (canonical_endpoint_clone_refines src0) :=
  canonical_endpoint_clone_refines src0

theorem canonical_endpoint_encode_bytes_w : type_of% (canonical_endpoint_encode_bytes_refines src0) :=
  canonical_endpoint_encode_bytes_refines src0

theorem endpoint_error_clone_w : type_of% (endpoint_error_clone_refines data_id.EndpointError.ReservedType) :=
  endpoint_error_clone_refines data_id.EndpointError.ReservedType

theorem data_id_error_clone_w : type_of% (data_id_error_clone_refines data_id.DataIdError.UnknownKind) :=
  data_id_error_clone_refines data_id.DataIdError.UnknownKind

theorem encoded_endpoint_clone_w : type_of% (encoded_endpoint_clone_refines enc0) :=
  encoded_endpoint_clone_refines enc0

theorem encoded_endpoint_authority_len_w : type_of% (encoded_endpoint_authority_len_refines enc0) :=
  encoded_endpoint_authority_len_refines enc0

theorem encoded_endpoint_authority_bytes_w : type_of% (encoded_endpoint_authority_bytes_refines enc0) :=
  encoded_endpoint_authority_bytes_refines enc0

theorem encoded_endpoint_field_octets_w : type_of% (encoded_endpoint_field_octets_refines enc0) :=
  encoded_endpoint_field_octets_refines enc0

theorem data_id_clone_w : type_of% (data_id_clone_refines id0) :=
  data_id_clone_refines id0

theorem data_id_new_w : type_of% (data_id_new_refines 7#u32) :=
  data_id_new_refines 7#u32

theorem data_id_from_digest_w : type_of% (data_id_from_digest_refines digest0) :=
  data_id_from_digest_refines digest0

theorem data_id_to_big_endian_w : type_of% (data_id_to_big_endian_refines id0) :=
  data_id_to_big_endian_refines id0

theorem data_id_derive_publish_w : type_of% (data_id_derive_publish_refines src0 5#u16 srcU0 canonSrc0) :=
  data_id_derive_publish_refines src0 5#u16 srcU0 canonSrc0

theorem data_id_derive_request_w : type_of% (data_id_derive_request_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_derive_request_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_derive_response_w : type_of% (data_id_derive_response_refines src0 5#u16 srcU0 canonSrc0) :=
  data_id_derive_response_refines src0 5#u16 srcU0 canonSrc0

theorem data_id_derive_notification_w : type_of% (data_id_derive_notification_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_derive_notification_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_derive_from_wire_tag_w : type_of% (data_id_derive_from_wire_tag_refines 1#u8 src0 5#u16 none srcU0 none canonSrc0 rfl) :=
  data_id_derive_from_wire_tag_refines 1#u8 src0 5#u16 none srcU0 none canonSrc0 rfl

theorem route_resources_clone_w : type_of% (route_resources_clone_refines res0) :=
  route_resources_clone_refines res0

theorem data_id_tuple_clone_w : type_of% (data_id_tuple_clone_refines tuple0) :=
  data_id_tuple_clone_refines tuple0

theorem data_id_tuple_kind_tag_w : type_of% (data_id_tuple_kind_tag_refines tuple0) :=
  data_id_tuple_kind_tag_refines tuple0

theorem data_id_tuple_sender_w : type_of% (data_id_tuple_sender_refines tuple0) :=
  data_id_tuple_sender_refines tuple0

theorem data_id_tuple_route_octets_w : type_of% (data_id_tuple_route_octets_refines tuple0) :=
  data_id_tuple_route_octets_refines tuple0

theorem data_id_tuple_sink_w : type_of% (data_id_tuple_sink_refines tuple0) :=
  data_id_tuple_sink_refines tuple0

theorem data_id_tuple_is_topic_resource_w : type_of% (data_id_tuple_is_topic_resource_refines 5#u16) :=
  data_id_tuple_is_topic_resource_refines 5#u16

theorem data_id_tuple_is_method_resource_w : type_of% (data_id_tuple_is_method_resource_refines 5#u16) :=
  data_id_tuple_is_method_resource_refines 5#u16

theorem data_id_tuple_check_wire_resources_w : type_of% (data_id_tuple_check_wire_resources_refines 1#u8 res0 none rfl) :=
  data_id_tuple_check_wire_resources_refines 1#u8 res0 none rfl

theorem data_id_tuple_for_publish_w : type_of% (data_id_tuple_for_publish_refines src0 5#u16 srcU0 canonSrc0) :=
  data_id_tuple_for_publish_refines src0 5#u16 srcU0 canonSrc0

theorem data_id_tuple_for_request_w : type_of% (data_id_tuple_for_request_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_tuple_for_request_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_tuple_for_response_w : type_of% (data_id_tuple_for_response_refines src0 5#u16 srcU0 canonSrc0) :=
  data_id_tuple_for_response_refines src0 5#u16 srcU0 canonSrc0

theorem data_id_tuple_for_notification_w : type_of% (data_id_tuple_for_notification_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_tuple_for_notification_refines src0 5#u16 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_tuple_from_wire_tag_w : type_of% (data_id_tuple_from_wire_tag_refines 1#u8 src0 5#u16 none srcU0 none canonSrc0 rfl) :=
  data_id_tuple_from_wire_tag_refines 1#u8 src0 5#u16 none srcU0 none canonSrc0 rfl

theorem data_id_tuple_materialize_w : type_of% (data_id_tuple_materialize_refines tuple0) :=
  data_id_tuple_materialize_refines tuple0

theorem data_id_tuple_bytes_as_bytes_w : type_of% (data_id_tuple_bytes_as_bytes_refines tupleBytes0) :=
  data_id_tuple_bytes_as_bytes_refines tupleBytes0

theorem data_id_tuple_derive_id_w : type_of% (data_id_tuple_derive_id_refines tuple0) :=
  data_id_tuple_derive_id_refines tuple0

theorem replay_route_clone_w : type_of% (replay_route_clone_refines replay.ReplayRoute.Request) :=
  replay_route_clone_refines replay.ReplayRoute.Request

theorem replay_route_frame_kind_w : type_of% (replay_route_frame_kind_refines replay.ReplayRoute.Request) :=
  replay_route_frame_kind_refines replay.ReplayRoute.Request

theorem replay_refusal_clone_w : type_of% (replay_refusal_clone_refines replay.ReplayRefusal.Stale) :=
  replay_refusal_clone_refines replay.ReplayRefusal.Stale

theorem replay_refusal_refusal_kind_w : type_of% (replay_refusal_refusal_kind_refines replay.ReplayRefusal.Stale) :=
  replay_refusal_refusal_kind_refines replay.ReplayRefusal.Stale

theorem replay_delivery_clone_w : type_of% (replay_delivery_clone_refines del0) :=
  replay_delivery_clone_refines del0

theorem slot_expectation_clone_w : type_of% (slot_expectation_clone_refines slot0) :=
  slot_expectation_clone_refines slot0

theorem admitted_frame_clone_w : type_of% (admitted_frame_clone_refines adm0) :=
  admitted_frame_clone_refines adm0

theorem admitted_frame_verified_w : type_of% (admitted_frame_verified_refines adm0) :=
  admitted_frame_verified_refines adm0

theorem admitted_frame_payload_w : type_of% (admitted_frame_payload_refines adm0) :=
  admitted_frame_payload_refines adm0

theorem admitted_frame_delivery_w : type_of% (admitted_frame_delivery_refines adm0) :=
  admitted_frame_delivery_refines adm0

theorem admit_error_clone_w : type_of% (admit_error_clone_refines (replay.AdmitError.Frame .Corrupt)) :=
  admit_error_clone_refines (replay.AdmitError.Frame .Corrupt)

theorem replay_window_start_w : type_of% (replay_window_start_refines ctr0) :=
  replay_window_start_refines ctr0

theorem replay_window_floor_w : type_of% (replay_window_floor_refines win0) :=
  replay_window_floor_refines win0

theorem replay_window_high_w : type_of% (replay_window_high_refines win0) :=
  replay_window_high_refines win0

theorem replay_window_seen_mask_w : type_of% (replay_window_seen_mask_refines win0) :=
  replay_window_seen_mask_refines win0

theorem replay_window_is_seen_w : type_of% (replay_window_is_seen_refines win0 5#u64) :=
  replay_window_is_seen_refines win0 5#u64

theorem replay_window_evicted_w : type_of% (replay_window_evicted_refines win0 5#u64) :=
  replay_window_evicted_refines win0 5#u64

theorem replay_window_judge_w : type_of% (replay_window_judge_refines win0 replay.ReplayRoute.Request ctr0) :=
  replay_window_judge_refines win0 replay.ReplayRoute.Request ctr0

theorem replay_window_admit_w : type_of% (replay_window_admit_refines win0 slot0 bytes4) :=
  replay_window_admit_refines win0 slot0 bytes4

theorem replay_window_is_missing_w : type_of% (replay_window_is_missing_refines win0 ctr0) :=
  replay_window_is_missing_refines win0 ctr0

theorem replay_window_pending_holes_w : type_of% (replay_window_pending_holes_refines win0) :=
  replay_window_pending_holes_refines win0

theorem replay_window_apply_history_w : type_of% (replay_window_apply_history_refines win0 replay.ReplayRoute.Request hist0) :=
  replay_window_apply_history_refines win0 replay.ReplayRoute.Request hist0

theorem frame_kind_clone_w : type_of% (frame_kind_clone_refines profile1.FrameKind.Topic) :=
  frame_kind_clone_refines profile1.FrameKind.Topic

theorem frame_kind_header_size_w : type_of% (frame_kind_header_size_refines profile1.FrameKind.Topic) :=
  frame_kind_header_size_refines profile1.FrameKind.Topic

theorem frame_kind_crc_offset_w : type_of% (frame_kind_crc_offset_refines profile1.FrameKind.Topic) :=
  frame_kind_crc_offset_refines profile1.FrameKind.Topic

theorem origin_kind_clone_w : type_of% (origin_kind_clone_refines profile1.OriginKind.Request) :=
  origin_kind_clone_refines profile1.OriginKind.Request

theorem origin_kind_frame_kind_w : type_of% (origin_kind_frame_kind_refines profile1.OriginKind.Request) :=
  origin_kind_frame_kind_refines profile1.OriginKind.Request

theorem e2e_error_clone_w : type_of% (e2e_error_clone_refines profile1.E2eError.Corrupt) :=
  e2e_error_clone_refines profile1.E2eError.Corrupt

theorem protected_header_clone_w : type_of% (protected_header_clone_refines hdr0) :=
  protected_header_clone_refines hdr0

theorem protected_header_frame_kind_w : type_of% (protected_header_frame_kind_refines hdr0) :=
  protected_header_frame_kind_refines hdr0

theorem protected_header_byte_len_w : type_of% (protected_header_byte_len_refines hdr0) :=
  protected_header_byte_len_refines hdr0

theorem protected_header_as_bytes_w : type_of% (protected_header_as_bytes_refines hdr0) :=
  protected_header_as_bytes_refines hdr0

theorem protected_header_data_id_w : type_of% (protected_header_data_id_refines hdr0) :=
  protected_header_data_id_refines hdr0

theorem protected_header_declared_extent_w : type_of% (protected_header_declared_extent_refines hdr0) :=
  protected_header_declared_extent_refines hdr0

theorem protected_header_stored_crc_w : type_of% (protected_header_stored_crc_refines hdr0) :=
  protected_header_stored_crc_refines hdr0

theorem protected_header_stamp_w : type_of% (protected_header_stamp_refines hdr0) :=
  protected_header_stamp_refines hdr0

theorem verified_payload_clone_w : type_of% (verified_payload_clone_refines ver0) :=
  verified_payload_clone_refines ver0

theorem verified_payload_payload_w : type_of% (verified_payload_payload_refines ver0) :=
  verified_payload_payload_refines ver0

theorem verified_payload_frame_kind_w : type_of% (verified_payload_frame_kind_refines ver0) :=
  verified_payload_frame_kind_refines ver0

theorem verified_payload_data_id_w : type_of% (verified_payload_data_id_refines ver0) :=
  verified_payload_data_id_refines ver0

theorem verified_payload_stamp_w : type_of% (verified_payload_stamp_refines ver0) :=
  verified_payload_stamp_refines ver0

theorem verified_payload_reply_outcome_w : type_of% (verified_payload_reply_outcome_refines ver0) :=
  verified_payload_reply_outcome_refines ver0

theorem verified_payload_check_echo_w : type_of% (verified_payload_check_echo_refines ver0 exp0) :=
  verified_payload_check_echo_refines ver0 exp0

theorem covered_frame_clone_w : type_of% (covered_frame_clone_refines cov0) :=
  covered_frame_clone_refines cov0

theorem e2e_profile1_stored_crc_w : type_of% (e2e_profile1_stored_crc_refines profile1.FrameKind.Topic bytes4) :=
  e2e_profile1_stored_crc_refines profile1.FrameKind.Topic bytes4

theorem e2e_profile1_extract_stamp_w : type_of% (e2e_profile1_extract_stamp_refines bytes4) :=
  e2e_profile1_extract_stamp_refines bytes4

theorem e2e_profile1_check_integrity_w : type_of% (e2e_profile1_check_integrity_refines profile1.FrameKind.Topic cov0) :=
  e2e_profile1_check_integrity_refines profile1.FrameKind.Topic cov0

theorem e2e_profile1_classify_id_w : type_of% (e2e_profile1_classify_id_refines id0 declared0 id0) :=
  e2e_profile1_classify_id_refines id0 declared0 id0

theorem e2e_profile1_verify_serialized_w : type_of% (e2e_profile1_verify_serialized_refines profile1.FrameKind.Topic id0 declared0 bytes4) :=
  e2e_profile1_verify_serialized_refines profile1.FrameKind.Topic id0 declared0 bytes4

theorem e2e_profile1_protect_origin_w : type_of% (e2e_profile1_protect_origin_refines profile1.OriginKind.Request id0 stamp0 bytes4) :=
  e2e_profile1_protect_origin_refines profile1.OriginKind.Request id0 stamp0 bytes4

theorem e2e_profile1_protect_reply_w : type_of% (e2e_profile1_protect_reply_refines rep0 bytes4) :=
  e2e_profile1_protect_reply_refines rep0 bytes4

theorem e2e_error_to_status_code_w :
    type_of% (e2e_error_to_status_code_refines profile1.E2eError.Corrupt) :=
  e2e_error_to_status_code_refines profile1.E2eError.Corrupt

theorem e2e_profile1_clone_w : type_of% (e2e_profile1_clone_refines ()) :=
  e2e_profile1_clone_refines ()

theorem covered_span_clone_w : type_of% (covered_span_clone_refines span0) :=
  covered_span_clone_refines span0

theorem verified_spans_clone_w : type_of% (verified_spans_clone_refines verSpans0) :=
  verified_spans_clone_refines verSpans0

theorem verified_spans_frame_kind_w : type_of% (verified_spans_frame_kind_refines verSpans0) :=
  verified_spans_frame_kind_refines verSpans0

theorem verified_spans_data_id_w : type_of% (verified_spans_data_id_refines verSpans0) :=
  verified_spans_data_id_refines verSpans0

theorem verified_spans_stamp_w : type_of% (verified_spans_stamp_refines verSpans0) :=
  verified_spans_stamp_refines verSpans0

theorem verified_spans_reply_outcome_w : type_of% (verified_spans_reply_outcome_refines verSpans0) :=
  verified_spans_reply_outcome_refines verSpans0

theorem verified_spans_check_echo_w : type_of% (verified_spans_check_echo_refines verSpans0 exp0) :=
  verified_spans_check_echo_refines verSpans0 exp0

theorem verified_spans_span_count_w : type_of% (verified_spans_span_count_refines verSpans0) :=
  verified_spans_span_count_refines verSpans0

theorem verified_spans_span_w : type_of% (verified_spans_span_refines verSpans0 0#usize) :=
  verified_spans_span_refines verSpans0 0#usize

theorem e2e_profile1_check_integrity_spans_w :
    type_of% (e2e_profile1_check_integrity_spans_refines profile1.FrameKind.Topic bytes4 spans0) :=
  e2e_profile1_check_integrity_spans_refines profile1.FrameKind.Topic bytes4 spans0

theorem e2e_profile1_verify_spans_w :
    type_of% (e2e_profile1_verify_spans_refines profile1.FrameKind.Topic id0 declared0 bytes4 spans0) :=
  e2e_profile1_verify_spans_refines profile1.FrameKind.Topic id0 declared0 bytes4 spans0

theorem e2e_profile1_protect_origin_spans_w :
    type_of% (e2e_profile1_protect_origin_spans_refines profile1.OriginKind.Request id0 stamp0 bytes4 spans0) :=
  e2e_profile1_protect_origin_spans_refines profile1.OriginKind.Request id0 stamp0 bytes4 spans0

theorem e2e_profile1_protect_reply_spans_w :
    type_of% (e2e_profile1_protect_reply_spans_refines rep0 bytes4 spans0) :=
  e2e_profile1_protect_reply_spans_refines rep0 bytes4 spans0

theorem envelope_mode_clone_w : type_of% (envelope_mode_clone_refines envMode0) :=
  envelope_mode_clone_refines envMode0

theorem e2e_envelope_clone_w : type_of% (e2e_envelope_clone_refines env0) :=
  e2e_envelope_clone_refines env0

theorem e2e_envelope_origin_w :
    type_of% (e2e_envelope_origin_refines profile1.OriginKind.Topic id0 declared0 stamp0) :=
  e2e_envelope_origin_refines profile1.OriginKind.Topic id0 declared0 stamp0

theorem e2e_envelope_reply_w : type_of% (e2e_envelope_reply_refines rep0 declared0) :=
  e2e_envelope_reply_refines rep0 declared0

theorem e2e_envelope_mode_w : type_of% (e2e_envelope_mode_refines env0) :=
  e2e_envelope_mode_refines env0

theorem e2e_envelope_declared_w : type_of% (e2e_envelope_declared_refines env0) :=
  e2e_envelope_declared_refines env0

theorem e2e_envelope_frame_kind_w : type_of% (e2e_envelope_frame_kind_refines env0) :=
  e2e_envelope_frame_kind_refines env0

theorem e2e_envelope_expected_id_w : type_of% (e2e_envelope_expected_id_refines env0) :=
  e2e_envelope_expected_id_refines env0

theorem e2e_envelope_wire_header_len_w :
    type_of% (e2e_envelope_wire_header_len_refines env0) :=
  e2e_envelope_wire_header_len_refines env0

theorem e2e_envelope_wire_trailer_len_w :
    type_of% (e2e_envelope_wire_trailer_len_refines env0) :=
  e2e_envelope_wire_trailer_len_refines env0

theorem e2e_envelope_wire_seal_w :
    type_of% (e2e_envelope_wire_seal_refines env0 hdr32 bytes4 empty0) :=
  e2e_envelope_wire_seal_refines env0 hdr32 bytes4 empty0

theorem e2e_envelope_wire_verify_w :
    type_of% (e2e_envelope_wire_verify_refines env0 bytes4) :=
  e2e_envelope_wire_verify_refines env0 bytes4

end UpWireE2eCore.Witness
