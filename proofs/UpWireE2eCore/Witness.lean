-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCoreAllProofs

/-!
# Non-vacuity witnesses (A01)

Every A01 obligation (`verification/obligations.json`) is applied to concrete extracted values.
Each witness's proof term is the obligation applied to those arguments; the two `CanonOf` premises
(`"veh"` endpoints) are proved by `decide`, so every premise is inhabited and no obligation is
vacuous. `check-proofs` checks the shape of each witness in its kernel sweep.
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
/-- A replay history: one in-order, one late and one duplicate counter. -/
def hist0 : Slice U64 := Slice.from [13#u64, 11#u64, 12#u64] (by scalar_tac)
/-- The all-ones initial CRC-64/XZ register. -/
def crc0 : checksum.Crc64Xz := { register := 18446744073709551615#u64 }
/-- `"1234"` sealed around `"56789"` with the CRC-64/XZ check value `0x995dc9bbdf1939fa`. -/
def block0 : checksum.Crc64Block :=
  { header := bytes4, tag := 11051210869376104954#u64, payload := bytes5 }
/-- A publish source: authority `"veh"`, type `0x1234`, instance 1, major 2, topic `0x8001`. -/
def src0 : data_id.CanonicalEndpoint :=
  { authority := veh, type_id := 4660#u64, instance_id := 1#u64, major_version := 2#u64,
    resource_id := 32769#u64 }
/-- The spec view of `src0`. -/
def srcU0 : E2E.Canonical :=
  { authority := "veh", typeId := 4660, instanceId := 1, major := 2, resource := 32769 }
/-- An RPC sink: method `7`. -/
def sink0 : data_id.CanonicalEndpoint :=
  { authority := veh, type_id := 4660#u64, instance_id := 1#u64, major_version := 2#u64,
    resource_id := 7#u64 }
/-- The spec view of `sink0`. -/
def sinkU0 : E2E.Canonical :=
  { authority := "veh", typeId := 4660, instanceId := 1, major := 2, resource := 7 }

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
/-- A wire-valid stamp. -/
def stamp0 : replay.SequenceStamp := { counter := 42#u64, incarnation := 7#u128 }
/-- A window at floor 10, high 12, with counters 12 and 10 seen. -/
def win0 : replay.ReplayWindow := { epoch_floor := 10#u64, high_water := 12#u64, arrival_mask := 5#u64 }
/-- A delivery decision over `win0`. -/
def dec0 : replay.ReplayDecision := { window := win0, refusal := none, lost := 0#u64, gap := false }
/-- A zeroed topic header. -/
def hdr0 : profile1.ProtectedHeader := { raw_octets := Array.repeat 48#usize 0#u8, header_kind := .Topic }
/-- A reply expectation for `id0` and `stamp0` with outer status OK. -/
def exp0 : profile1.ReplyExpectation := { client_id := id0, sent_stamp := stamp0, outer_commstatus := 0#i32 }
/-- A successful reply descriptor. -/
def rep0 : profile1.ReplyDescriptor :=
  { server_id := id0, client_id := id0, sent_stamp := stamp0, result_code := 0#u8,
    status_code := 0#u16, refusal_code := 0#u8 }

theorem crc64xz_clone_w : type_of% (crc64xz_clone_anchored crc0) :=
  crc64xz_clone_anchored crc0

theorem crc64xz_initial_w : type_of% (crc64xz_initial_anchored) :=
  crc64xz_initial_anchored

theorem crc64xz_step_bit_w : type_of% (crc64xz_step_bit_refines 5#u64) :=
  crc64xz_step_bit_refines 5#u64

theorem crc64xz_feed_byte_w : type_of% (crc64xz_feed_byte_refines 5#u64 1#u8) :=
  crc64xz_feed_byte_refines 5#u64 1#u8

theorem crc64xz_update_w : type_of% (crc64xz_update_refines crc0 bytes4) :=
  crc64xz_update_refines crc0 bytes4

theorem crc64xz_finalize_w : type_of% (crc64xz_finalize_anchored crc0) :=
  crc64xz_finalize_anchored crc0

theorem crc64xz_compute_w : type_of% (crc64xz_compute_refines bytes4) :=
  crc64xz_compute_refines bytes4

theorem crc64xz_compute_pair_w : type_of% (crc64xz_compute_pair_refines bytes4 bytes4) :=
  crc64xz_compute_pair_refines bytes4 bytes4

theorem crc64xz_single_octet_fault_w : type_of% (crc64xz_single_octet_fault_refines bytes4 bytes4) :=
  crc64xz_single_octet_fault_refines bytes4 bytes4

theorem crc64block_clone_w : type_of% (crc64block_clone_anchored block0) :=
  crc64block_clone_anchored block0

theorem crc64block_seal_w : type_of% (crc64block_seal_refines bytes4 bytes4) :=
  crc64block_seal_refines bytes4 bytes4

theorem crc64block_verify_w : type_of% (crc64block_verify_refines block0) :=
  crc64block_verify_refines block0

theorem crc64block_covered_w : type_of% (crc64block_covered_refines block0) :=
  crc64block_covered_refines block0

theorem crc64block_serialize_w : type_of% (crc64block_serialize_refines block0) :=
  crc64block_serialize_refines block0

theorem sha256_w : type_of% (sha256_refines bytes4) :=
  sha256_refines bytes4

theorem canonical_endpoint_clone_w : type_of% (canonical_endpoint_clone_anchored src0) :=
  canonical_endpoint_clone_anchored src0

theorem canonical_endpoint_encode_bytes_w : type_of% (canonical_endpoint_encode_bytes_refines src0 srcU0 canonSrc0) :=
  canonical_endpoint_encode_bytes_refines src0 srcU0 canonSrc0

theorem encoded_endpoint_clone_w : type_of% (encoded_endpoint_clone_anchored enc0) :=
  encoded_endpoint_clone_anchored enc0

theorem encoded_endpoint_authority_len_w : type_of% (encoded_endpoint_authority_len_anchored enc0) :=
  encoded_endpoint_authority_len_anchored enc0

theorem encoded_endpoint_authority_bytes_w : type_of% (encoded_endpoint_authority_bytes_anchored enc0) :=
  encoded_endpoint_authority_bytes_anchored enc0

theorem encoded_endpoint_field_octets_w : type_of% (encoded_endpoint_field_octets_anchored enc0) :=
  encoded_endpoint_field_octets_anchored enc0

theorem data_id_clone_w : type_of% (data_id_clone_anchored id0) :=
  data_id_clone_anchored id0

theorem data_id_new_w : type_of% (data_id_new_anchored 7#u32) :=
  data_id_new_anchored 7#u32

theorem data_id_from_digest_w : type_of% (data_id_from_digest_refines digest0) :=
  data_id_from_digest_refines digest0

theorem data_id_to_big_endian_w : type_of% (data_id_to_big_endian_refines id0) :=
  data_id_to_big_endian_refines id0

theorem data_id_derive_publish_w : type_of% (data_id_derive_publish_refines src0 5#u64 srcU0 canonSrc0) :=
  data_id_derive_publish_refines src0 5#u64 srcU0 canonSrc0

theorem data_id_derive_request_w : type_of% (data_id_derive_request_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_derive_request_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_derive_response_w : type_of% (data_id_derive_response_refines src0 5#u64 srcU0 canonSrc0) :=
  data_id_derive_response_refines src0 5#u64 srcU0 canonSrc0

theorem data_id_derive_notification_w : type_of% (data_id_derive_notification_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_derive_notification_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_derive_from_wire_tag_w : type_of% (data_id_derive_from_wire_tag_refines 1#u8 src0 5#u64 none srcU0 none canonSrc0 rfl) :=
  data_id_derive_from_wire_tag_refines 1#u8 src0 5#u64 none srcU0 none canonSrc0 rfl

theorem data_id_tuple_clone_w : type_of% (data_id_tuple_clone_anchored tuple0) :=
  data_id_tuple_clone_anchored tuple0

theorem data_id_tuple_kind_tag_w : type_of% (data_id_tuple_kind_tag_anchored tuple0) :=
  data_id_tuple_kind_tag_anchored tuple0

theorem data_id_tuple_sender_w : type_of% (data_id_tuple_sender_anchored tuple0) :=
  data_id_tuple_sender_anchored tuple0

theorem data_id_tuple_route_octets_w : type_of% (data_id_tuple_route_octets_anchored tuple0) :=
  data_id_tuple_route_octets_anchored tuple0

theorem data_id_tuple_sink_w : type_of% (data_id_tuple_sink_anchored tuple0) :=
  data_id_tuple_sink_anchored tuple0

theorem data_id_tuple_is_topic_resource_w : type_of% (data_id_tuple_is_topic_resource_anchored 5#u64) :=
  data_id_tuple_is_topic_resource_anchored 5#u64

theorem data_id_tuple_is_method_resource_w : type_of% (data_id_tuple_is_method_resource_anchored 5#u64) :=
  data_id_tuple_is_method_resource_anchored 5#u64

theorem data_id_tuple_is_valid_wire_resource_domain_w : type_of% (data_id_tuple_is_valid_wire_resource_domain_refines 1#u8 5#u64 5#u64 none none rfl) :=
  data_id_tuple_is_valid_wire_resource_domain_refines 1#u8 5#u64 5#u64 none none rfl

theorem data_id_tuple_for_publish_w : type_of% (data_id_tuple_for_publish_refines src0 5#u64 srcU0 canonSrc0) :=
  data_id_tuple_for_publish_refines src0 5#u64 srcU0 canonSrc0

theorem data_id_tuple_for_request_w : type_of% (data_id_tuple_for_request_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_tuple_for_request_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_tuple_for_response_w : type_of% (data_id_tuple_for_response_refines src0 5#u64 srcU0 canonSrc0) :=
  data_id_tuple_for_response_refines src0 5#u64 srcU0 canonSrc0

theorem data_id_tuple_for_notification_w : type_of% (data_id_tuple_for_notification_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0) :=
  data_id_tuple_for_notification_refines src0 5#u64 sink0 srcU0 sinkU0 canonSrc0 canonSink0

theorem data_id_tuple_from_wire_tag_w : type_of% (data_id_tuple_from_wire_tag_refines 1#u8 src0 5#u64 none srcU0 none canonSrc0 rfl) :=
  data_id_tuple_from_wire_tag_refines 1#u8 src0 5#u64 none srcU0 none canonSrc0 rfl

theorem data_id_tuple_materialize_w : type_of% (data_id_tuple_materialize_refines tuple0) :=
  data_id_tuple_materialize_refines tuple0

theorem data_id_tuple_derive_id_w : type_of% (data_id_tuple_derive_id_refines tuple0) :=
  data_id_tuple_derive_id_refines tuple0

theorem replay_route_clone_w : type_of% (replay_route_clone_anchored replay.ReplayRoute.Request) :=
  replay_route_clone_anchored replay.ReplayRoute.Request

theorem replay_refusal_clone_w : type_of% (replay_refusal_clone_anchored replay.ReplayRefusal.Stale) :=
  replay_refusal_clone_anchored replay.ReplayRefusal.Stale

theorem replay_refusal_wire_code_w : type_of% (replay_refusal_wire_code_refines replay.ReplayRefusal.Stale) :=
  replay_refusal_wire_code_refines replay.ReplayRefusal.Stale

theorem sequence_stamp_clone_w : type_of% (sequence_stamp_clone_anchored stamp0) :=
  sequence_stamp_clone_anchored stamp0

theorem sequence_stamp_new_w : type_of% (sequence_stamp_new_refines 5#u64 9#u128) :=
  sequence_stamp_new_refines 5#u64 9#u128

theorem sequence_stamp_is_wire_valid_w : type_of% (sequence_stamp_is_wire_valid_anchored stamp0) :=
  sequence_stamp_is_wire_valid_anchored stamp0

theorem sequence_stamp_from_parts_w : type_of% (sequence_stamp_from_parts_refines 5#u64 5#u64 7#u32) :=
  sequence_stamp_from_parts_refines 5#u64 5#u64 7#u32

theorem replay_window_clone_w : type_of% (replay_window_clone_anchored win0) :=
  replay_window_clone_anchored win0

theorem replay_window_start_w : type_of% (replay_window_start_refines 5#u64) :=
  replay_window_start_refines 5#u64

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

theorem replay_window_judge_w : type_of% (replay_window_judge_refines win0 replay.ReplayRoute.Request 5#u64) :=
  replay_window_judge_refines win0 replay.ReplayRoute.Request 5#u64

theorem replay_window_is_missing_w : type_of% (replay_window_is_missing_refines win0 5#u64) :=
  replay_window_is_missing_refines win0 5#u64

theorem replay_window_pending_holes_w : type_of% (replay_window_pending_holes_refines win0) :=
  replay_window_pending_holes_refines win0

theorem replay_window_apply_history_w : type_of% (replay_window_apply_history_refines win0 replay.ReplayRoute.Request hist0) :=
  replay_window_apply_history_refines win0 replay.ReplayRoute.Request hist0

theorem replay_decision_clone_w : type_of% (replay_decision_clone_anchored dec0) :=
  replay_decision_clone_anchored dec0

theorem frame_kind_clone_w : type_of% (frame_kind_clone_anchored profile1.FrameKind.Topic) :=
  frame_kind_clone_anchored profile1.FrameKind.Topic

theorem frame_kind_header_size_w : type_of% (frame_kind_header_size_refines profile1.FrameKind.Topic) :=
  frame_kind_header_size_refines profile1.FrameKind.Topic

theorem frame_kind_crc_offset_w : type_of% (frame_kind_crc_offset_refines profile1.FrameKind.Topic) :=
  frame_kind_crc_offset_refines profile1.FrameKind.Topic

theorem e2e_error_clone_w : type_of% (e2e_error_clone_anchored profile1.E2eError.Corrupt) :=
  e2e_error_clone_anchored profile1.E2eError.Corrupt

theorem protected_header_clone_w : type_of% (protected_header_clone_anchored hdr0) :=
  protected_header_clone_anchored hdr0

theorem protected_header_frame_kind_w : type_of% (protected_header_frame_kind_anchored hdr0) :=
  protected_header_frame_kind_anchored hdr0

theorem protected_header_byte_len_w : type_of% (protected_header_byte_len_refines hdr0) :=
  protected_header_byte_len_refines hdr0

theorem protected_header_as_bytes_w : type_of% (protected_header_as_bytes_refines hdr0) :=
  protected_header_as_bytes_refines hdr0

theorem protected_header_data_id_w : type_of% (protected_header_data_id_refines hdr0) :=
  protected_header_data_id_refines hdr0

theorem protected_header_declared_extent_w : type_of% (protected_header_declared_extent_refines hdr0) :=
  protected_header_declared_extent_refines hdr0

theorem protected_header_stamp_w : type_of% (protected_header_stamp_refines hdr0) :=
  protected_header_stamp_refines hdr0

theorem protected_header_stored_crc_w : type_of% (protected_header_stored_crc_refines hdr0) :=
  protected_header_stored_crc_refines hdr0

theorem reply_expectation_clone_w : type_of% (reply_expectation_clone_anchored exp0) :=
  reply_expectation_clone_anchored exp0

theorem reply_descriptor_clone_w : type_of% (reply_descriptor_clone_anchored rep0) :=
  reply_descriptor_clone_anchored rep0

theorem e2e_profile1_stored_crc_w : type_of% (e2e_profile1_stored_crc_refines profile1.FrameKind.Topic bytes4) :=
  e2e_profile1_stored_crc_refines profile1.FrameKind.Topic bytes4

theorem e2e_profile1_extract_stamp_w : type_of% (e2e_profile1_extract_stamp_refines bytes4) :=
  e2e_profile1_extract_stamp_refines bytes4

theorem e2e_profile1_is_valid_response_tuple_w : type_of% (e2e_profile1_is_valid_response_tuple_refines 9#u128 9#u128 9#u128) :=
  e2e_profile1_is_valid_response_tuple_refines 9#u128 9#u128 9#u128

theorem e2e_profile1_check_response_fields_w : type_of% (e2e_profile1_check_response_fields_refines 1#u8 0#u16 1#u8) :=
  e2e_profile1_check_response_fields_refines 1#u8 0#u16 1#u8

theorem e2e_profile1_check_method_fields_w : type_of% (e2e_profile1_check_method_fields_refines profile1.FrameKind.Topic bytes4) :=
  e2e_profile1_check_method_fields_refines profile1.FrameKind.Topic bytes4

theorem e2e_profile1_check_integrity_w : type_of% (e2e_profile1_check_integrity_refines profile1.FrameKind.Topic bytes4 bytes4 true) :=
  e2e_profile1_check_integrity_refines profile1.FrameKind.Topic bytes4 bytes4 true

theorem e2e_profile1_classify_id_w : type_of% (e2e_profile1_classify_id_refines id0 declared0 id0) :=
  e2e_profile1_classify_id_refines id0 declared0 id0

theorem e2e_profile1_verify_serialized_w : type_of% (e2e_profile1_verify_serialized_refines profile1.FrameKind.Topic id0 declared0 bytes4) :=
  e2e_profile1_verify_serialized_refines profile1.FrameKind.Topic id0 declared0 bytes4

theorem e2e_profile1_echoes_request_w : type_of% (e2e_profile1_echoes_request_refines exp0 bytes4) :=
  e2e_profile1_echoes_request_refines exp0 bytes4

theorem e2e_profile1_protect_origin_w : type_of% (e2e_profile1_protect_origin_refines id0 5#u64 5#u64 7#u32 true bytes4) :=
  e2e_profile1_protect_origin_refines id0 5#u64 5#u64 7#u32 true bytes4

theorem e2e_profile1_protect_reply_w : type_of% (e2e_profile1_protect_reply_refines rep0 bytes4) :=
  e2e_profile1_protect_reply_refines rep0 bytes4

end UpWireE2eCore.Witness
