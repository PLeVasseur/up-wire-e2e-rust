-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Common
import UpWireE2eCore.Checksum
import UpWireE2eCore.Replay
import UpWireE2eCore.Sha256
import UpWireE2eCore.DataId
import UpWireE2eCore.Profile1

/-!
# R2b headline theorems (`UpWireE2eCore.Headline`)

Moved unchanged from R2b's `UpWireE2eCoreAllProofs.lean` (only the `-impl-namespace` function
names differ); the release root `UpWireE2eCoreAllProofs` now imports this module and
`UpWireE2eCore.Anchors`.

Every public function (73) and derived `Clone::clone` method (17) in crate
`up-wire-e2e` (90 public operations total) returns `ok r` in Aeneas without
panicking and satisfies its complete specification against frozen Commit 9
(`UPProtocol.Spec.{Prelude,Safety.Checksum,Wires.{Profile,Identity,Window}}`).

Receive-side verification (`classify_id_refines`, `verify_serialized_refines`)
and send-side validation (`check_response_fields_refines`, `protect_reply_refines`)
prove exact error-branch bijections (ruling out false rejections on spec-accepted
inputs). `CanonicalEndpoint` refinements include unconditional byte-level rejection
lemmas for non-ASCII and overlong authorities outside `CanonOf`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires
open UpWireE2eCore

namespace UpWireE2eCore.Headline

/-! ## `checksum` (13 public functions + 2 `Clone::clone` = 15) -/

theorem crc64xz_clone_refines (x : checksum.Crc64Xz) :
    ∃ r, checksum.Crc64Xz.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem crc64xz_initial_refines :
    ∃ c, checksum.Crc64Xz.impl.initial = ok c ∧ c.register.bv = 0xffffffffffffffff#64 :=
  ok_of_spec crc_initial_spec

theorem crc64xz_step_bit_refines (x : U64) :
    ∃ y, checksum.Crc64Xz.impl.step_bit x = ok y ∧
      y.bv = E2E.bitStep x.bv ∧ UInt64.ofBitVec y.bv = Safety.crcBit (UInt64.ofBitVec x.bv) := by
  obtain ⟨y, hy, hbv⟩ := ok_of_spec (crc_step_bit_spec x)
  exact ⟨y, hy, hbv, by simp [Safety.crcBit, hbv]⟩

theorem crc64xz_feed_byte_refines (x : U64) (b : U8) :
    ∃ y, checksum.Crc64Xz.impl.feed_byte x b = ok y ∧
      y.bv = E2E.feed x.bv b.bv ∧
      UInt64.ofBitVec y.bv = Safety.crcByte (UInt64.ofBitVec x.bv) (UInt8.ofBitVec b.bv) := by
  obtain ⟨y, hy, hbv⟩ := ok_of_spec (crc_feed_byte_spec x b)
  exact ⟨y, hy, hbv, by simp [Safety.crcByte, hbv]⟩

theorem crc64xz_update_refines (c : checksum.Crc64Xz) (bs : Slice U8) :
    ∃ c', checksum.Crc64Xz.impl.update c bs = ok c' ∧
      c'.register.bv = (oct bs).foldl E2E.feed c.register.bv :=
  ok_of_spec (crc_update_spec c bs)

theorem crc64xz_finalize_refines (c : checksum.Crc64Xz) :
    ∃ r, checksum.Crc64Xz.impl.finalize c = ok r ∧ r.bv = c.register.bv ^^^ 0xffffffffffffffff#64 :=
  ok_of_spec (crc_finalize_spec c)

theorem crc64xz_compute_refines (bs : Slice U8) :
    ∃ r, checksum.Crc64Xz.impl.compute bs = ok r ∧
      r.bv = E2E.crc (oct bs) ∧ UInt64.ofBitVec r.bv = Safety.crc (absBytes bs) := by
  obtain ⟨r, hr, hbv⟩ := ok_of_spec (crc_compute_spec bs)
  exact ⟨r, hr, hbv, by simp [Safety.crc, absBytes_map_toBitVec, hbv]⟩

theorem crc64xz_compute_pair_refines (h t : Slice U8) :
    ∃ r, checksum.Crc64Xz.impl.compute_pair h t = ok r ∧ r.bv = E2E.crc (oct h ++ oct t) :=
  ok_of_spec (crc_compute_pair_spec h t)

theorem crc64xz_single_octet_fault_refines (a b : Slice U8) :
    ∃ v, checksum.Crc64Xz.impl.single_octet_fault a b = ok v ∧
      (v = true ↔ Safety.OctetFault (absBytes a) (absBytes b)) :=
  ok_of_spec (single_octet_fault_spec a b)

theorem crc64block_clone_refines (x : checksum.Crc64Block) :
    ∃ r, checksum.Crc64Block.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem crc64block_seal_refines (h p : Slice U8) :
    ∃ b, checksum.Crc64Block.impl.seal h p = ok b ∧
      absBlock b = Safety.sealBlock (absBytes h) (absBytes p) :=
  ok_of_spec (crc_block_seal_spec h p)

theorem crc64block_verify_refines (b : checksum.Crc64Block) :
    ∃ okb, checksum.Crc64Block.impl.verify b = ok okb ∧
      okb = decide (Safety.crc (Safety.covered (absBlock b)) = (absBlock b).tag) :=
  ok_of_spec (crc_block_verify_spec b)

theorem crc64block_covered_refines (b : checksum.Crc64Block) :
    ∃ segs, checksum.Crc64Block.impl.covered b = ok segs ∧
      absBytes segs.1 ++ absBytes segs.2 = Safety.covered (absBlock b) :=
  ok_of_spec (crc_block_covered_spec b)

theorem crc64block_serialize_refines (b : checksum.Crc64Block) :
    ∃ segs, checksum.Crc64Block.impl.serialize b = ok segs ∧
      (absBytes segs.1 ++ absBytesA segs.2.1 ++ absBytes segs.2.2).toArray =
        Safety.serialize (absBlock b) :=
  ok_of_spec (crc_block_serialize_spec b)

theorem sha256_refines (bs : Slice U8) :
    ∃ d, checksum.sha256 bs = ok d ∧ octA d = E2E.sha256 (oct bs) :=
  ok_of_spec (sha256_spec bs)

/-! ## `data_id` (26 public functions + 4 `Clone::clone` = 30) -/

theorem canonical_endpoint_clone_refines (x : data_id.CanonicalEndpoint) :
    ∃ r, data_id.CanonicalEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem canonical_endpoint_encode_bytes_refines (c : data_id.CanonicalEndpoint) (u : E2E.Canonical)
    (h : CanonOf c u) :
    ∃ r, data_id.CanonicalEndpoint.impl.encode_bytes c = ok r ∧
      r.map absEncoded = E2E.uriBytes u ∧
      (∀ x, r = some x → EncodedWF x) :=
  ok_of_spec (WP.spec_and (encode_bytes_spec c u h) (encode_bytes_wf c))

/-- Companion unconditional byte-level rejection outside the UTF-8 `CanonOf` domain. -/
theorem canonical_endpoint_encode_bytes_rejects_non_ascii (c : data_id.CanonicalEndpoint)
    (hbad : (oct c.authority).all (fun b => decide (b.toNat < 128)) = false) :
    data_id.CanonicalEndpoint.impl.encode_bytes c = ok none := by
  obtain ⟨r, hr, hnone⟩ := ok_of_spec (encode_bytes_rejects_non_ascii c hbad)
  rw [hr, hnone]

theorem encoded_endpoint_clone_refines (x : data_id.EncodedEndpoint) :
    ∃ r, data_id.EncodedEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem encoded_endpoint_authority_len_refines (x : data_id.EncodedEndpoint) :
    ∃ n, data_id.EncodedEndpoint.impl.authority_len x = ok n ∧ n = x.authority_octet_len :=
  ok_of_spec (encoded_endpoint_authority_len_spec x)

theorem encoded_endpoint_authority_bytes_refines (x : data_id.EncodedEndpoint) :
    ∃ s, data_id.EncodedEndpoint.impl.authority_bytes x = ok s ∧ s = x.authority_slice :=
  ok_of_spec (encoded_endpoint_authority_bytes_spec x)

theorem encoded_endpoint_field_octets_refines (x : data_id.EncodedEndpoint) :
    ∃ f, data_id.EncodedEndpoint.impl.field_octets x = ok f ∧ f = x.encoded_fields :=
  ok_of_spec (encoded_endpoint_field_octets_spec x)

theorem data_id_clone_refines (x : data_id.DataId) :
    ∃ r, data_id.DataId.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem data_id_new_refines (raw : U32) :
    ∃ d, data_id.DataId.impl.new raw = ok d ∧ d.raw = raw :=
  ok_of_spec (data_id_new_spec raw)

theorem data_id_from_digest_refines (digest : Array U8 32#usize) :
    ∃ d, data_id.DataId.impl.from_digest digest = ok d ∧
      d.raw.val = readBE ((octA digest).take 4) ∧
      d.raw.val = E2E.idPrefix (BitVec.ofNat 256 (readBE (octA digest))) :=
  ok_of_spec (data_id_from_digest_spec digest)

theorem data_id_to_big_endian_refines (d : data_id.DataId) :
    ∃ r, data_id.DataId.impl.to_big_endian d = ok r ∧ octA r = writeBE 4 d.raw.val :=
  ok_of_spec (data_id_to_big_endian_spec d)

theorem data_id_derive_publish_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : E2E.Canonical) (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_publish src route = ok r ∧
      r.map (fun d => d.raw.val) =
        (E2E.canonicalTuple .publish srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) :=
  ok_of_spec (data_id_derive_publish_spec src route srcU hs)

theorem data_id_derive_request_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_request src route sink = ok r ∧
      r.map (fun d => d.raw.val) =
        (E2E.canonicalTuple .request srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) :=
  ok_of_spec (data_id_derive_request_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_response_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : E2E.Canonical) (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_response src route = ok r ∧
      r.map (fun d => d.raw.val) =
        (E2E.canonicalTuple .response srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) :=
  ok_of_spec (data_id_derive_response_spec src route srcU hs)

theorem data_id_derive_notification_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_notification src route sink = ok r ∧
      r.map (fun d => d.raw.val) =
        (E2E.canonicalTuple .notification srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) :=
  ok_of_spec (data_id_derive_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U64) (sink : Option data_id.CanonicalEndpoint)
    (srcU : E2E.Canonical) (sinkU : Option E2E.Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_from_wire_tag tag src route sink = ok r ∧
      r.map (fun d => d.raw.val) =
        (E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) :=
  ok_of_spec (data_id_derive_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

theorem data_id_tuple_clone_refines (x : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem data_id_tuple_kind_tag_refines (t : data_id.DataIdTuple) :
    ∃ k, data_id.DataIdTuple.impl.kind_tag t = ok k ∧ k = t.kind_wire_tag :=
  ok_of_spec (data_id_tuple_kind_tag_spec t)

theorem data_id_tuple_sender_refines (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sender t = ok s ∧ s = t.source_endpoint :=
  ok_of_spec (data_id_tuple_sender_spec t)

theorem data_id_tuple_route_octets_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.route_octets t = ok r ∧ r = t.route_wire_octets :=
  ok_of_spec (data_id_tuple_route_octets_spec t)

theorem data_id_tuple_sink_refines (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sink t = ok s ∧ s = t.sink_endpoint :=
  ok_of_spec (data_id_tuple_sink_spec t)

theorem data_id_tuple_is_topic_resource_refines (r : U64) :
    ∃ b, data_id.DataIdTuple.impl.is_topic_resource r = ok b ∧
      b = decide (0x8000 ≤ r.val ∧ r.val < 0xffff) :=
  ok_of_spec (is_topic_resource_spec r)

theorem data_id_tuple_is_method_resource_refines (r : U64) :
    ∃ b, data_id.DataIdTuple.impl.is_method_resource r = ok b ∧
      b = decide (1 ≤ r.val ∧ r.val ≤ 0x7fff) :=
  ok_of_spec (is_method_resource_spec r)

theorem data_id_tuple_is_valid_wire_resource_domain_refines (tag : U8)
    (src route : U64) (sink_res : Option U64) (sinkU : Option E2E.Canonical)
    (hs : sinkU.map E2E.Canonical.resource = sink_res.map UScalar.val) :
    ∃ b, data_id.DataIdTuple.impl.is_valid_wire_resource_domain tag src route sink_res = ok b ∧
      b = E2E.resourceDomain (absWireTag tag) src.val route.val sinkU :=
  ok_of_spec (is_valid_wire_resource_domain_spec tag src route sink_res sinkU hs)

theorem data_id_tuple_for_publish_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : E2E.Canonical) (hs : CanonOf src srcU) :
    ∃ r, data_id.DataIdTuple.impl.for_publish src route = ok r ∧
      r.map absTuple = E2E.canonicalTuple .publish srcU route.val none ∧
      (∀ t, r = some t → TupleWF t) :=
  ok_of_spec (data_id_tuple_for_publish_spec src route srcU hs)

theorem data_id_tuple_for_request_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.for_request src route sink = ok r ∧
      r.map absTuple = E2E.canonicalTuple .request srcU route.val (some sinkU) ∧
      (∀ t, r = some t → TupleWF t) :=
  ok_of_spec (data_id_tuple_for_request_spec src route sink srcU sinkU hs hk)

theorem data_id_tuple_for_response_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : E2E.Canonical) (hs : CanonOf src srcU) :
    ∃ r, data_id.DataIdTuple.impl.for_response src route = ok r ∧
      r.map absTuple = E2E.canonicalTuple .response srcU route.val none ∧
      (∀ t, r = some t → TupleWF t) :=
  ok_of_spec (data_id_tuple_for_response_spec src route srcU hs)

theorem data_id_tuple_for_notification_refines (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.for_notification src route sink = ok r ∧
      r.map absTuple = E2E.canonicalTuple .notification srcU route.val (some sinkU) ∧
      (∀ t, r = some t → TupleWF t) :=
  ok_of_spec (data_id_tuple_for_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_tuple_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U64) (sink : Option data_id.CanonicalEndpoint)
    (srcU : E2E.Canonical) (sinkU : Option E2E.Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.from_wire_tag tag src route sink = ok r ∧
      r.map absTuple = E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU ∧
      (∀ t, r = some t → TupleWF t) :=
  ok_of_spec (data_id_tuple_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

theorem data_id_tuple_materialize_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.materialize t = ok r ∧
      (TupleWF t → r.2.val = (absTuple t).length ∧
        octA r.1 = absTuple t ++ List.replicate (292 - (absTuple t).length) 0) :=
  ok_of_spec (data_id_tuple_materialize_total t)

theorem data_id_tuple_derive_id_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.derive_id t = ok r ∧
      (TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4)) :=
  ok_of_spec (data_id_tuple_derive_id_total t)

/-! ## `replay` (14 public functions + 5 `Clone::clone` = 19) -/

theorem replay_route_clone_refines (x : replay.ReplayRoute) :
    ∃ r, replay.ReplayRoute.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem replay_refusal_clone_refines (x : replay.ReplayRefusal) :
    ∃ r, replay.ReplayRefusal.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem replay_refusal_wire_code_refines (c : replay.ReplayRefusal) :
    ∃ r, replay.ReplayRefusal.impl.wire_code c = ok r ∧
      r.map UScalar.val = Replay.refusalKind (absRefusal c) :=
  ok_of_spec (refusal_wire_code_spec c)

theorem sequence_stamp_clone_refines (x : replay.SequenceStamp) :
    ∃ r, replay.SequenceStamp.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem sequence_stamp_new_refines (counter : U64) (incarnation : U128) :
    ∃ s, replay.SequenceStamp.impl.new counter incarnation = ok s ∧
      absStamp s = ⟨counter.val, incarnation.val⟩ :=
  ok_of_spec (sequence_stamp_new_spec counter incarnation)

theorem sequence_stamp_is_wire_valid_refines (s : replay.SequenceStamp) :
    ∃ b, replay.SequenceStamp.impl.is_wire_valid s = ok b ∧
      b = decide (s.counter.val < 2 ^ 48 ∧ s.incarnation.val < 2 ^ 80) :=
  ok_of_spec (sequence_stamp_is_wire_valid_spec s)

theorem sequence_stamp_from_parts_refines (counter start_millis : U64) (entropy : U32) :
    ∃ o, replay.SequenceStamp.impl.from_parts counter start_millis entropy = ok o ∧
      o.map absStamp =
        if counter.val < 2 ^ 48 ∧ start_millis.val < 2 ^ 48 then
          some ⟨counter.val, start_millis.val * 2 ^ 32 + entropy.val⟩
        else none :=
  ok_of_spec (sequence_stamp_from_parts_spec counter start_millis entropy)

theorem replay_window_clone_refines (x : replay.ReplayWindow) :
    ∃ r, replay.ReplayWindow.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem replay_window_start_refines (c : U64) :
    ∃ w, replay.ReplayWindow.impl.start c = ok w ∧ absWindow w = Replay.start c.val ∧ WindowWF w :=
  ok_of_spec (replay_start_spec c)

theorem replay_window_floor_refines (w : replay.ReplayWindow) :
    ∃ f, replay.ReplayWindow.impl.floor w = ok f ∧ f = w.epoch_floor ∧ f.val = (absWindow w).floor :=
  ok_of_spec (replay_floor_spec w)

theorem replay_window_high_refines (w : replay.ReplayWindow) :
    ∃ h, replay.ReplayWindow.impl.high w = ok h ∧ h = w.high_water ∧ h.val = (absWindow w).high :=
  ok_of_spec (replay_high_spec w)

theorem replay_window_seen_mask_refines (w : replay.ReplayWindow) :
    ∃ m, replay.ReplayWindow.impl.seen_mask w = ok m ∧
      m = w.arrival_mask ∧ ∀ i : Nat, i < 64 → m.val.testBit i = Replay.bit (absWindow w) i :=
  ok_of_spec (replay_seen_mask_spec w)

theorem replay_window_is_seen_refines (w : replay.ReplayWindow) (i : U64) :
    ∃ b, replay.ReplayWindow.impl.is_seen w i = ok b ∧ b = Replay.bit (absWindow w) i.val :=
  ok_of_spec (replay_is_seen_spec w i)

theorem replay_window_evicted_refines (w : replay.ReplayWindow) (d : U64) :
    ∃ r, replay.ReplayWindow.impl.evicted w d = ok r ∧
      r.val = Replay.evicted (absWindow w) d.val ∧ r.val ≤ 64 :=
  ok_of_spec (replay_evicted_spec w d)

theorem replay_window_judge_refines (w : replay.ReplayWindow) (route : replay.ReplayRoute) (c : U64) :
    ∃ d, replay.ReplayWindow.impl.judge w route c = ok d ∧
      absDecision d = Replay.judge (absRoute route) (absWindow w) c.val ∧
      w.high_water.val ≤ d.window.high_water.val ∧
      d.window.epoch_floor = w.epoch_floor :=
  ok_of_spec (replay_judge_spec w route c)

theorem replay_window_is_missing_refines (w : replay.ReplayWindow) (c : U64) :
    ∃ b, replay.ReplayWindow.impl.is_missing w c = ok b ∧
      b = decide (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val ∧
        w.high_water.val - c.val < 64 ∧ !Replay.bit (absWindow w) (w.high_water.val - c.val)) :=
  ok_of_spec (replay_is_missing_spec w c)

theorem replay_window_pending_holes_refines (w : replay.ReplayWindow) :
    ∃ n, replay.ReplayWindow.impl.pending_holes w = ok n ∧
      n.val = Replay.evicted (absWindow w) 64 :=
  ok_of_spec (replay_pending_holes_spec w)

theorem replay_window_apply_history_refines (w : replay.ReplayWindow)
    (route : replay.ReplayRoute) (xs : Slice U64) :
    ∃ w', replay.ReplayWindow.impl.apply_history w route xs = ok w' ∧
      absWindow w' = Replay.history (absRoute route) (absWindow w) (xs.val.map UScalar.val) ∧
      w.high_water.val ≤ w'.high_water.val ∧
      w'.epoch_floor = w.epoch_floor :=
  ok_of_spec (replay_apply_history_spec w route xs)

theorem replay_decision_clone_refines (x : replay.ReplayDecision) :
    ∃ r, replay.ReplayDecision.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

/-! ## `profile1` (20 public functions + 6 `Clone::clone` = 26) -/

theorem frame_kind_clone_refines (x : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem frame_kind_header_size_refines (k : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.impl.header_size k = ok r ∧ r.val = E2E.headerSize (absFrameKind k) :=
  ok_of_spec (frame_kind_header_size_spec k)

theorem frame_kind_crc_offset_refines (k : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.impl.crc_offset k = ok r ∧ r.val = E2E.headerSize (absFrameKind k) - 8 :=
  ok_of_spec (frame_kind_crc_offset_spec k)

theorem e2e_error_clone_refines (x : profile1.E2eError) :
    ∃ r, profile1.E2eError.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem protected_header_clone_refines (x : profile1.ProtectedHeader) :
    ∃ r, profile1.ProtectedHeader.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem protected_header_frame_kind_refines (h : profile1.ProtectedHeader) :
    ∃ k, profile1.ProtectedHeader.impl.frame_kind h = ok k ∧ k = h.header_kind :=
  ok_of_spec (protected_header_frame_kind_spec h)

theorem protected_header_byte_len_refines (h : profile1.ProtectedHeader) :
    ∃ n, profile1.ProtectedHeader.impl.byte_len h = ok n ∧
      n.val = E2E.headerSize (absFrameKind h.header_kind) :=
  ok_of_spec (protected_header_byte_len_spec h)

theorem protected_header_as_bytes_refines (h : profile1.ProtectedHeader) :
    ∃ s, profile1.ProtectedHeader.impl.as_bytes h = ok s ∧ oct s = absProtectedHeader h :=
  ok_of_spec (protected_header_as_bytes_spec h)

theorem protected_header_data_id_refines (h : profile1.ProtectedHeader) :
    ∃ d, profile1.ProtectedHeader.impl.data_id h = ok d ∧ d.raw.val = E2E.field (octA h.raw_octets) 0 4 :=
  ok_of_spec (protected_header_data_id_spec h)

theorem protected_header_declared_extent_refines (h : profile1.ProtectedHeader) :
    ∃ e, profile1.ProtectedHeader.impl.declared_extent h = ok e ∧ e.val = E2E.field (octA h.raw_octets) 4 4 :=
  ok_of_spec (protected_header_declared_extent_spec h)

theorem protected_header_stamp_refines (h : profile1.ProtectedHeader) :
    ∃ s, profile1.ProtectedHeader.impl.stamp h = ok s ∧ absStamp s = E2E.stamp (octA h.raw_octets) :=
  ok_of_spec (protected_header_stamp_spec h)

theorem protected_header_stored_crc_refines (h : profile1.ProtectedHeader) :
    ∃ c, profile1.ProtectedHeader.impl.stored_crc h = ok c ∧
      c.val = E2E.stored (absFrameKind h.header_kind) (octA h.raw_octets) :=
  ok_of_spec (protected_header_stored_crc_spec h)

theorem reply_expectation_clone_refines (x : profile1.ReplyExpectation) :
    ∃ r, profile1.ReplyExpectation.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem reply_descriptor_clone_refines (x : profile1.ReplyDescriptor) :
    ∃ r, profile1.ReplyDescriptor.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem e2e_profile1_clone_refines (x : profile1.E2eProfile1) :
    ∃ r, profile1.E2eProfile1.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem e2e_profile1_stored_crc_refines (k : profile1.FrameKind) (f : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.stored_crc k f = ok r ∧ r.val = E2E.stored (absFrameKind k) (oct f) :=
  ok_of_spec (stored_crc_spec k f)

theorem e2e_profile1_extract_stamp_refines (f : Slice U8) :
    ∃ s, profile1.E2eProfile1.impl.extract_stamp f = ok s ∧ absStamp s = E2E.stamp (oct f) :=
  ok_of_spec (extract_stamp_spec f)

theorem e2e_profile1_is_valid_response_tuple_refines (result status refusal : U128) :
    ∃ b, profile1.E2eProfile1.impl.is_valid_response_tuple result status refusal = ok b ∧
      b = E2E.responseTuple result.val status.val refusal.val :=
  ok_of_spec (is_valid_response_tuple_spec result status refusal)

theorem e2e_profile1_check_response_fields_refines (result : U8) (status : U16) (refusal : U8) :
    ∃ r, profile1.E2eProfile1.impl.check_response_fields result status refusal = ok r ∧
      match r with
      | .Ok () => E2E.checkResponseFields result.val status.val refusal.val = .ok ()
      | .Err e => ∃ se, absSendError? e = some se ∧
          E2E.checkResponseFields result.val status.val refusal.val = .error se :=
  ok_of_spec (check_response_fields_spec result status refusal)

theorem e2e_profile1_check_method_fields_refines (kind : profile1.FrameKind) (f : Slice U8) :
    ∃ b, profile1.E2eProfile1.impl.check_method_fields kind f = ok b ∧
      b = E2E.methodOK (absFrameKind kind) (oct f) :=
  ok_of_spec (check_method_fields_spec kind f)

theorem e2e_profile1_check_integrity_refines (k : profile1.FrameKind) (f payload : Slice U8) (row : Bool) :
    ∃ b, profile1.E2eProfile1.impl.check_integrity k f payload row = ok b ∧
      b = E2E.integrity (absFrameKind k) (oct f) (oct payload) row :=
  ok_of_spec (check_integrity_spec k f payload row)

theorem e2e_profile1_classify_id_refines (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (wire_id : data_id.DataId) :
    ∃ r, profile1.E2eProfile1.impl.classify_id expected declared wire_id = ok r ∧
      match r with
      | .Ok () => E2E.classifyID (absNumbers expected declared) wire_id.raw.val = none
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.classifyID (absNumbers expected declared) wire_id.raw.val = some fault :=
  ok_of_spec (classify_id_spec expected declared wire_id)

theorem e2e_profile1_verify_serialized_refines (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.verify_serialized k expected declared f = ok r ∧
      match r with
      | .Ok s =>
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = none ∧
          absStamp s = E2E.stamp (oct f)
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = some fault :=
  ok_of_spec (verify_serialized_spec k expected declared f)

theorem e2e_profile1_echoes_request_refines (expectation : profile1.ReplyExpectation) (f : Slice U8) :
    ∃ b, profile1.E2eProfile1.impl.echoes_request expectation f = ok b ∧
      b = E2E.echoes (absReplyExpectation expectation) (oct f) :=
  ok_of_spec (echoes_request_spec expectation f)

theorem e2e_profile1_protect_origin_refines (origin_id : data_id.DataId)
    (counter start_millis : U64) (entropy : U32) (is_request : Bool) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_origin origin_id counter start_millis entropy is_request payload = ok r ∧
      let hLen := if is_request then 48 else 32
      let extent := hLen + payload.val.length
      if counter.val ≥ 2 ^ 48 then r = .Err .CounterOutOfRange
      else if start_millis.val ≥ 2 ^ 48 then r = .Err .StartOutOfRange
      else if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧
        let o : E2E.Origin := ⟨origin_id.raw.bv, BitVec.ofNat 48 counter.val, BitVec.ofNat 48 start_millis.val, entropy.bv⟩
        let front := E2E.originHeader o (BitVec.ofNat 32 extent) is_request
        ph.header_kind = (if is_request then .Request else .Topic) ∧
        absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat :=
  ok_of_spec (protect_origin_spec origin_id counter start_millis entropy is_request payload)

theorem e2e_profile1_protect_reply_refines (reply : profile1.ReplyDescriptor) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_reply reply payload = ok r ∧
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if reply.sent_stamp.counter.val ≥ 2 ^ 48 then r = .Err .CounterOutOfRange
      else if reply.sent_stamp.incarnation.val ≥ 2 ^ 80 then r = .Err .IncarnationOutOfRange
      else match E2E.checkResponseFields reply.result_code.val reply.status_code.val reply.refusal_code.val with
        | .error e => ∃ err, r = .Err err ∧ absSendError? err = some e
        | .ok () => ∃ ph u front, r = .Ok ph ∧
            u.toNat = reply.status_code.val ∧
            E2E.replyHeader ⟨reply.server_id.raw.val, reply.client_id.raw.val, absStamp reply.sent_stamp,
              reply.result_code.val, u, reply.refusal_code.val⟩ extent = .ok front ∧
            ph.header_kind = .Response ∧
            absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat :=
  ok_of_spec (protect_reply_spec reply payload)

end UpWireE2eCore.Headline
