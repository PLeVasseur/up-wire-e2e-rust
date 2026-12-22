-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline

/-!
# Spec anchors for the A01 obligations

Every R2b headline in `UpWireE2eCore.Headline` is kept unchanged. A01 requires each obligation's
statement to name a declaration of a blob-verified `UPProtocol.Spec` module. The R2b statements of
the 30 operations below (17 derived `Clone`s minus the unit `E2eProfile1`, the field getters,
`initial`/`finalize`, the two resource-range predicates and `is_wire_valid`) express their result
only in Rust terms. Each `*_anchored` theorem here restates that R2b result unchanged and adds the
pinned-spec view it feeds:

* `Clone`: the clone has the same spec abstraction (`Safety.Block`, `E2E.Canonical`, `E2E.Stamp`,
  `Replay.Window`, `Replay.Judgment`, `E2E.Kind`, `E2E.Fault`, `E2E.Call`, `Wires.Bytes`, ...).
* `Crc64Xz::initial` / `finalize`: the all-ones register and final complement are exactly
  `E2E.crc`'s initialisation and final XOR.
* getters: the returned field is the corresponding segment of the spec byte image
  (`absEncoded`, `absTuple`) or the abstract `UMessageType` / `E2E.Kind`.
* `is_topic_resource` / `is_method_resource`: `E2E.resourceDomain` for a publish / response route.
* `is_wire_valid`: the six- and ten-octet `E2E.stamp` field bounds.

`E2eProfile1` is a stateless unit namespace; its derived `Clone` has no spec-observable state, so
its R2b headline `e2e_profile1_clone_refines` stays in the release root without an A01 anchor.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires
open UpWireE2eCore

namespace UpWireE2eCore.Headline

/-! ## `checksum` -/

theorem crc64xz_clone_anchored (x : checksum.Crc64Xz) :
    ∃ r, checksum.Crc64Xz.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ b, Safety.crcByte (UInt64.ofBitVec r.register.bv) b =
        Safety.crcByte (UInt64.ofBitVec x.register.bv) b) := by
  obtain ⟨r, h, hr⟩ := crc64xz_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem crc64xz_initial_anchored :
    ∃ c, checksum.Crc64Xz.impl.initial = ok c ∧ (c.register.bv = 0xffffffffffffffff#64 ∧
      ∀ bs : Bytes, bs.foldl E2E.feed c.register.bv ^^^ 0xffffffffffffffff#64 = E2E.crc bs) := by
  obtain ⟨c, h, hc⟩ := crc64xz_initial_refines
  exact ⟨c, h, hc, fun bs => by rw [hc]; rfl⟩

theorem crc64xz_finalize_anchored (c : checksum.Crc64Xz) :
    ∃ r, checksum.Crc64Xz.impl.finalize c = ok r ∧ (r.bv = c.register.bv ^^^ 0xffffffffffffffff#64 ∧
      ∀ bs : Bytes, c.register.bv = bs.foldl E2E.feed 0xffffffffffffffff#64 → r.bv = E2E.crc bs) := by
  obtain ⟨r, h, hr⟩ := crc64xz_finalize_refines c
  exact ⟨r, h, hr, fun bs hbs => by rw [hr, hbs]; rfl⟩

theorem crc64block_clone_anchored (x : checksum.Crc64Block) :
    ∃ r, checksum.Crc64Block.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absBlock r = absBlock x) := by
  obtain ⟨r, h, hr⟩ := crc64block_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

/-! ## `data_id` -/

theorem canonical_endpoint_clone_anchored (x : data_id.CanonicalEndpoint) :
    ∃ r, data_id.CanonicalEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ u : E2E.Canonical, CanonOf r u ↔ CanonOf x u) := by
  obtain ⟨r, h, hr⟩ := canonical_endpoint_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem encoded_endpoint_clone_anchored (x : data_id.EncodedEndpoint) :
    ∃ r, data_id.EncodedEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absEncoded r : Bytes) = absEncoded x) := by
  obtain ⟨r, h, hr⟩ := encoded_endpoint_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem encoded_endpoint_authority_len_anchored (x : data_id.EncodedEndpoint) :
    ∃ n, data_id.EncodedEndpoint.impl.authority_len x = ok n ∧ (n = x.authority_octet_len ∧
      (absEncoded x : Bytes) = n.bv :: (oct x.authority_slice ++ octA x.encoded_fields)) := by
  obtain ⟨n, h, hn⟩ := encoded_endpoint_authority_len_refines x
  exact ⟨n, h, hn, by rw [hn]; rfl⟩

theorem encoded_endpoint_authority_bytes_anchored (x : data_id.EncodedEndpoint) :
    ∃ s, data_id.EncodedEndpoint.impl.authority_bytes x = ok s ∧ (s = x.authority_slice ∧
      (absEncoded x : Bytes) = x.authority_octet_len.bv :: (oct s ++ octA x.encoded_fields)) := by
  obtain ⟨s, h, hs⟩ := encoded_endpoint_authority_bytes_refines x
  exact ⟨s, h, hs, by rw [hs]; rfl⟩

theorem encoded_endpoint_field_octets_anchored (x : data_id.EncodedEndpoint) :
    ∃ f, data_id.EncodedEndpoint.impl.field_octets x = ok f ∧ (f = x.encoded_fields ∧
      (absEncoded x : Bytes) = x.authority_octet_len.bv :: (oct x.authority_slice ++ octA f)) := by
  obtain ⟨f, h, hf⟩ := encoded_endpoint_field_octets_refines x
  exact ⟨f, h, hf, by rw [hf]; rfl⟩

theorem data_id_clone_anchored (x : data_id.DataId) :
    ∃ r, data_id.DataId.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ n, E2E.classifyID n r.raw.val = E2E.classifyID n x.raw.val) := by
  obtain ⟨r, h, hr⟩ := data_id_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem data_id_new_anchored (raw : U32) :
    ∃ d, data_id.DataId.impl.new raw = ok d ∧ (d.raw = raw ∧
      ∀ n, E2E.classifyID n d.raw.val = E2E.classifyID n raw.val) := by
  obtain ⟨d, h, hd⟩ := data_id_new_refines raw
  exact ⟨d, h, hd, fun _ => by rw [hd]⟩

theorem data_id_tuple_clone_anchored (x : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absTuple r : Bytes) = absTuple x) := by
  obtain ⟨r, h, hr⟩ := data_id_tuple_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem data_id_tuple_kind_tag_anchored (t : data_id.DataIdTuple) :
    ∃ k, data_id.DataIdTuple.impl.kind_tag t = ok k ∧ (k = t.kind_wire_tag ∧
      (absWireTag k : UMessageType) = absWireTag t.kind_wire_tag) := by
  obtain ⟨k, h, hk⟩ := data_id_tuple_kind_tag_refines t
  exact ⟨k, h, hk, by rw [hk]⟩

theorem data_id_tuple_sender_anchored (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sender t = ok s ∧ (s = t.source_endpoint ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded s ++
        octA t.route_wire_octets ++
        (match t.sink_endpoint with | none => [0] | some u => 1 :: absEncoded u)) := by
  obtain ⟨s, h, hs⟩ := data_id_tuple_sender_refines t
  exact ⟨s, h, hs, by rw [hs]; rfl⟩

theorem data_id_tuple_route_octets_anchored (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.route_octets t = ok r ∧ (r = t.route_wire_octets ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint ++
        octA r ++ (match t.sink_endpoint with | none => [0] | some u => 1 :: absEncoded u)) := by
  obtain ⟨r, h, hr⟩ := data_id_tuple_route_octets_refines t
  exact ⟨r, h, hr, by rw [hr]; rfl⟩

theorem data_id_tuple_sink_anchored (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sink t = ok s ∧ (s = t.sink_endpoint ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint ++
        octA t.route_wire_octets ++ (match s with | none => [0] | some u => 1 :: absEncoded u)) := by
  obtain ⟨s, h, hs⟩ := data_id_tuple_sink_refines t
  exact ⟨s, h, hs, by rw [hs]; rfl⟩

theorem data_id_tuple_is_topic_resource_anchored (r : U64) :
    ∃ b, data_id.DataIdTuple.impl.is_topic_resource r = ok b ∧
      (b = decide (0x8000 ≤ r.val ∧ r.val < 0xffff) ∧ b = E2E.resourceDomain .publish r.val r.val none) := by
  obtain ⟨b, h, hb⟩ := data_id_tuple_is_topic_resource_refines r
  exact ⟨b, h, hb, by rw [hb]; simp [E2E.resourceDomain]⟩

theorem data_id_tuple_is_method_resource_anchored (r : U64) :
    ∃ b, data_id.DataIdTuple.impl.is_method_resource r = ok b ∧
      (b = decide (1 ≤ r.val ∧ r.val ≤ 0x7fff) ∧ b = E2E.resourceDomain .response r.val r.val none) := by
  obtain ⟨b, h, hb⟩ := data_id_tuple_is_method_resource_refines r
  exact ⟨b, h, hb, by rw [hb]; simp [E2E.resourceDomain]⟩

/-! ## `replay` -/

theorem replay_route_clone_anchored (x : replay.ReplayRoute) :
    ∃ r, replay.ReplayRoute.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absRoute r : Replay.Route) = absRoute x) := by
  obtain ⟨r, h, hr⟩ := replay_route_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem replay_refusal_clone_anchored (x : replay.ReplayRefusal) :
    ∃ r, replay.ReplayRefusal.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absRefusal r : Replay.Cause) = absRefusal x) := by
  obtain ⟨r, h, hr⟩ := replay_refusal_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem sequence_stamp_clone_anchored (x : replay.SequenceStamp) :
    ∃ r, replay.SequenceStamp.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absStamp r : E2E.Stamp) = absStamp x) := by
  obtain ⟨r, h, hr⟩ := sequence_stamp_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem sequence_stamp_is_wire_valid_anchored (s : replay.SequenceStamp) :
    ∃ b, replay.SequenceStamp.impl.is_wire_valid s = ok b ∧
      (b = decide (s.counter.val < 2 ^ 48 ∧ s.incarnation.val < 2 ^ 80) ∧
        b = decide ((absStamp s).counter < 2 ^ 48 ∧ (absStamp s).incarnation < 2 ^ 80)) := by
  obtain ⟨b, h, hb⟩ := sequence_stamp_is_wire_valid_refines s
  exact ⟨b, h, hb, by rw [hb]; rfl⟩

theorem replay_window_clone_anchored (x : replay.ReplayWindow) :
    ∃ r, replay.ReplayWindow.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absWindow r : Replay.Window) = absWindow x) := by
  obtain ⟨r, h, hr⟩ := replay_window_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem replay_decision_clone_anchored (x : replay.ReplayDecision) :
    ∃ r, replay.ReplayDecision.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absDecision r : Replay.Judgment) = absDecision x) := by
  obtain ⟨r, h, hr⟩ := replay_decision_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

/-! ## `profile1` -/

theorem frame_kind_clone_anchored (x : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absFrameKind r : E2E.Kind) = absFrameKind x) := by
  obtain ⟨r, h, hr⟩ := frame_kind_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem e2e_error_clone_anchored (x : profile1.E2eError) :
    ∃ r, profile1.E2eError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absFault? r : Option E2E.Fault) = absFault? x ∧
      (absSendError? r : Option E2E.SendError) = absSendError? x) := by
  obtain ⟨r, h, hr⟩ := e2e_error_clone_refines x
  exact ⟨r, h, hr, by rw [hr], by rw [hr]⟩

theorem protected_header_clone_anchored (x : profile1.ProtectedHeader) :
    ∃ r, profile1.ProtectedHeader.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absProtectedHeader r : Bytes) = absProtectedHeader x) := by
  obtain ⟨r, h, hr⟩ := protected_header_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem protected_header_frame_kind_anchored (h : profile1.ProtectedHeader) :
    ∃ k, profile1.ProtectedHeader.impl.frame_kind h = ok k ∧ (k = h.header_kind ∧
      E2E.headerSize (absFrameKind k) = E2E.headerSize (absFrameKind h.header_kind)) := by
  obtain ⟨k, hk, hkk⟩ := protected_header_frame_kind_refines h
  exact ⟨k, hk, hkk, by rw [hkk]⟩

theorem reply_expectation_clone_anchored (x : profile1.ReplyExpectation) :
    ∃ r, profile1.ReplyExpectation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absReplyExpectation r : E2E.Call) = absReplyExpectation x) := by
  obtain ⟨r, h, hr⟩ := reply_expectation_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem reply_descriptor_clone_anchored (x : profile1.ReplyDescriptor) :
    ∃ r, profile1.ReplyDescriptor.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absStamp r.sent_stamp : E2E.Stamp) = absStamp x.sent_stamp) := by
  obtain ⟨r, h, hr⟩ := reply_descriptor_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

end UpWireE2eCore.Headline
