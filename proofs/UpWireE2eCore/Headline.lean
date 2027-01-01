-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Sha256
import UpWireE2eCore.Admit
import UpWireE2eCore.Envelope

/-!
# Headline theorems (`UpWireE2eCore.Headline`)

Covers every public function, `WireEnvelope` trait method, and derived `Clone` implementation
extracted from `up-wire-e2e`. Under their stated hypotheses these theorems show total, panic-free
execution in the extracted model and relate the result to the pinned `v0.12.1`
`UPProtocol.Spec.{Prelude,Safety.Checksum,Wires.{Profile,Identity,Window}}`
(`ef16835a8a83b422f54e35fefe436079d826e693`).

* `Err` branches are exact: each names the spec's own fault, or a cause that holds of the input
  (`BuildCause`, `DomainCause`, `EndpointCause`, `EchoCause`).
* `*WF` predicates state what a Rust type guarantees through its private fields. Constructors
  establish them and transitions keep them, so they are hypotheses only where a Rust value of the
  type always satisfies them.
* `replay_window_admit_refines` is the verify-then-advance theorem: a frame that fails verification
  or belongs to another incarnation leaves the window as it was, and no refusal moves either mark.
* `e2e_envelope_wire_{header_len,trailer_len,seal,verify}_refines` bridge `E2eEnvelope`'s
  `up_core::WireEnvelope` implementation directly to `UPProtocol.Wires.E2E`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires
open UpWireE2eCore

namespace UpWireE2eCore.Headline

/-- A domain cause rules the message out in the spec. -/
theorem domainCause_false {k : UMessageType} {src route : Nat} {sink : Option E2E.Canonical} {e : data_id.DataIdError}
    (h : DomainCause k src route (sink.map E2E.Canonical.resource) e) : E2E.resourceDomain k src route sink = false := by
  cases e <;> cases k <;> rcases sink with _ | d <;>
    simp_all [DomainCause, E2E.resourceDomain, TopicRes, MethodRes]

/-- The spec view of an admission error: a verification fault, a replay cause or neither. -/
def absAdmitError : replay.AdmitError → Option E2E.Fault × Option Replay.Cause
  | .Frame e => (absFault? e, none)
  | .OtherIncarnation _ => (none, none)
  | .Replay c => (none, some (absRefusal c))

/-! ## `checksum` -/

theorem crc64xz_clone_refines (x : checksum.Crc64Xz) :
    ∃ r, checksum.Crc64Xz.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ b, Safety.crcByte (UInt64.ofBitVec r.register.bv) b =
      Safety.crcByte (UInt64.ofBitVec x.register.bv) b) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem crc64xz_initial_refines :
    ∃ c, checksum.Crc64Xz.impl.initial = ok c ∧ (c.register.bv = 0xffffffffffffffff#64 ∧
      ∀ bs : Bytes, bs.foldl E2E.feed c.register.bv ^^^ 0xffffffffffffffff#64 = E2E.crc bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec crc_initial_spec
  exact ⟨c, h, hc, fun bs => by rw [hc]; rfl⟩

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
    ∃ r, checksum.Crc64Xz.impl.finalize c = ok r ∧ (r.bv = c.register.bv ^^^ 0xffffffffffffffff#64 ∧
      ∀ bs : Bytes, c.register.bv = bs.foldl E2E.feed 0xffffffffffffffff#64 → r.bv = E2E.crc bs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (crc_finalize_spec c)
  exact ⟨r, h, hr, fun bs hbs => by rw [hr, hbs]; rfl⟩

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
    ∃ r, checksum.Crc64Block.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absBlock r = absBlock x) :=
  ⟨x, rfl, rfl, rfl⟩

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
    ∃ r, checksum.sha256 bs = ok r ∧
      if bs.val.length ≤ checksum.SHA256_MAX_BYTES.val then
        ∃ d, r = some d ∧ octA d = E2E.sha256 (oct bs)
      else r = none := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (sha256_spec bs)
  have hmax : checksum.SHA256_MAX_BYTES.val = 2 ^ 61 - 1 := by
    unfold checksum.SHA256_MAX_BYTES; decide
  refine ⟨r, h, ?_⟩
  by_cases hlt : bs.val.length < 2 ^ 61
  · have hle : bs.val.length ≤ checksum.SHA256_MAX_BYTES.val := by omega
    simp only [hlt, ↓reduceIte] at hr
    simp only [hle, ↓reduceIte]
    exact hr
  · have hle : ¬ bs.val.length ≤ checksum.SHA256_MAX_BYTES.val := by omega
    simp only [hlt, ↓reduceIte] at hr
    simp only [hle, ↓reduceIte]
    exact hr

/-! ## `stamp` -/

theorem sequence_counter_clone_refines (x : stamp.SequenceCounter) :
    ∃ r, stamp.SequenceCounter.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ writeBE 6 r.raw.val = writeBE 6 x.raw.val) :=
  ⟨x, rfl, rfl, rfl⟩

theorem sequence_counter_new_refines (raw : U64) :
    ∃ r, stamp.SequenceCounter.impl.new raw = ok r ∧
      match r with
      | .Ok v => v.raw = raw ∧ CounterWF v
      | .Err e => raw.val ≥ 2 ^ 48 ∧ absSendError? e = some (.fieldOutOfRange .counter) :=
  ok_of_spec (sequence_counter_new_spec raw)

theorem sequence_counter_get_refines (c : stamp.SequenceCounter) :
    ∃ n, stamp.SequenceCounter.impl.get c = ok n ∧ (n = c.raw ∧
      ∀ i : stamp.Incarnation, absStamp ⟨c, i⟩ = E2E.Stamp.mk n.val i.raw.val) :=
  ⟨c.raw, rfl, rfl, fun _ => rfl⟩

theorem start_millis_clone_refines (x : stamp.StartMillis) :
    ∃ r, stamp.StartMillis.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ writeBE 6 r.raw.val = writeBE 6 x.raw.val) :=
  ⟨x, rfl, rfl, rfl⟩

theorem start_millis_new_refines (raw : U64) :
    ∃ r, stamp.StartMillis.impl.new raw = ok r ∧
      match r with
      | .Ok v => v.raw = raw ∧ StartWF v
      | .Err e => raw.val ≥ 2 ^ 48 ∧ absSendError? e = some .start :=
  ok_of_spec (start_millis_new_spec raw)

theorem start_millis_get_refines (s : stamp.StartMillis) :
    ∃ n, stamp.StartMillis.impl.get s = ok n ∧ (n = s.raw ∧
      (StartWF s → ∀ id c e, (E2E.Origin.mk id c (BitVec.ofNat 48 n.val) e).start.toNat = s.raw.val)) :=
  ⟨s.raw, rfl, rfl, fun h _ _ _ => by simpa using Nat.mod_eq_of_lt h⟩

theorem incarnation_clone_refines (x : stamp.Incarnation) :
    ∃ r, stamp.Incarnation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ writeBE 10 r.raw.val = writeBE 10 x.raw.val) :=
  ⟨x, rfl, rfl, rfl⟩

theorem incarnation_new_refines (raw : U128) :
    ∃ r, stamp.Incarnation.impl.new raw = ok r ∧
      match r with
      | .Ok v => v.raw = raw ∧ IncarnationWF v
      | .Err e => raw.val ≥ 2 ^ 80 ∧ absSendError? e = some (.fieldOutOfRange .incarnation) :=
  ok_of_spec (incarnation_new_spec raw)

theorem incarnation_from_start_refines (start : stamp.StartMillis) (entropy : U32) :
    ∃ i, stamp.Incarnation.impl.from_start start entropy = ok i ∧
      (StartWF start → i.raw.val = start.raw.val * 2 ^ 32 + entropy.val ∧ IncarnationWF i ∧
        writeBE 10 i.raw.val = writeBE 6 start.raw.val ++ writeBE 4 entropy.val) := by
  obtain ⟨i, h, hi⟩ := ok_of_spec (incarnation_from_start_total start entropy)
  refine ⟨i, h, fun hs => ?_⟩
  obtain ⟨h1, h2⟩ := hi hs
  have he : entropy.val < 2 ^ 32 := entropy.hBounds
  exact ⟨h1, h2, by rw [writeBE_incarnation, h1]; congr 2 <;> omega⟩

theorem incarnation_get_refines (i : stamp.Incarnation) :
    ∃ n, stamp.Incarnation.impl.get i = ok n ∧ (n = i.raw ∧
      ∀ c : stamp.SequenceCounter, absStamp ⟨c, i⟩ = E2E.Stamp.mk c.raw.val n.val) :=
  ⟨i.raw, rfl, rfl, fun _ => rfl⟩

theorem sequence_stamp_clone_refines (x : stamp.SequenceStamp) :
    ∃ r, stamp.SequenceStamp.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absStamp r = absStamp x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem sequence_stamp_new_refines (c : stamp.SequenceCounter) (i : stamp.Incarnation) :
    ∃ s, stamp.SequenceStamp.impl.new c i = ok s ∧ (absStamp s = E2E.Stamp.mk c.raw.val i.raw.val ∧
      (CounterWF c → IncarnationWF i → StampWF s)) :=
  ⟨⟨c, i⟩, rfl, rfl, fun h1 h2 => ⟨h1, h2⟩⟩

/-! ## `response` -/

theorem refusal_kind_clone_refines (x : response.RefusalKind) :
    ∃ r, response.RefusalKind.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ c, (Replay.refusalKind c = some (kindCode r)) = (Replay.refusalKind c = some (kindCode x))) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem refusal_kind_wire_code_refines (k : response.RefusalKind) :
    ∃ n, response.RefusalKind.impl.wire_code k = ok n ∧ (n.val = kindCode k ∧
      E2E.responseTuple 2 10 n.val = true ∧ E2E.responseTuple 3 10 n.val = true) := by
  obtain ⟨n, h, hn⟩ := ok_of_spec (refusal_kind_wire_code_spec k)
  exact ⟨n, h, hn, by rw [hn]; cases k <;> decide, by rw [hn]; cases k <;> decide⟩

theorem refusal_kind_from_wire_code_refines (x : U8) :
    ∃ r, response.RefusalKind.impl.from_wire_code x = ok r ∧
      match r with
      | some k => x.val = kindCode k ∧ E2E.responseTuple 2 10 x.val = true
      | none => E2E.responseTuple 2 10 x.val = false := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (refusal_kind_from_wire_code_spec x)
  refine ⟨r, h, ?_⟩
  rcases r with _ | k
  · simp only at hr ⊢; simp only [E2E.responseTuple, decide_eq_false_iff_not]; omega
  · simp only at hr ⊢; exact ⟨hr, by rw [hr]; cases k <;> decide⟩

theorem reply_outcome_clone_refines (x : response.ReplyOutcome) :
    ∃ r, response.ReplyOutcome.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ E2E.checkResponseFields (outcomeRow r).1 (outcomeRow r).2.1 (outcomeRow r).2.2 =
      E2E.checkResponseFields (outcomeRow x).1 (outcomeRow x).2.1 (outcomeRow x).2.2) :=
  ⟨x, rfl, rfl, rfl⟩

theorem reply_outcome_to_fields_refines (o : response.ReplyOutcome) :
    ∃ f, response.ReplyOutcome.impl.to_fields o = ok f ∧ (rowOf f = outcomeRow o ∧
      (OutcomeWF o → E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .ok ())) := by
  obtain ⟨f, h, hf⟩ := ok_of_spec (reply_outcome_to_fields_spec o)
  refine ⟨f, h, hf, fun hw => ?_⟩
  have := outcomeRow_legal o hw
  rw [← hf] at this; exact this

theorem response_fields_clone_refines (x : response.ResponseFields) :
    ∃ r, response.ResponseFields.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ E2E.checkResponseFields r.result.val r.status.val r.refusal.val =
      E2E.checkResponseFields x.result.val x.status.val x.refusal.val) :=
  ⟨x, rfl, rfl, rfl⟩

theorem response_fields_decode_refines (f : response.ResponseFields) :
    ∃ r, response.ResponseFields.impl.decode f = ok r ∧
      match r with
      | .Ok o => E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .ok () ∧
          outcomeRow o = rowOf f ∧ OutcomeWF o
      | .Err e => ∃ se, absSendError? e = some se ∧
          E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .error se :=
  ok_of_spec (response_fields_decode_spec f)

theorem reply_expectation_clone_refines (x : response.ReplyExpectation) :
    ∃ r, response.ReplyExpectation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absReplyExpectation r = absReplyExpectation x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem reply_descriptor_clone_refines (x : response.ReplyDescriptor) :
    ∃ r, response.ReplyDescriptor.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absReply r = absReply x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem echo_error_clone_refines (x : response.EchoError) :
    ∃ r, response.EchoError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ (call : E2E.Call) k f, EchoCause call k f r = EchoCause call k f x) :=
  ⟨x, rfl, rfl, fun _ _ _ => rfl⟩

/-! ## `data_id` -/

theorem canonical_endpoint_clone_refines (x : data_id.CanonicalEndpoint) :
    ∃ r, data_id.CanonicalEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ u : E2E.Canonical, CanonOf r u ↔ CanonOf x u) :=
  ⟨x, rfl, rfl, fun _ => Iff.rfl⟩

theorem canonical_endpoint_encode_bytes_refines (c : data_id.CanonicalEndpoint) :
    ∃ r, data_id.CanonicalEndpoint.impl.encode_bytes c = ok r ∧
      match r with
      | .Ok x => EncodedWF x ∧ CanonicalAuthorityBytes (oct c.authority) ∧
          ∀ u, CanonOf c u → E2E.uriBytes u = some (absEncoded x)
      | .Err e => EndpointCause c e ∧
          (CanonicalAuthorityBytes (oct c.authority) →
            ∀ u, CanonOf c u → E2E.uriBytes u = none) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (encode_bytes_spec c)
  refine ⟨r, h, ?_⟩
  rcases r with x | e
  · obtain ⟨h1, h2, h3⟩ := hr
    exact ⟨h3, h1.2.2.1, fun u hu => by rw [uriBytes_of_ok c u hu h1, h2]⟩
  · exact ⟨hr, fun hauth u hu => uriBytes_none_of_cause c u hu hr hauth⟩

theorem endpoint_error_clone_refines (x : data_id.EndpointError) :
    ∃ r, data_id.EndpointError.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ ∀ c u, CanonOf c u → CanonicalAuthorityBytes (oct c.authority) →
        EndpointCause c r → E2E.uriBytes u = none) :=
  ⟨x, rfl, rfl, fun c u hu hauth hc => uriBytes_none_of_cause c u hu hc hauth⟩

theorem data_id_error_clone_refines (x : data_id.DataIdError) :
    ∃ r, data_id.DataIdError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ k src route sink, DomainCause k src route (sink.map E2E.Canonical.resource) r →
      E2E.resourceDomain k src route sink = false) :=
  ⟨x, rfl, rfl, fun _ _ _ _ h => domainCause_false h⟩

theorem encoded_endpoint_clone_refines (x : data_id.EncodedEndpoint) :
    ∃ r, data_id.EncodedEndpoint.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absEncoded r : Bytes) = absEncoded x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem encoded_endpoint_authority_len_refines (x : data_id.EncodedEndpoint) :
    ∃ n, data_id.EncodedEndpoint.impl.authority_len x = ok n ∧ (n = x.authority_octet_len ∧
      (absEncoded x : Bytes) = n.bv :: (oct x.authority_slice ++ octA x.encoded_fields)) :=
  ⟨x.authority_octet_len, rfl, rfl, rfl⟩

theorem encoded_endpoint_authority_bytes_refines (x : data_id.EncodedEndpoint) :
    ∃ s, data_id.EncodedEndpoint.impl.authority_bytes x = ok s ∧ (s = x.authority_slice ∧
      (absEncoded x : Bytes) = x.authority_octet_len.bv :: (oct s ++ octA x.encoded_fields)) :=
  ⟨x.authority_slice, rfl, rfl, rfl⟩

theorem encoded_endpoint_field_octets_refines (x : data_id.EncodedEndpoint) :
    ∃ f, data_id.EncodedEndpoint.impl.field_octets x = ok f ∧ (f = x.encoded_fields ∧
      (absEncoded x : Bytes) = x.authority_octet_len.bv :: (oct x.authority_slice ++ octA f)) :=
  ⟨x.encoded_fields, rfl, rfl, rfl⟩

theorem data_id_clone_refines (x : data_id.DataId) :
    ∃ r, data_id.DataId.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ n, E2E.classifyID n r.raw.val = E2E.classifyID n x.raw.val) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem data_id_new_refines (raw : U32) :
    ∃ d, data_id.DataId.impl.new raw = ok d ∧ (d.raw = raw ∧
      ∀ n, E2E.classifyID n d.raw.val = E2E.classifyID n raw.val) :=
  ⟨⟨raw⟩, rfl, rfl, fun _ => rfl⟩

theorem data_id_from_digest_refines (digest : Array U8 32#usize) :
    ∃ d, data_id.DataId.impl.from_digest digest = ok d ∧
      d.raw.val = readBE ((octA digest).take 4) ∧
      d.raw.val = E2E.idPrefix (BitVec.ofNat 256 (readBE (octA digest))) :=
  ok_of_spec (data_id_from_digest_spec digest)

theorem data_id_to_big_endian_refines (d : data_id.DataId) :
    ∃ r, data_id.DataId.impl.to_big_endian d = ok r ∧ octA r = writeBE 4 d.raw.val :=
  ok_of_spec (data_id_to_big_endian_spec d)

theorem data_id_derive_publish_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_publish src route = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .publish srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .publish src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .publish srcU route.val none = none) :=
  ok_of_spec (data_id_derive_publish_spec src route srcU hs)

theorem data_id_derive_request_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_request src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .request srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .request src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .request srcU route.val (some sinkU) = none) :=
  ok_of_spec (data_id_derive_request_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_response_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_response src route = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .response srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .response src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .response srcU route.val none = none) :=
  ok_of_spec (data_id_derive_response_spec src route srcU hs)

theorem data_id_derive_notification_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_notification src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .notification srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .notification src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .notification srcU route.val (some sinkU) = none) :=
  ok_of_spec (data_id_derive_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U16) (sink : Option data_id.CanonicalEndpoint) (srcU : E2E.Canonical)
    (sinkU : Option E2E.Canonical) (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_from_wire_tag tag src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink →
            E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = none) :=
  ok_of_spec (data_id_derive_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

theorem route_resources_clone_refines (x : data_id.RouteResources) :
    ∃ r, data_id.RouteResources.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ k sink, E2E.resourceDomain k r.source.val r.route.val sink =
      E2E.resourceDomain k x.source.val x.route.val sink) :=
  ⟨x, rfl, rfl, fun _ _ => rfl⟩

theorem data_id_tuple_clone_refines (x : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absTuple r : Bytes) = absTuple x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem data_id_tuple_kind_tag_refines (t : data_id.DataIdTuple) :
    ∃ k, data_id.DataIdTuple.impl.kind_tag t = ok k ∧ (k = t.kind_wire_tag ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [k.bv] ++ absEncoded t.source_endpoint ++
        octA t.route_wire_octets ++ (match t.sink_endpoint with | none => [0] | some u => 1 :: absEncoded u)) :=
  ⟨t.kind_wire_tag, rfl, rfl, rfl⟩

theorem data_id_tuple_sender_refines (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sender t = ok s ∧ (s = t.source_endpoint ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded s ++
        octA t.route_wire_octets ++ (match t.sink_endpoint with | none => [0] | some u => 1 :: absEncoded u)) :=
  ⟨t.source_endpoint, rfl, rfl, rfl⟩

theorem data_id_tuple_route_octets_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.route_octets t = ok r ∧ (r = t.route_wire_octets ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint ++
        octA r ++ (match t.sink_endpoint with | none => [0] | some u => 1 :: absEncoded u)) :=
  ⟨t.route_wire_octets, rfl, rfl, rfl⟩

theorem data_id_tuple_sink_refines (t : data_id.DataIdTuple) :
    ∃ s, data_id.DataIdTuple.impl.sink t = ok s ∧ (s = t.sink_endpoint ∧
      (absTuple t : Bytes) = E2E.derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint ++
        octA t.route_wire_octets ++ (match s with | none => [0] | some u => 1 :: absEncoded u)) :=
  ⟨t.sink_endpoint, rfl, rfl, rfl⟩

theorem data_id_tuple_is_topic_resource_refines (r : U16) :
    ∃ b, data_id.DataIdTuple.impl.is_topic_resource r = ok b ∧
      (b = decide (0x8000 ≤ r.val ∧ r.val < 0xffff) ∧ b = E2E.resourceDomain .publish r.val r.val none) := by
  obtain ⟨b, h, hb⟩ := ok_of_spec (is_topic_resource_spec r)
  exact ⟨b, h, hb, by rw [hb]; simp [E2E.resourceDomain]⟩

theorem data_id_tuple_is_method_resource_refines (r : U16) :
    ∃ b, data_id.DataIdTuple.impl.is_method_resource r = ok b ∧
      (b = decide (1 ≤ r.val ∧ r.val ≤ 0x7fff) ∧ b = E2E.resourceDomain .response r.val r.val none) := by
  obtain ⟨b, h, hb⟩ := ok_of_spec (is_method_resource_spec r)
  exact ⟨b, h, hb, by rw [hb]; simp [E2E.resourceDomain]⟩

theorem data_id_tuple_check_wire_resources_refines (tag : U8) (r : data_id.RouteResources)
    (sinkU : Option E2E.Canonical) (hs : sinkU.map E2E.Canonical.resource = r.sink.map UScalar.val) :
    ∃ o, data_id.DataIdTuple.impl.check_wire_resources tag r = ok o ∧
      match o with
      | .Ok () => E2E.resourceDomain (absWireTag tag) r.source.val r.route.val sinkU = true
      | .Err e => E2E.resourceDomain (absWireTag tag) r.source.val r.route.val sinkU = false ∧
          DomainCause (absWireTag tag) r.source.val r.route.val (r.sink.map UScalar.val) e :=
  ok_of_spec (check_wire_resources_spec tag r sinkU hs)

theorem data_id_tuple_for_publish_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataIdTuple.impl.for_publish src route = ok r ∧
      match r with
      | .Ok t => E2E.canonicalTuple .publish srcU route.val none = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src none
      | .Err e => BuildCause .publish src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .publish srcU route.val none = none) :=
  ok_of_spec (data_id_tuple_for_publish_spec src route srcU hs)

theorem data_id_tuple_for_request_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.for_request src route sink = ok r ∧
      match r with
      | .Ok t => E2E.canonicalTuple .request srcU route.val (some sinkU) = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src (some sink)
      | .Err e => BuildCause .request src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .request srcU route.val (some sinkU) = none) :=
  ok_of_spec (data_id_tuple_for_request_spec src route sink srcU sinkU hs hk)

theorem data_id_tuple_for_response_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataIdTuple.impl.for_response src route = ok r ∧
      match r with
      | .Ok t => E2E.canonicalTuple .response srcU route.val none = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src none
      | .Err e => BuildCause .response src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .response srcU route.val none = none) :=
  ok_of_spec (data_id_tuple_for_response_spec src route srcU hs)

theorem data_id_tuple_for_notification_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.for_notification src route sink = ok r ∧
      match r with
      | .Ok t =>
          E2E.canonicalTuple .notification srcU route.val (some sinkU) = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src (some sink)
      | .Err e => BuildCause .notification src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .notification srcU route.val (some sinkU) = none) :=
  ok_of_spec (data_id_tuple_for_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_tuple_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U16) (sink : Option data_id.CanonicalEndpoint) (srcU : E2E.Canonical)
    (sinkU : Option E2E.Canonical) (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.from_wire_tag tag src route sink = ok r ∧
      match r with
      | .Ok t => E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink →
            E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = none) :=
  ok_of_spec (data_id_tuple_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

theorem data_id_tuple_materialize_refines (t : data_id.DataIdTuple) :
    ∃ b, data_id.DataIdTuple.impl.materialize t = ok b ∧
      (TupleWF t → (absTupleBytes b : Bytes) = absTuple t ∧
        b.active_len.val ≤ data_id.MAX_TUPLE_OCTETS.val ∧
        octA b.octets =
          absTuple t ++ List.replicate (data_id.MAX_TUPLE_OCTETS.val - (absTuple t).length) 0) := by
  obtain ⟨b, h, hb⟩ := ok_of_spec (data_id_tuple_materialize_total t)
  have hmax : data_id.MAX_TUPLE_OCTETS.val = 292 := by
    unfold data_id.MAX_TUPLE_OCTETS; decide
  exact ⟨b, h, fun hw => by rw [hmax]; exact hb hw⟩

theorem data_id_tuple_bytes_as_bytes_refines (b : data_id.DataIdTupleBytes) :
    ∃ s, data_id.DataIdTupleBytes.impl.as_bytes b = ok s ∧
      (b.active_len.val ≤ 292 → (oct s : Bytes) = absTupleBytes b) :=
  ok_of_spec (data_id_tuple_bytes_as_bytes_spec b)

theorem data_id_tuple_derive_id_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.derive_id t = ok r ∧
      (TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4)) :=
  ok_of_spec (data_id_tuple_derive_id_total t)

/-! ## `replay` -/

theorem replay_route_clone_refines (x : replay.ReplayRoute) :
    ∃ r, replay.ReplayRoute.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absRoute r = absRoute x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem replay_route_frame_kind_refines (r : replay.ReplayRoute) :
    ∃ k, replay.ReplayRoute.impl.frame_kind r = ok k ∧ absFrameKind k = (absRoute r).kind :=
  ok_of_spec (replay_route_frame_kind_spec r)

theorem replay_refusal_clone_refines (x : replay.ReplayRefusal) :
    ∃ r, replay.ReplayRefusal.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absRefusal r = absRefusal x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem replay_refusal_refusal_kind_refines (c : replay.ReplayRefusal) :
    ∃ r, replay.ReplayRefusal.impl.refusal_kind c = ok r ∧
      r.map kindCode = Replay.refusalKind (absRefusal c) :=
  ok_of_spec (refusal_kind_spec c)

theorem replay_delivery_clone_refines (x : replay.ReplayDelivery) :
    ∃ r, replay.ReplayDelivery.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ w, absJudgment (.Ok r) w = absJudgment (.Ok x) w) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem slot_expectation_clone_refines (x : replay.SlotExpectation) :
    ∃ r, replay.SlotExpectation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absNumbers r.source_id r.declared = absNumbers x.source_id x.declared) :=
  ⟨x, rfl, rfl, rfl⟩

theorem admitted_frame_clone_refines (x : replay.AdmittedFrame) :
    ∃ r, replay.AdmittedFrame.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ E2E.stamp (oct r.verified_frame.frame_octets) = E2E.stamp (oct x.verified_frame.frame_octets)) :=
  ⟨x, rfl, rfl, rfl⟩

theorem admitted_frame_verified_refines (a : replay.AdmittedFrame) :
    ∃ v, replay.AdmittedFrame.impl.verified a = ok v ∧ (v = a.verified_frame ∧
      E2E.stamp (oct v.frame_octets) = E2E.stamp (oct a.verified_frame.frame_octets)) :=
  ⟨a.verified_frame, rfl, rfl, rfl⟩

theorem admitted_frame_payload_refines (a : replay.AdmittedFrame) :
    ∃ s, replay.AdmittedFrame.impl.payload a = ok s ∧ oct s = (oct a.verified_frame.frame_octets).drop
      (E2E.headerSize (absFrameKind a.verified_frame.header_kind)) :=
  ok_of_spec (verified_payload_payload_spec a.verified_frame)

theorem admitted_frame_delivery_refines (a : replay.AdmittedFrame) :
    ∃ d, replay.AdmittedFrame.impl.delivery a = ok d ∧ (d = a.window_delivery ∧
      ∀ w, absJudgment (.Ok d) w = Replay.Judgment.mk (absWindow w) none a.window_delivery.lost.val a.window_delivery.gap) :=
  ⟨a.window_delivery, rfl, rfl, fun _ => rfl⟩

theorem admit_error_clone_refines (x : replay.AdmitError) :
    ∃ r, replay.AdmitError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absAdmitError r = absAdmitError x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem replay_window_start_refines (c : stamp.SequenceCounter) :
    ∃ w, replay.ReplayWindow.impl.start c = ok w ∧
      (absWindow w = Replay.start c.raw.val ∧ (CounterWF c → WindowWF w)) :=
  ok_of_spec (replay_start_spec c)

theorem replay_window_floor_refines (w : replay.ReplayWindow) :
    ∃ f, replay.ReplayWindow.impl.floor w = ok f ∧ (f.raw = w.epoch_floor ∧
      f.raw.val = Replay.Window.floor (absWindow w)) :=
  ok_of_spec (replay_floor_spec w)

theorem replay_window_high_refines (w : replay.ReplayWindow) :
    ∃ h, replay.ReplayWindow.impl.high w = ok h ∧ (h.raw = w.high_water ∧
      h.raw.val = Replay.Window.high (absWindow w)) :=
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

theorem replay_window_judge_refines (w : replay.ReplayWindow) (route : replay.ReplayRoute)
    (c : stamp.SequenceCounter) :
    ∃ p, replay.ReplayWindow.impl.judge w route c = ok p ∧
      absJudgment p.1 p.2 = Replay.judge (absRoute route) (absWindow w) c.raw.val ∧
      p.2.epoch_floor = w.epoch_floor ∧ w.high_water.val ≤ p.2.high_water.val ∧
      (∀ e, p.1 = .Err e → p.2.high_water = w.high_water ∧ (e ≠ .LateTopic → p.2 = w)) ∧
      (WindowWF w → CounterWF c → WindowWF p.2) := by
  obtain ⟨p, h, h1, h2, h3, h4⟩ := ok_of_spec (replay_judge_spec w route c)
  refine ⟨p, h, h1, h2, ?_, h4, fun hw hc => replay_judge_wf w p.2 c hw hc h2 h3⟩
  rw [h3]; split <;> omega

theorem replay_window_admit_refines (w : replay.ReplayWindow) (slot : replay.SlotExpectation)
    (frame : Slice U8) :
    ∃ p, replay.ReplayWindow.impl.admit w slot frame = ok p ∧
      (match E2E.verifySerialized (absRoute slot.route).kind (absNumbers slot.source_id slot.declared) (oct frame) with
       | some fault => p.2 = w ∧ ∃ e, p.1 = .Err (.Frame e) ∧ absFault? e = some fault
       | none =>
         if (E2E.stamp (oct frame)).incarnation ≠ slot.incarnation.raw.val then
           p.2 = w ∧ ∃ i, p.1 = .Err (.OtherIncarnation i) ∧ i.raw.val = (E2E.stamp (oct frame)).incarnation
         else
           let j := Replay.judge (absRoute slot.route) (absWindow w) (E2E.stamp (oct frame)).counter
           absWindow p.2 = j.window ∧
           match j.refusal with
           | some c => ∃ e, p.1 = .Err (.Replay e) ∧ absRefusal e = c
           | none => ∃ a, p.1 = .Ok a ∧ a.verified_frame.frame_octets = frame ∧
               absFrameKind a.verified_frame.header_kind = (absRoute slot.route).kind ∧
               a.window_delivery.lost.val = j.lost ∧ a.window_delivery.gap = j.gap) ∧
      (∀ e, p.1 = .Err e → p.2.epoch_floor = w.epoch_floor ∧ p.2.high_water = w.high_water ∧
        (e ≠ .Replay .LateTopic → p.2 = w)) ∧
      (WindowWF w → WindowWF p.2) := by
  obtain ⟨p, h, h1, h2, h3⟩ := ok_of_spec (replay_admit_spec w slot frame)
  exact ⟨p, h, h1, h2, h3⟩

theorem replay_window_is_missing_refines (w : replay.ReplayWindow) (c : stamp.SequenceCounter) :
    ∃ b, replay.ReplayWindow.impl.is_missing w c = ok b ∧
      b = decide (w.epoch_floor.val ≤ c.raw.val ∧ c.raw.val ≤ w.high_water.val ∧
        w.high_water.val - c.raw.val < 64 ∧ !Replay.bit (absWindow w) (w.high_water.val - c.raw.val)) :=
  ok_of_spec (replay_is_missing_spec w c)

theorem replay_window_pending_holes_refines (w : replay.ReplayWindow) :
    ∃ n, replay.ReplayWindow.impl.pending_holes w = ok n ∧
      n.val = Replay.evicted (absWindow w) 64 :=
  ok_of_spec (replay_pending_holes_spec w)

theorem replay_window_apply_history_refines (w : replay.ReplayWindow)
    (route : replay.ReplayRoute) (xs : Slice stamp.SequenceCounter) :
    ∃ w', replay.ReplayWindow.impl.apply_history w route xs = ok w' ∧
      absWindow w' = Replay.history (absRoute route) (absWindow w) (xs.val.map fun c => c.raw.val) ∧
      w.high_water.val ≤ w'.high_water.val ∧
      w'.epoch_floor = w.epoch_floor :=
  ok_of_spec (replay_apply_history_spec w route xs)

/-! ## `profile1` -/

theorem frame_kind_clone_refines (x : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ absFrameKind r = absFrameKind x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem frame_kind_header_size_refines (k : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.impl.header_size k = ok r ∧ r.val = E2E.headerSize (absFrameKind k) :=
  ok_of_spec (frame_kind_header_size_spec k)

theorem frame_kind_crc_offset_refines (k : profile1.FrameKind) :
    ∃ r, profile1.FrameKind.impl.crc_offset k = ok r ∧ r.val = E2E.headerSize (absFrameKind k) - 8 :=
  ok_of_spec (frame_kind_crc_offset_spec k)

theorem origin_kind_clone_refines (x : profile1.OriginKind) :
    ∃ r, profile1.OriginKind.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ o n, E2E.originHeader o n (isRequest r) = E2E.originHeader o n (isRequest x)) :=
  ⟨x, rfl, rfl, fun _ _ => rfl⟩

theorem origin_kind_frame_kind_refines (k : profile1.OriginKind) :
    ∃ r, profile1.OriginKind.impl.frame_kind k = ok r ∧
      absFrameKind r = (if isRequest k then E2E.Kind.request else E2E.Kind.topic) := by
  obtain ⟨r, h, _, hr⟩ := ok_of_spec (origin_kind_frame_kind_spec k)
  exact ⟨r, h, hr⟩

theorem e2e_error_clone_refines (x : profile1.E2eError) :
    ∃ r, profile1.E2eError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absFault? r = absFault? x ∧ absSendError? r = absSendError? x)) :=
  ⟨x, rfl, rfl, rfl, rfl⟩

theorem protected_header_clone_refines (x : profile1.ProtectedHeader) :
    ∃ r, profile1.ProtectedHeader.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absProtectedHeader r : Bytes) = absProtectedHeader x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem protected_header_frame_kind_refines (h : profile1.ProtectedHeader) :
    ∃ k, profile1.ProtectedHeader.impl.frame_kind h = ok k ∧ (k = h.header_kind ∧
      (absProtectedHeader h).length = E2E.headerSize (absFrameKind k)) :=
  ⟨h.header_kind, rfl, rfl, by
    have := headerSize_le_48 h.header_kind
    simp [absProtectedHeader, octA]; omega⟩

theorem protected_header_byte_len_refines (h : profile1.ProtectedHeader) :
    ∃ n, profile1.ProtectedHeader.impl.byte_len h = ok n ∧
      n.val = E2E.headerSize (absFrameKind h.header_kind) :=
  ok_of_spec (protected_header_byte_len_spec h)

theorem protected_header_as_bytes_refines (h : profile1.ProtectedHeader) :
    ∃ s, profile1.ProtectedHeader.impl.as_bytes h = ok s ∧ (oct s : Bytes) = absProtectedHeader h :=
  ok_of_spec (protected_header_as_bytes_spec h)

theorem protected_header_data_id_refines (h : profile1.ProtectedHeader) :
    ∃ d, profile1.ProtectedHeader.impl.data_id h = ok d ∧ d.raw.val = E2E.field (octA h.raw_octets) 0 4 :=
  ok_of_spec (protected_header_data_id_spec h)

theorem protected_header_declared_extent_refines (h : profile1.ProtectedHeader) :
    ∃ e, profile1.ProtectedHeader.impl.declared_extent h = ok e ∧ e.val = E2E.field (octA h.raw_octets) 4 4 :=
  ok_of_spec (protected_header_declared_extent_spec h)

theorem protected_header_stored_crc_refines (h : profile1.ProtectedHeader) :
    ∃ c, profile1.ProtectedHeader.impl.stored_crc h = ok c ∧
      c.val = E2E.stored (absFrameKind h.header_kind) (octA h.raw_octets) :=
  ok_of_spec (protected_header_stored_crc_spec h)

theorem protected_header_stamp_refines (h : profile1.ProtectedHeader) :
    ∃ s, profile1.ProtectedHeader.impl.stamp h = ok s ∧ absStamp s = E2E.stamp (octA h.raw_octets) ∧ StampWF s :=
  ok_of_spec (protected_header_stamp_spec h)

theorem verified_payload_clone_refines (x : profile1.VerifiedPayload) :
    ∃ r, profile1.VerifiedPayload.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ n, E2E.verifySerialized (absFrameKind r.header_kind) n (oct r.frame_octets) =
      E2E.verifySerialized (absFrameKind x.header_kind) n (oct x.frame_octets)) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem verified_payload_payload_refines (v : profile1.VerifiedPayload) :
    ∃ s, profile1.VerifiedPayload.impl.payload v = ok s ∧
      oct s = (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind)) ∧
      (VerifiedWF v → E2E.integrity (absFrameKind v.header_kind) (oct v.frame_octets) (oct s) true = true) := by
  obtain ⟨s, h, hs⟩ := ok_of_spec (verified_payload_payload_spec v)
  exact ⟨s, h, hs, fun hv => by rw [hs]; exact verified_integrity hv⟩

theorem verified_payload_frame_kind_refines (v : profile1.VerifiedPayload) :
    ∃ k, profile1.VerifiedPayload.impl.frame_kind v = ok k ∧ (k = v.header_kind ∧
      (VerifiedWF v → E2E.headerSize (absFrameKind k) ≤ (oct v.frame_octets).length)) :=
  ⟨v.header_kind, rfl, rfl, verified_header_present⟩

theorem verified_payload_data_id_refines (v : profile1.VerifiedPayload) :
    ∃ d, profile1.VerifiedPayload.impl.data_id v = ok d ∧ d.raw.val = E2E.field (oct v.frame_octets) 0 4 :=
  ok_of_spec (read_data_id_spec v.frame_octets 0#usize)

theorem verified_payload_stamp_refines (v : profile1.VerifiedPayload) :
    ∃ s, profile1.VerifiedPayload.impl.stamp v = ok s ∧ absStamp s = E2E.stamp (oct v.frame_octets) ∧ StampWF s :=
  ok_of_spec (read_stamp_spec v.frame_octets)

theorem verified_payload_reply_outcome_refines (v : profile1.VerifiedPayload) :
    ∃ r, profile1.VerifiedPayload.impl.reply_outcome v = ok r ∧
      match r with
      | some o => v.header_kind = .Response ∧ OutcomeWF o ∧
          outcomeRow o = (E2E.field (oct v.frame_octets) 29 1, E2E.field (oct v.frame_octets) 30 2,
            E2E.field (oct v.frame_octets) 32 1)
      | none => VerifiedWF v → absFrameKind v.header_kind ≠ .response := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (reply_outcome_spec v)
  refine ⟨r, h, ?_⟩
  rcases r with _ | o
  · intro hv hk
    have h1 := hr hk
    rw [verified_row_legal hv hk] at h1
    exact absurd h1 (by simp)
  · exact hr

theorem verified_payload_check_echo_refines (v : profile1.VerifiedPayload)
    (e : response.ReplyExpectation) :
    ∃ r, profile1.VerifiedPayload.impl.check_echo v e = ok r ∧
      match r with
      | .Ok () => v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c :=
  ok_of_spec (check_echo_spec v e)

theorem covered_frame_clone_refines (x : profile1.CoveredFrame) :
    ∃ r, profile1.CoveredFrame.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ k, E2E.integrity (absFrameKind k) (oct r.frame) (oct r.payload) true =
      E2E.integrity (absFrameKind k) (oct x.frame) (oct x.payload) true) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem e2e_profile1_stored_crc_refines (k : profile1.FrameKind) (f : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.stored_crc k f = ok r ∧
      match r with
      | some c => E2E.headerSize (absFrameKind k) ≤ (oct f).length ∧ c.val = E2E.stored (absFrameKind k) (oct f)
      | none => (oct f).length < E2E.headerSize (absFrameKind k) :=
  ok_of_spec (stored_crc_spec k f)

theorem e2e_profile1_extract_stamp_refines (f : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.extract_stamp f = ok r ∧
      match r with
      | some s => 24 ≤ (oct f).length ∧ absStamp s = E2E.stamp (oct f) ∧ StampWF s
      | none => (oct f).length < 24 :=
  ok_of_spec (extract_stamp_spec f)

theorem e2e_profile1_check_integrity_refines (k : profile1.FrameKind) (c : profile1.CoveredFrame) :
    ∃ r, profile1.E2eProfile1.impl.check_integrity k c = ok r ∧
      match r with
      | .Ok () => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = true
      | .Err e => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = false ∧
          absFault? e = some .corrupt :=
  ok_of_spec (check_integrity_spec k c)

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
      | .Ok v =>
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = none ∧
          v.frame_octets = f ∧ v.header_kind = k ∧ VerifiedWF v
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = some fault := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (verify_serialized_spec k expected declared f)
  refine ⟨r, h, ?_⟩
  rcases r with v | e
  · obtain ⟨h1, h2, h3⟩ := hr
    exact ⟨h1, h2, h3, absNumbers expected declared, by rw [h2, h3]; exact h1⟩
  · exact hr

theorem e2e_profile1_protect_origin_refines (kind : profile1.OriginKind) (origin_id : data_id.DataId)
    (s : stamp.SequenceStamp) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_origin kind origin_id s payload = ok r ∧
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat :=
  ok_of_spec (protect_origin_spec kind origin_id s payload)

theorem e2e_profile1_protect_reply_refines (reply : response.ReplyDescriptor) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_reply reply payload = ok r ∧
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat) :=
  ok_of_spec (protect_reply_spec reply payload)

theorem e2e_error_to_status_code_refines (e : profile1.E2eError) :
    ∃ sc, profile1.E2eError.impl.to_status_code e = ok sc ∧
      sc.raw.val = ((absErrorCode e).toNat : Int) ∧ sc.raw.val ≠ 0 :=
  ok_of_spec (e2e_error_to_status_code_spec e)

theorem e2e_profile1_clone_refines (x : profile1.E2eProfile1) :
    ∃ r, profile1.E2eProfile1.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ⟨x, rfl, rfl⟩

theorem covered_span_clone_refines (x : profile1.CoveredSpan) :
    ∃ r, profile1.CoveredSpan.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ ∀ bs : Bytes, (bs.drop r.offset.val).take r.len.val = (bs.drop x.offset.val).take x.len.val) :=
  ⟨x, rfl, rfl, fun _ => rfl⟩

theorem verified_spans_clone_refines (x : profile1.VerifiedSpans) :
    ∃ r, profile1.VerifiedSpans.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ E2E.stamp (oct r.frame_octets) = E2E.stamp (oct x.frame_octets)) :=
  ⟨x, rfl, rfl, rfl⟩

theorem verified_spans_frame_kind_refines (v : profile1.VerifiedSpans) :
    ∃ k, profile1.VerifiedSpans.impl.frame_kind v = ok k ∧
      (k = v.header_kind ∧
        (VerifiedSpansWF v → E2E.headerSize (absFrameKind k) ≤ (oct v.frame_octets).length)) :=
  ⟨v.header_kind, rfl, rfl, verified_spans_header_present⟩

theorem verified_spans_data_id_refines (v : profile1.VerifiedSpans) :
    ∃ d, profile1.VerifiedSpans.impl.data_id v = ok d ∧ d.raw.val = E2E.field (oct v.frame_octets) 0 4 :=
  ok_of_spec (read_data_id_spec v.frame_octets 0#usize)

theorem verified_spans_stamp_refines (v : profile1.VerifiedSpans) :
    ∃ s, profile1.VerifiedSpans.impl.stamp v = ok s ∧ absStamp s = E2E.stamp (oct v.frame_octets) ∧ StampWF s :=
  ok_of_spec (read_stamp_spec v.frame_octets)

theorem verified_spans_reply_outcome_refines (v : profile1.VerifiedSpans) :
    ∃ r, profile1.VerifiedSpans.impl.reply_outcome v = ok r ∧
      match r with
      | some o => v.header_kind = .Response ∧ OutcomeWF o ∧
          outcomeRow o = (E2E.field (oct v.frame_octets) 29 1, E2E.field (oct v.frame_octets) 30 2,
            E2E.field (oct v.frame_octets) 32 1)
      | none => VerifiedSpansWF v → absFrameKind v.header_kind ≠ .response := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (verified_spans_reply_outcome_spec v)
  refine ⟨r, h, ?_⟩
  rcases r with _ | o
  · intro hv hk
    have h1 := hr hk
    rw [verified_spans_row_legal hv hk] at h1
    exact absurd h1 (by simp)
  · exact hr

theorem verified_spans_check_echo_refines (v : profile1.VerifiedSpans)
    (e : response.ReplyExpectation) :
    ∃ r, profile1.VerifiedSpans.impl.check_echo v e = ok r ∧
      match r with
      | .Ok () => v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c :=
  ok_of_spec (verified_spans_check_echo_spec v e)

theorem verified_spans_span_count_refines (v : profile1.VerifiedSpans) :
    ∃ n, profile1.VerifiedSpans.impl.span_count v = ok n ∧
      (n.val = v.covered_spans.val.length ∧
        (VerifiedSpansWF v →
          E2E.integrity (absFrameKind v.header_kind) (oct v.frame_octets)
            (coveredSpansBytes ((oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind)))
              v.covered_spans.val) true = true)) :=
  ⟨v.covered_spans.len, rfl, rfl, fun h => h.2⟩

theorem verified_spans_span_refines (v : profile1.VerifiedSpans) (idx : Usize) :
    ∃ r, profile1.VerifiedSpans.impl.span v idx = ok r ∧
      let payload := (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind))
      match r with
      | some s =>
          ∃ hlt : idx.val < v.covered_spans.val.length,
            let sp := v.covered_spans.val[idx.val]'hlt
            E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length ∧
            sp.offset.val + sp.len.val ≤ payload.length ∧
            oct s = (payload.drop sp.offset.val).take sp.len.val
      | none =>
          ∀ hlt : idx.val < v.covered_spans.val.length,
            let sp := v.covered_spans.val[idx.val]'hlt
            ¬ (E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length ∧
               sp.offset.val + sp.len.val ≤ payload.length) :=
  ok_of_spec (verified_spans_span_spec v idx)

theorem e2e_profile1_check_integrity_spans_refines (k : profile1.FrameKind) (f : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.check_integrity_spans k f spans = ok r ∧
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok () =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true
      | .Err e =>
          (spansValid payload 0 spans.val = false ∨
            E2E.integrity (absFrameKind k) (oct f) covered true = false) ∧
          absFault? e = some .corrupt :=
  ok_of_spec (check_integrity_spans_spec k f spans)

theorem e2e_profile1_verify_spans_refines (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.verify_spans k expected declared f spans = ok r ∧
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok v =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true ∧
          E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4) = none ∧
          v.frame_octets = f ∧ v.covered_spans = spans ∧ v.header_kind = k ∧ VerifiedSpansWF v
      | .Err e =>
          ∃ fault, absFault? e = some fault ∧
            (if spansValid payload 0 spans.val && E2E.integrity (absFrameKind k) (oct f) covered true
             then E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4)
             else some .corrupt) = some fault := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (verify_spans_spec k expected declared f spans)
  refine ⟨r, h, ?_⟩
  rcases r with v | e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    exact ⟨h1, h2, h3, h4, h5, h6, by rw [VerifiedSpansWF, h4, h5, h6]; exact ⟨h1, h2⟩⟩
  · exact hr

theorem e2e_profile1_protect_origin_spans_refines (kind : profile1.OriginKind)
    (origin_id : data_id.DataId) (s : stamp.SequenceStamp) (payload : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.protect_origin_spans kind origin_id s payload spans = ok r ∧
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph =
          front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat :=
  ok_of_spec (protect_origin_spans_spec kind origin_id s payload spans)

theorem e2e_profile1_protect_reply_spans_refines (reply : response.ReplyDescriptor)
    (payload : Slice U8) (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.protect_reply_spans reply payload spans = ok r ∧
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph =
            front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat) :=
  ok_of_spec (protect_reply_spans_spec reply payload spans)

/-! ## `envelope` -/

theorem envelope_mode_clone_refines (x : envelope.EnvelopeMode) :
    ∃ r, envelope.EnvelopeMode.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ absModeKind r = absModeKind x) :=
  ⟨x, rfl, rfl, rfl⟩

theorem e2e_envelope_clone_refines (x : envelope.E2eEnvelope) :
    ∃ r, envelope.E2eEnvelope.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ absModeKind r.mode = absModeKind x.mode ∧
        absEnvelopeNumbers r = absEnvelopeNumbers x) :=
  ⟨x, rfl, rfl, rfl, rfl⟩

theorem e2e_envelope_origin_refines (kind : profile1.OriginKind) (sender_id : data_id.DataId)
    (declared : Slice data_id.DataId) (st : stamp.SequenceStamp) :
    ∃ env, envelope.E2eEnvelope.impl.origin kind sender_id declared st = ok env ∧
      (env.mode = .Origin kind sender_id st ∧ env.declared = declared ∧
        absModeKind env.mode = (if isRequest kind then .request else .topic) ∧
        absEnvelopeNumbers env = absNumbers sender_id declared) :=
  ⟨⟨.Origin kind sender_id st, declared⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem e2e_envelope_reply_refines (reply : response.ReplyDescriptor)
    (declared : Slice data_id.DataId) :
    ∃ env, envelope.E2eEnvelope.impl.reply reply declared = ok env ∧
      (env.mode = .Reply reply ∧ env.declared = declared ∧
        absModeKind env.mode = .response ∧
        absEnvelopeNumbers env = absNumbers reply.server_id declared) :=
  ⟨⟨.Reply reply, declared⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem e2e_envelope_mode_refines (env : envelope.E2eEnvelope) :
    ∃ m, envelope.E2eEnvelope.impl.mode env = ok m ∧
      (m = env.mode ∧ absModeKind m = absModeKind env.mode) :=
  ⟨env.mode, rfl, rfl, rfl⟩

theorem e2e_envelope_declared_refines (env : envelope.E2eEnvelope) :
    ∃ d, envelope.E2eEnvelope.impl.declared env = ok d ∧
      (d = env.declared ∧ absNumbers (absModeExpectedId env.mode) d = absEnvelopeNumbers env) :=
  ⟨env.declared, rfl, rfl, rfl⟩

theorem e2e_envelope_frame_kind_refines (env : envelope.E2eEnvelope) :
    ∃ k, envelope.E2eEnvelope.impl.frame_kind env = ok k ∧
      absFrameKind k = absModeKind env.mode :=
  ok_of_spec (e2e_envelope_frame_kind_spec env)

theorem e2e_envelope_expected_id_refines (env : envelope.E2eEnvelope) :
    ∃ d, envelope.E2eEnvelope.impl.expected_id env = ok d ∧
      d = absModeExpectedId env.mode ∧
      absNumbers d env.declared = absEnvelopeNumbers env := by
  obtain ⟨d, hd, heq⟩ := ok_of_spec (e2e_envelope_expected_id_spec env)
  exact ⟨d, hd, heq, by rw [heq]; rfl⟩

theorem e2e_envelope_wire_header_len_refines (env : envelope.E2eEnvelope) :
    ∃ n, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.header_len env = ok n ∧
      n.val = E2E.headerSize (absModeKind env.mode) :=
  ok_of_spec (e2e_envelope_header_len_spec env)

theorem e2e_envelope_wire_trailer_len_refines (env : envelope.E2eEnvelope) :
    ∃ n, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.trailer_len env = ok n ∧
      n.val = 0 ∧
      n.val + E2E.headerSize (absModeKind env.mode) = E2E.headerSize (absModeKind env.mode) := by
  obtain ⟨n, hn, h0⟩ := ok_of_spec (e2e_envelope_trailer_len_spec env)
  exact ⟨n, hn, h0, by omega⟩

theorem e2e_envelope_wire_seal_refines (env : envelope.E2eEnvelope)
    (header payload trailer : Slice U8) :
    ∃ p, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.seal env header payload trailer = ok p ∧
      SealPost env header payload trailer p.1 p.2.1 p.2.2 :=
  ok_of_spec (e2e_envelope_seal_spec env header payload trailer)

theorem e2e_envelope_wire_verify_refines (env : envelope.E2eEnvelope) (frame : Slice U8) :
    ∃ r, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.verify env frame = ok r ∧
      match r with
      | .Ok payload =>
          E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = none ∧
          oct payload = (oct frame).drop (E2E.headerSize (absModeKind env.mode))
      | .Err sc =>
          ∃ fault e, absFault? e = some fault ∧
            sc.raw.val = ((absErrorCode e).toNat : Int) ∧ sc.raw.val ≠ 0 ∧
            E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = some fault :=
  ok_of_spec (e2e_envelope_verify_spec env frame)

end UpWireE2eCore.Headline
