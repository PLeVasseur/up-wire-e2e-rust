-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Checksum
import UpWireE2eCore.Response
import UpWireE2eCore.DataId

/-!
# E2E Profile 1 framing, header checks, verification, and sealing

Refines `UPProtocol.Spec.Wires.Profile` (`Kind`, `headerSize`, `stored`, `stamp`,
`responseTuple`, `checkResponseFields`, `methodOK`, `integrity`, `classifyID`,
`verifySerialized`, `echoes`, `originHeader`, `replyHeader`) with exact error-branch
bijections on receive verification (`absFault?`) and send validation (`absSendError?`).

A `VerifiedPayload` is the verified frame itself, so its accessors are read off the same octets
that `E2E.verifySerialized` accepted. The partial readers return `none` exactly on short input.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

def absFrameKind : profile1.FrameKind → E2E.Kind
  | .Topic => .topic
  | .Request => .request
  | .Response => .response

def absNumbers (expected : data_id.DataId) (declared : Slice data_id.DataId) : E2E.Numbers :=
  ⟨expected.raw.val, declared.val.map fun d => d.raw.val⟩

def absReplyExpectation (e : response.ReplyExpectation) : E2E.Call :=
  ⟨e.client_id.raw.val, absStamp e.sent_stamp, e.outer_commstatus.raw.val⟩

/-- Active wire header octets of a `ProtectedHeader`: unconditionally `32` or `48` bytes by `header_kind`. -/
def absProtectedHeader (h : profile1.ProtectedHeader) : Bytes :=
  (octA h.raw_octets).take (E2E.headerSize (absFrameKind h.header_kind))

theorem headerSize_le_48 (k : profile1.FrameKind) : E2E.headerSize (absFrameKind k) ≤ 48 := by
  cases k <;> decide

@[step]
theorem frame_kind_header_size_spec (k : profile1.FrameKind) :
    profile1.FrameKind.impl.header_size k ⦃ r => r.val = E2E.headerSize (absFrameKind k) ⦄ := by
  cases k <;> simp [profile1.FrameKind.impl.header_size, absFrameKind, E2E.headerSize]

@[step]
theorem frame_kind_crc_offset_spec (k : profile1.FrameKind) :
    profile1.FrameKind.impl.crc_offset k ⦃ r => r.val = E2E.headerSize (absFrameKind k) - 8 ⦄ := by
  cases k <;> simp [profile1.FrameKind.impl.crc_offset, absFrameKind, E2E.headerSize]

/-- The Boolean `rpc` of `E2E.originHeader`. -/
def isRequest : profile1.OriginKind → Bool
  | .Topic => false
  | .Request => true

@[step]
theorem origin_kind_frame_kind_spec (k : profile1.OriginKind) :
    profile1.OriginKind.impl.frame_kind k ⦃ r =>
      r = (if isRequest k then .Request else .Topic) ∧
      absFrameKind r = (if isRequest k then .request else .topic) ⦄ := by
  cases k <;> simp [profile1.OriginKind.impl.frame_kind, isRequest, absFrameKind]

@[step]
theorem read_crc_spec (k : profile1.FrameKind) (f : Slice U8) :
    profile1.read_crc k f ⦃ r => r.val = E2E.stored (absFrameKind k) (oct f) ⦄ := by
  unfold profile1.read_crc
  step as ⟨o, ho⟩
  step as ⟨x, hx⟩
  step as ⟨r, hr⟩
  have hlt := field_lt (oct f) o.val 8
  have hmod : x.val % 2 ^ 64 = x.val :=
    Nat.mod_eq_of_lt (by rw [hx]; norm_num at hlt ⊢; exact hlt)
  rw [hr, hmod, hx, ho]; rfl

@[step]
theorem read_stamp_spec (f : Slice U8) :
    profile1.read_stamp f ⦃ s => absStamp s = E2E.stamp (oct f) ∧ StampWF s ⦄ := by
  unfold profile1.read_stamp
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have hlt := field_lt (oct f) 8 6
  have hlt2 := field_lt (oct f) 14 10
  have hcv : c.val = E2E.field (oct f) 8 6 := by
    rw [hc, ha]; exact Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)
  refine ⟨by simp [absStamp, E2E.stamp, hcv, hd], ?_, ?_⟩
  · simp only [CounterWF, hcv]; norm_num at hlt ⊢; omega
  · simp only [IncarnationWF, hd]; norm_num at hlt2 ⊢; omega

@[step]
theorem read_data_id_spec (f : Slice U8) (o : Usize) :
    profile1.read_data_id f o ⦃ d => d.raw.val = E2E.field (oct f) o.val 4 ⦄ := by
  unfold profile1.read_data_id
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  have hlt := field_lt (oct f) o.val 4
  rw [hd, hy, hx, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; exact hlt)]

@[step]
theorem read_response_fields_spec (f : Slice U8) :
    profile1.read_response_fields f ⦃ r =>
      rowOf r = (E2E.field (oct f) 29 1, E2E.field (oct f) 30 2, E2E.field (oct f) 32 1) ⦄ := by
  unfold profile1.read_response_fields
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  step as ⟨c, hc⟩
  step as ⟨c1, hc1⟩
  have h1 := field_lt (oct f) 29 1
  have h2 := field_lt (oct f) 30 2
  have h3 := field_lt (oct f) 32 1
  have e1 : a1.val = E2E.field (oct f) 29 1 := by
    rw [ha1, ha]; exact Nat.mod_eq_of_lt (by norm_num at h1 ⊢; exact h1)
  have e2 : b1.val = E2E.field (oct f) 30 2 := by
    rw [hb1, hb]; exact Nat.mod_eq_of_lt (by norm_num at h2 ⊢; exact h2)
  have e3 : c1.val = E2E.field (oct f) 32 1 := by
    rw [hc1, hc]; exact Nat.mod_eq_of_lt (by norm_num at h3 ⊢; exact h3)
  simp only [rowOf, e1, e2, e3]

/-- `some` exactly when the whole header is present. -/
theorem stored_crc_spec (k : profile1.FrameKind) (f : Slice U8) :
    profile1.E2eProfile1.impl.stored_crc k f ⦃ r =>
      match r with
      | some c => E2E.headerSize (absFrameKind k) ≤ (oct f).length ∧ c.val = E2E.stored (absFrameKind k) (oct f)
      | none => (oct f).length < E2E.headerSize (absFrameKind k) ⦄ := by
  unfold profile1.E2eProfile1.impl.stored_crc
  simp only [oct_len]
  step as ⟨h, hh⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  · step as ⟨c, hc⟩
    exact ⟨by scalar_tac, hc⟩

/-- `some` exactly when all 24 leading octets are present, and then a wire-valid stamp. -/
theorem extract_stamp_spec (f : Slice U8) :
    profile1.E2eProfile1.impl.extract_stamp f ⦃ r =>
      match r with
      | some s => 24 ≤ (oct f).length ∧ absStamp s = E2E.stamp (oct f) ∧ StampWF s
      | none => (oct f).length < 24 ⦄ := by
  unfold profile1.E2eProfile1.impl.extract_stamp
  have hse : profile1.STAMP_END.val = 24 := by simp [profile1.STAMP_END]
  simp only [oct_len]
  split
  · simp only [WP.spec_ok]; scalar_tac
  · step as ⟨s, hs, hw⟩
    exact ⟨by scalar_tac, hs, hw⟩

@[step]
theorem protected_header_frame_kind_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.frame_kind h ⦃ k => k = h.header_kind ⦄ := by
  simp [profile1.ProtectedHeader.impl.frame_kind]

@[step]
theorem protected_header_byte_len_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.byte_len h ⦃ n => n.val = E2E.headerSize (absFrameKind h.header_kind) ⦄ := by
  unfold profile1.ProtectedHeader.impl.byte_len
  exact frame_kind_header_size_spec h.header_kind

/-- Unconditional slice refinement: `header_kind : FrameKind` enforces `byte_len ∈ {32, 48} ≤ 48` by type. -/
@[step]
theorem protected_header_as_bytes_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.as_bytes h ⦃ s => oct s = absProtectedHeader h ⦄ := by
  unfold profile1.ProtectedHeader.impl.as_bytes
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have h48 : (Array.to_slice h.raw_octets).length = 48 := by simp [Array.to_slice]
  have hle : i.val ≤ (Array.to_slice h.raw_octets).length := by
    rw [h48, hi]; exact headerSize_le_48 h.header_kind
  simp only [hle, ↓reduceIte, bind_ok, WP.spec_ok]
  rw [oct_take _ _ hle, oct_to_slice, hi]; rfl

@[step]
theorem protected_header_data_id_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.data_id h ⦃ d => d.raw.val = E2E.field (octA h.raw_octets) 0 4 ⦄ := by
  unfold profile1.ProtectedHeader.impl.data_id
  simp only [lift, bind_ok]
  step as ⟨d, hd⟩
  rw [hd, oct_to_slice]

@[step]
theorem protected_header_declared_extent_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.declared_extent h ⦃ e => e.val = E2E.field (octA h.raw_octets) 4 4 ⦄ := by
  unfold profile1.ProtectedHeader.impl.declared_extent
  simp only [lift, bind_ok]
  step as ⟨x, hx⟩
  step as ⟨e, he⟩
  rw [oct_to_slice] at hx
  have hlt := field_lt (octA h.raw_octets) 4 4
  rw [he, hx, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; exact hlt)]

@[step]
theorem protected_header_stamp_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.stamp h ⦃ s =>
      absStamp s = E2E.stamp (octA h.raw_octets) ∧ StampWF s ⦄ := by
  unfold profile1.ProtectedHeader.impl.stamp
  simp only [lift, bind_ok]
  step as ⟨s, hs, hw⟩
  rw [oct_to_slice] at hs
  exact ⟨hs, hw⟩

@[step]
theorem protected_header_stored_crc_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.stored_crc h ⦃ c => c.val = E2E.stored (absFrameKind h.header_kind) (octA h.raw_octets) ⦄ := by
  unfold profile1.ProtectedHeader.impl.stored_crc
  simp only [lift, bind_ok]
  step as ⟨c, hc⟩
  rwa [oct_to_slice] at hc

/-! ### Verified frames -/

/-- The payload is the whole suffix after the header, for any frame. -/
@[step]
theorem verified_payload_payload_spec (v : profile1.VerifiedPayload) :
    profile1.VerifiedPayload.impl.payload v ⦃ s =>
      oct s = (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind)) ⦄ := by
  unfold profile1.VerifiedPayload.impl.payload
  step as ⟨h, hh⟩
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · simp only [bind_ok, WP.spec_ok]; rw [oct_drop, hh]
  · rename_i hle
    have hlen : (oct v.frame_octets).length ≤ E2E.headerSize (absFrameKind v.header_kind) := by
      rw [oct_len, ← hh]; simp at hle; omega
    simp only [bind_ok, WP.spec_ok, List.drop_eq_nil_of_le hlen]
    simp [oct, Array.to_slice]; rfl

theorem reply_outcome_spec (v : profile1.VerifiedPayload) :
    profile1.VerifiedPayload.impl.reply_outcome v ⦃ r =>
      match r with
      | some o => v.header_kind = .Response ∧ OutcomeWF o ∧
          outcomeRow o = (E2E.field (oct v.frame_octets) 29 1, E2E.field (oct v.frame_octets) 30 2,
            E2E.field (oct v.frame_octets) 32 1)
      | none => absFrameKind v.header_kind = .response → E2E.responseTuple (E2E.field (oct v.frame_octets) 29 1)
          (E2E.field (oct v.frame_octets) 30 2) (E2E.field (oct v.frame_octets) 32 1) = false ⦄ := by
  unfold profile1.VerifiedPayload.impl.reply_outcome
  cases hk : v.header_kind
  · simp [absFrameKind]
  · simp [absFrameKind]
  · simp only
    step as ⟨f, hf⟩
    step as ⟨r, hr⟩
    simp only [rowOf, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    rcases r with o | e
    · obtain ⟨_, hrow, hwf⟩ := hr
      simp only [WP.spec_ok]
      exact ⟨hwf, by rw [hrow]; simp only [rowOf, h1, h2, h3]⟩
    · obtain ⟨se, _, hse⟩ := hr
      rw [h1, h2, h3] at hse
      simp only [WP.spec_ok]
      intro _
      rw [Bool.eq_false_iff, ne_eq, tuple_eq_check, hse]
      simp

/-- What each echo error says about the frame. -/
def EchoCause (call : E2E.Call) (k : profile1.FrameKind) (f : Bytes) : response.EchoError → Prop
  | .NotAResponse => k ≠ .Response
  | .ClientMismatch => E2E.field f 24 4 ≠ call.clientID
  | .StampMismatch => E2E.stamp f ≠ call.sent
  | .StatusMismatch => (E2E.field f 30 2 : Int) ≠ call.commstatus

/-- `Ok` exactly for a response that satisfies `E2E.echoes`. The outer status is compared as a full
signed 32-bit number. -/
theorem check_echo_spec (v : profile1.VerifiedPayload) (e : response.ReplyExpectation) :
    profile1.VerifiedPayload.impl.check_echo v e ⦃ r =>
      match r with
      | .Ok () => v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c ⦄ := by
  unfold profile1.VerifiedPayload.impl.check_echo
  cases hk : v.header_kind
  · simp [EchoCause]
  · simp [EchoCause]
  · simp only
    step as ⟨d, hd⟩
    split
    · rename_i h
      rw [bne_true_val, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 ≠ e.client_id.raw.val := h
      simp [EchoCause, E2E.echoes, absReplyExpectation, h']
    · rename_i h
      rw [bne_true_val, not_not, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 = e.client_id.raw.val := h
      step as ⟨s, hs, _⟩
      have hst : E2E.stamp (oct v.frame_octets) = absStamp e.sent_stamp ↔
          s.counter.raw.val = e.sent_stamp.counter.raw.val ∧
            s.incarnation.raw.val = e.sent_stamp.incarnation.raw.val := by
        rw [← hs]; simp [absStamp]
      split
      · rename_i hc
        rw [bne_true_val] at hc
        have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hc (hst.mp x).1
        simp [EchoCause, E2E.echoes, absReplyExpectation, this]
      · rename_i hc
        rw [bne_true_val, not_not] at hc
        split
        · rename_i hi
          rw [bne_true_val] at hi
          have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hi (hst.mp x).2
          simp [EchoCause, E2E.echoes, absReplyExpectation, this]
        · rename_i hi
          rw [bne_true_val, not_not] at hi
          have hst' := hst.mpr ⟨hc, hi⟩
          step as ⟨f, hf⟩
          simp only [rowOf, Prod.mk.injEq] at hf
          step as ⟨st, hstat⟩
          simp only [up_core.status.UStatusCode.impl.raw_code, bind_ok]
          have hstat' : st.val = (E2E.field (oct v.frame_octets) 30 2 : Int) := by
            rw [hstat, hf.2.1]
          split
          · rename_i hx
            have hne : (E2E.field (oct v.frame_octets) 30 2 : Int) ≠ e.outer_commstatus.raw.val := by
              rw [← hstat']; intro x
              rw [bne_iff_ne] at hx
              exact hx ((IScalar.eq_equiv _ _).mpr x)
            simp [EchoCause, E2E.echoes, absReplyExpectation, hne]
          · rename_i hx
            have heq : (E2E.field (oct v.frame_octets) 30 2 : Int) = e.outer_commstatus.raw.val := by
              rw [← hstat']
              simp only [bne_iff_ne, ne_eq, not_not] at hx
              rw [hx]
            simp [E2E.echoes, absReplyExpectation, h', hst', heq]

theorem result_is_ok_eq {α β : Type} (r : core.result.Result α β) :
    core.result.Result.is_ok r = ok (match r with | .Ok _ => true | .Err _ => false) := by
  cases r <;> rfl

@[step]
theorem check_method_fields_spec (kind : profile1.FrameKind) (f : Slice U8) :
    profile1.check_method_fields kind f ⦃ b => b = E2E.methodOK (absFrameKind kind) (oct f) ⦄ := by
  unfold profile1.check_method_fields
  cases kind
  · simp [absFrameKind, E2E.methodOK]
  · simp only [absFrameKind, E2E.methodOK]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split_ifs with h1
    · step as ⟨c, hc⟩
      split_ifs with h2
      · step as ⟨d, hd⟩
        simp_all [UScalar.eq_equiv]
      · simp_all [UScalar.eq_equiv]
    · simp_all [UScalar.eq_equiv]
  · simp only [absFrameKind, E2E.methodOK]
    step as ⟨a, ha⟩
    split_ifs with h1
    · step as ⟨c, hc⟩
      split_ifs with h2
      · have h1' : E2E.field (oct f) 28 1 = 3 := by rw [UScalar.eq_equiv] at h1; simpa [ha] using h1
        have h2' : E2E.field (oct f) 33 7 = 0 := by rw [UScalar.eq_equiv] at h2; simpa [hc] using h2
        step as ⟨rf, hrf⟩
        simp only [rowOf, Prod.mk.injEq] at hrf
        obtain ⟨e1, e2, e3⟩ := hrf
        step as ⟨r, hr⟩
        rw [e1, e2, e3] at hr
        rw [result_is_ok_eq]
        rcases r with o | e
        · have := (tuple_eq_check _ _ _).mpr hr.1
          simp [h1', h2', this]
        · obtain ⟨se, _, hse⟩ := hr
          have : E2E.responseTuple (E2E.field (oct f) 29 1) (E2E.field (oct f) 30 2) (E2E.field (oct f) 32 1) = false := by
            rw [Bool.eq_false_iff, ne_eq, tuple_eq_check, hse]; simp
          simp [this]
      · simp_all [UScalar.eq_equiv]
    · simp_all [UScalar.eq_equiv]

theorem check_integrity_spec (k : profile1.FrameKind) (c : profile1.CoveredFrame) :
    profile1.E2eProfile1.impl.check_integrity k c ⦃ r =>
      match r with
      | .Ok () => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = true
      | .Err e => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = false ∧
          absFault? e = some .corrupt ⦄ := by
  obtain ⟨f, payload⟩ := c
  unfold profile1.E2eProfile1.impl.check_integrity
  simp only
  have hlen : (oct f).length = f.val.length := by simp [oct]
  step as ⟨h, hh⟩
  split
  · rename_i h1
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    simp [E2E.integrity, hlen, this, absFault?]
  · rename_i h1
    have hle : E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨a64, ha64⟩
    step as ⟨l64, hl64⟩
    have ha64' : a64.val = E2E.field (oct f) 4 4 := by
      have hlt := field_lt (oct f) 4 4
      rw [ha64, ha, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)]
    have hl64' : l64.val = f.val.length := by simpa using hl64
    split
    · rename_i h2
      rw [bne_true_val] at h2
      have : E2E.field (oct f) 4 4 ≠ f.val.length := by rw [← ha64', ← hl64']; exact h2
      simp [E2E.integrity, hlen, this, absFault?]
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      have h2' : E2E.field (oct f) 4 4 = f.val.length := by rw [← ha64', ← hl64']; exact h2
      step with check_method_fields_spec as ⟨b, hb⟩
      split
      · rename_i h3
        step as ⟨o, ho⟩
        simp only [core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get]
        have hof : o.val ≤ f.length := by simp; omega
        simp only [hof, ↓reduceIte, bind_ok]
        step with crc_compute_pair_spec as ⟨r, hr⟩
        step with read_crc_spec as ⟨t, ht⟩
        rw [oct_take f o.val hof, ho] at hr
        have hcrc : r.val = (E2E.crc (List.take (E2E.headerSize (absFrameKind k) - 8) (oct f) ++ oct payload)).toNat := by
          rw [← hr]; rfl
        have hint : E2E.integrity (absFrameKind k) (oct f) (oct payload) true = decide (r.val = t.val) := by
          simp only [E2E.integrity, hlen, hle, h2', ← hb, h3, hcrc, ht]; simp
        split
        · rename_i h4
          simp only [WP.spec_ok, hint, h4, decide_true]
        · rename_i h4
          have : r.val ≠ t.val := fun e => h4 ((UScalar.eq_equiv _ _).mpr e)
          simp [hint, this, absFault?]
      · rename_i h3; simp [E2E.integrity, ← hb, h3, absFault?]

theorem contains_data_id_loop_spec (declared : Slice data_id.DataId) (target : data_id.DataId) :
    ∀ (k : Nat) (i : Usize), declared.val.length - i.val = k →
      profile1.contains_data_id_loop i declared target
        ⦃ b => b = decide (target.raw.val ∈ (declared.val.drop i.val).map fun d => d.raw.val) ⦄
  | 0, i, hk => by
    have hi : declared.val.length ≤ i.val := by omega
    rw [profile1.contains_data_id_loop, loop.eq_1]
    simp [profile1.contains_data_id_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le hi]
  | k + 1, i, hk => by
    have hi : i.val < declared.val.length := by omega
    rw [profile1.contains_data_id_loop, loop.eq_1]
    simp only [profile1.contains_data_id_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    split
    · rename_i h
      have hval : (declared.val[i.val]).raw.val = target.raw.val := congrArg UScalar.val h
      simp only [bind_ok, WP.spec_ok]
      rw [List.drop_eq_getElem_cons hi, List.map_cons, hval]
      simp
    · rename_i h
      have hn := usize_succ i declared.val.length hi (slice_len_le_max declared)
      have recStep := contains_data_id_loop_spec declared target k (core.num.Usize.saturating_add i 1#usize) (by omega)
      rw [hn] at recStep
      simp only [profile1.contains_data_id_loop, profile1.contains_data_id_loop.body, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        lift, bind_ok] at recStep
      simp only [lift, bind_ok]
      apply WP.spec_mono recStep
      intro y hy
      have hne : (declared.val[i.val]).raw.val ≠ target.raw.val := fun e => h ((UScalar.eq_equiv _ _).mpr e)
      rw [hy]; simp only [decide_eq_decide]
      have e : List.drop i.val (List.map (fun d : data_id.DataId => d.raw.val) declared.val) =
          (declared.val[i.val]).raw.val :: List.drop (i.val + 1) (List.map (fun d : data_id.DataId => d.raw.val) declared.val) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
      rw [List.map_drop, List.map_drop, e]
      simp [Ne.symm hne]

@[step]
theorem contains_data_id_spec (declared : Slice data_id.DataId) (target : data_id.DataId) :
    profile1.contains_data_id declared target
      ⦃ b => b = decide (target.raw.val ∈ declared.val.map fun d => d.raw.val) ⦄ := by
  simpa using contains_data_id_loop_spec declared target _ 0#usize rfl

/-- Exact error-branch bijection for `classify_id`: rules out send-only false rejections on valid inputs. -/
@[step]
theorem classify_id_spec (expected : data_id.DataId) (declared : Slice data_id.DataId) (wire_id : data_id.DataId) :
    profile1.E2eProfile1.impl.classify_id expected declared wire_id ⦃ r =>
      match r with
      | .Ok () => E2E.classifyID (absNumbers expected declared) wire_id.raw.val = none
      | .Err e => ∃ f, absFault? e = some f ∧
          E2E.classifyID (absNumbers expected declared) wire_id.raw.val = some f ⦄ := by
  unfold profile1.E2eProfile1.impl.classify_id
  step with contains_data_id_spec as ⟨b, hb⟩
  split
  · rename_i h
    rw [hb] at h
    have hm : wire_id.raw.val ∈ declared.val.map (fun d => d.raw.val) := of_decide_eq_true h
    split
    · rename_i h2
      rw [bne_true_val] at h2
      simp only [WP.spec_ok]
      exact ⟨.identityMismatch, rfl, by simp [E2E.classifyID, absNumbers, hm, h2]⟩
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hm
      have hnall : ¬ ∀ y ∈ declared.val, ¬ y.raw.val = wire_id.raw.val := fun hall => hall x hx hxv
      simp [E2E.classifyID, absNumbers, h2]
      exact ⟨x, hx, hxv.trans h2⟩
  · rename_i h
    rw [hb] at h
    have hm : wire_id.raw.val ∉ declared.val.map (fun d => d.raw.val) := of_decide_eq_false (by simpa using h)
    simp only [WP.spec_ok]
    exact ⟨.undeclaredID, rfl, by simp [E2E.classifyID, absNumbers, hm]⟩

/-- Exact error-branch bijection for `verify_serialized`: `Ok` iff the spec finds no fault, and then
the view is this frame and kind; `Err e` iff `absFault? e` is the spec's fault. -/
@[step]
theorem verify_serialized_spec (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) :
    profile1.E2eProfile1.impl.verify_serialized k expected declared f ⦃ r =>
      match r with
      | .Ok v =>
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = none ∧
          v.frame_octets = f ∧ v.header_kind = k
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = some fault ⦄ := by
  unfold profile1.E2eProfile1.impl.verify_serialized
  step as ⟨h, hh⟩
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · rename_i hle
    simp only [bind_ok]
    step with check_integrity_spec as ⟨r0, hr0⟩
    rw [oct_drop, hh] at hr0
    rcases r0 with _ | err
    · simp only at hr0 ⊢
      step as ⟨wid, hwid⟩
      step with classify_id_spec as ⟨r, hr⟩
      rw [hwid] at hr
      rcases r with _ | err
      · simp only at hr
        simp only [WP.spec_ok, and_self, and_true]
        simpa [E2E.verifySerialized, hr0] using hr
      · obtain ⟨fault, hfault, hspec⟩ := hr
        simp only [WP.spec_ok]
        exact ⟨fault, hfault, by simpa [E2E.verifySerialized, hr0] using hspec⟩
    · obtain ⟨h1, h2⟩ := hr0
      simp only [WP.spec_ok]
      exact ⟨.corrupt, h2, by simp [E2E.verifySerialized, h1]⟩
  · rename_i hle
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at hle ⊢; omega
    simp only [bind_ok, WP.spec_ok]
    exact ⟨.corrupt, rfl, by simp [E2E.verifySerialized, E2E.integrity, this, oct]⟩

/-- What the type `VerifiedPayload` stands for. `verify_serialized` is its only constructor. -/
def VerifiedWF (v : profile1.VerifiedPayload) : Prop :=
  ∃ n, E2E.verifySerialized (absFrameKind v.header_kind) n (oct v.frame_octets) = none

theorem verified_integrity {v : profile1.VerifiedPayload} (h : VerifiedWF v) :
    E2E.integrity (absFrameKind v.header_kind) (oct v.frame_octets)
      ((oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind))) true = true := by
  obtain ⟨n, hn⟩ := h
  unfold E2E.verifySerialized at hn
  split at hn
  · assumption
  · simp at hn

/-- The unreachable arms of `payload` and `reply_outcome` really are unreachable. -/
theorem verified_header_present {v : profile1.VerifiedPayload} (h : VerifiedWF v) :
    E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
  have := verified_integrity h
  simp only [E2E.integrity, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1

theorem verified_row_legal {v : profile1.VerifiedPayload} (h : VerifiedWF v)
    (hk : absFrameKind v.header_kind = .response) :
    E2E.responseTuple (E2E.field (oct v.frame_octets) 29 1) (E2E.field (oct v.frame_octets) 30 2)
      (E2E.field (oct v.frame_octets) 32 1) = true := by
  have := verified_integrity h
  simp only [E2E.integrity, Bool.and_eq_true] at this
  have hm := this.1.1.2
  rw [hk] at hm
  simp only [E2E.methodOK, Bool.and_eq_true] at hm
  exact hm.2

theorem header_crc_spec (octets : Array U8 48#usize) (front_len : Usize) (payload : Slice U8)
    (hle : front_len.val ≤ 48) :
    profile1.header_crc octets front_len payload
      ⦃ c => c.bv = E2E.crc ((octA octets).take front_len.val ++ oct payload) ⦄ := by
  unfold profile1.header_crc
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have h48 : front_len.val ≤ (Array.to_slice octets).length := by simp [Array.to_slice]; omega
  simp only [h48, ↓reduceIte, bind_ok]
  step with crc_compute_pair_spec as ⟨c, hc⟩
  rwa [oct_take _ _ h48, oct_to_slice] at hc

theorem seal_header_spec (octets : Array U8 48#usize) (kind : profile1.FrameKind) (payload : Slice U8)
    (front : Bytes) (hfl : front.length = E2E.headerSize (absFrameKind kind) - 8)
    (hoct : octA octets = front ++ List.replicate (48 - front.length) 0) :
    profile1.seal_header { raw_octets := octets, header_kind := kind } payload ⦃ ph =>
      ph.header_kind = kind ∧
      absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat ⦄ := by
  unfold profile1.seal_header
  dsimp only
  have hhs_le : E2E.headerSize (absFrameKind kind) ≤ 48 := headerSize_le_48 kind
  have hhs_ge : 8 ≤ E2E.headerSize (absFrameKind kind) := by cases kind <;> decide
  step with frame_kind_crc_offset_spec kind as ⟨front_len, hfront_len⟩
  have hfl_eq : front_len.val = front.length := by omega
  step with header_crc_spec octets front_len payload (by omega) as ⟨c, hc⟩
  have htake : (octA octets).take front_len.val = front := by
    rw [hoct, hfl_eq, List.take_left' rfl]
  rw [htake] at hc
  step with encode_u64_big_endian_spec c as ⟨tag, htag⟩
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hs' : oct (Array.to_slice octets) = front ++ List.replicate (48 - front.length) 0 := by
    rw [oct_to_slice, hoct]
  have htlen : (Array.to_slice tag).val.length = 8 := by simp [Array.to_slice]
  step with write_append (Array.to_slice octets) (Array.to_slice tag) front_len front (48 - front.length) hs' hfl_eq (by omega) as ⟨s2, hs2⟩
  rw [oct_to_slice, htlen] at hs2
  have htag_oct : octA tag = writeBE 8 (E2E.crc (front ++ oct payload)).toNat := by
    rw [octA, htag, map_bv_mk8]
    change writeBE 8 c.bv.toNat = _; rw [hc]
  rw [htag_oct] at hs2
  simp only [absProtectedHeader]
  have hlen2 : s2.val.length = 48 := len_of_oct octets s2 (front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat)
    (48 - front.length - 8) hs2 (by simp [writeBE_8]; omega)
  rw [octA_from_slice _ _ hlen2, hs2]
  have hfl8 : (front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat).length = E2E.headerSize (absFrameKind kind) := by
    simp [writeBE_8]; omega
  rw [List.take_left' hfl8]

/-- The 24 octets that `write_common` writes. -/
def commonFront (id : data_id.DataId) (extent : Nat) (s : stamp.SequenceStamp) : Bytes :=
  writeBE 4 id.raw.val ++ writeBE 4 extent ++ writeBE 6 s.counter.raw.val ++ writeBE 10 s.incarnation.raw.val

theorem commonFront_length (id : data_id.DataId) (extent : Nat) (s : stamp.SequenceStamp) :
    (commonFront id extent s).length = 24 := by
  simp [commonFront, writeBE_4, writeBE_6, writeBE_10]

/-- The spec origin of a stamp: the incarnation splits into start time and entropy. -/
def absOrigin (id : data_id.DataId) (s : stamp.SequenceStamp) : E2E.Origin :=
  ⟨id.raw.bv, BitVec.ofNat 48 s.counter.raw.val, BitVec.ofNat 48 (s.incarnation.raw.val / 2 ^ 32),
    BitVec.ofNat 32 (s.incarnation.raw.val % 2 ^ 32)⟩

theorem common_eq (id : data_id.DataId) (extent : Nat) (s : stamp.SequenceStamp) (h : extent < 2 ^ 32) :
    E2E.common (absOrigin id s) (BitVec.ofNat 32 extent) = commonFront id extent s := by
  have h6 : ∀ n, writeBE 6 (n % 2 ^ 48) = writeBE 6 n := fun n => writeBE_mod 6 n
  simp only [E2E.common, absOrigin, commonFront, BitVec.toNat_ofNat, UScalar.bv_toNat, h6,
    Nat.mod_eq_of_lt h, Nat.mod_mod, writeBE_incarnation s.incarnation.raw.val, List.append_assoc]

@[step]
theorem write_common_spec (id : data_id.DataId) (extent : U32) (s : stamp.SequenceStamp) :
    profile1.write_common (Array.repeat 48#usize 0#u8) id extent s ⦃ r =>
      octA r = commonFront id extent.val s ++ List.replicate 24 0 ⦄ := by
  unfold profile1.write_common
  simp only [lift, bind_ok, Array.to_slice_mut, Std.uncurry]
  have h0 : octA (Array.repeat 48#usize 0#u8) = [] ++ List.replicate 48 0 := by
    simp [octA, Array.repeat_val]
  step with encode_u32_big_endian_spec id.raw as ⟨idb, hidb⟩
  have hidb_oct : octA idb = writeBE 4 id.raw.val := by rw [octA, hidb, map_bv_mk8]
  step with write_append (Array.to_slice (Array.repeat 48#usize 0#u8)) (Array.to_slice idb) 0#usize [] 48
    (by rw [oct_to_slice, h0]) rfl (by simp [Array.to_slice]) as ⟨s2, hs2⟩
  rw [oct_to_slice, hidb_oct] at hs2
  set oct1 := (Array.repeat 48#usize 0#u8).from_slice s2
  have h1 : octA oct1 = writeBE 4 id.raw.val ++ List.replicate 44 0 := by
    have hl : s2.val.length = 48 := len_of_oct (Array.repeat 48#usize 0#u8) s2 _ _ hs2 (by simp [writeBE_4])
    rw [octA_from_slice _ _ hl, hs2]; simp [Array.to_slice]
  step with encode_u32_big_endian_spec as ⟨a, ha⟩
  have ha_oct : octA a = writeBE 4 extent.val := by rw [octA, ha, map_bv_mk8]
  step with write_append (Array.to_slice oct1) (Array.to_slice a) 4#usize (writeBE 4 id.raw.val) 44
    (by rw [oct_to_slice, h1]) (by simp [writeBE_4]) (by simp [Array.to_slice]) as ⟨s5, hs5⟩
  rw [oct_to_slice, ha_oct] at hs5
  set W1 := writeBE 4 id.raw.val ++ writeBE 4 extent.val with hW1
  set oct2 := oct1.from_slice s5
  have h2 : octA oct2 = W1 ++ List.replicate 40 0 := by
    have hl : s5.val.length = 48 := len_of_oct oct1 s5 _ _ hs5 (by simp [W1, writeBE_4])
    rw [octA_from_slice _ _ hl, hs5]; simp [Array.to_slice, W1]
  step with encode_u48_big_endian_spec s.counter.raw as ⟨a1, ha1⟩
  have ha1_oct : octA a1 = writeBE 6 s.counter.raw.val := by rw [octA, ha1, map_bv_mk8]
  step with write_append (Array.to_slice oct2) (Array.to_slice a1) 8#usize W1 40
    (by rw [oct_to_slice, h2]) (by simp [W1, writeBE_4]) (by simp [Array.to_slice]) as ⟨s8, hs8⟩
  rw [oct_to_slice, ha1_oct] at hs8
  set W2 := W1 ++ writeBE 6 s.counter.raw.val with hW2
  set oct3 := oct2.from_slice s8
  have h3 : octA oct3 = W2 ++ List.replicate 34 0 := by
    have hl : s8.val.length = 48 := len_of_oct oct2 s8 _ _ hs8 (by simp [W2, W1, writeBE_4, writeBE_6])
    rw [octA_from_slice _ _ hl, hs8]; simp [Array.to_slice, W2]
  step with encode_u80_big_endian_spec s.incarnation.raw as ⟨a2, ha2⟩
  have ha2_oct : octA a2 = writeBE 10 s.incarnation.raw.val := by rw [octA, ha2, map_bv_mk8]
  step with write_append (Array.to_slice oct3) (Array.to_slice a2) 14#usize W2 34
    (by rw [oct_to_slice, h3]) (by simp [W2, W1, writeBE_4, writeBE_6]) (by simp [Array.to_slice]) as ⟨s11, hs11⟩
  rw [oct_to_slice, ha2_oct] at hs11
  have hl : s11.val.length = 48 :=
    len_of_oct oct3 s11 _ _ hs11 (by simp [writeBE_4, writeBE_6, writeBE_10])
  rw [octA_from_slice _ _ hl, hs11]
  simp [Array.to_slice, commonFront]

@[step]
theorem frame_extent_spec (k : profile1.FrameKind) (n : Usize) :
    profile1.frame_extent k n ⦃ r =>
      match r with
      | some e => e.val = E2E.headerSize (absFrameKind k) + n.val ∧ e.val < 2 ^ 32
      | none => 2 ^ 32 ≤ E2E.headerSize (absFrameKind k) + n.val ⦄ := by
  unfold profile1.frame_extent
  step as ⟨h, hh⟩
  step as ⟨h64, hh64⟩
  step as ⟨n64, hn64⟩
  simp only [lift, bind_ok]
  have hu32 : (profile1.MAX_EXTENT).val = 2 ^ 32 - 1 := max_extent_val
  have h64max : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by scalar_tac
  have hv : (core.num.U64.saturating_add h64 n64).val =
      min (2 ^ 64 - 1) (E2E.headerSize (absFrameKind k) + n.val) := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val, h64max, hh64, hh, hn64]
  split
  · rename_i hg
    have hg' : (core.num.U64.saturating_add h64 n64).val > (profile1.MAX_EXTENT).val := hg
    rw [hv, hu32] at hg'
    simp only [WP.spec_ok]; omega
  · rename_i hg
    have hg' : ¬ (core.num.U64.saturating_add h64 n64).val > (profile1.MAX_EXTENT).val := hg
    rw [hv, hu32] at hg'
    step as ⟨e, he⟩
    have hex : (core.num.U64.saturating_add h64 n64).val = E2E.headerSize (absFrameKind k) + n.val := by
      omega
    have hev : e.val = E2E.headerSize (absFrameKind k) + n.val := by
      rw [he, hex]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hev, by omega⟩

theorem protect_origin_spec (kind : profile1.OriginKind) (origin_id : data_id.DataId)
    (s : stamp.SequenceStamp) (payload : Slice U8) :
    profile1.E2eProfile1.impl.protect_origin kind origin_id s payload ⦃ r =>
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_origin
  step as ⟨hk, hk1, hk2⟩
  have hsize : E2E.headerSize (absFrameKind hk) = if isRequest kind then 48 else 32 := by
    rw [hk2]; cases isRequest kind <;> rfl
  have hplen : payload.len.val = payload.val.length := by simp
  step as ⟨o, ho⟩
  rw [hsize, hplen] at ho
  set extent := (if isRequest kind then 48 else 32) + payload.val.length with hextDef
  rcases o with _ | e
  · simp only at ho
    simp only [WP.spec_ok, ge_iff_le, ho, ↓reduceIte]
  · obtain ⟨he, hlt⟩ := ho
    have hge : ¬ extent ≥ 2 ^ 32 := by omega
    simp only [hge, ↓reduceIte]
    step as ⟨a1, ha1⟩
    rw [he] at ha1
    have hcommon := common_eq origin_id extent s (by omega)
    set W4 := commonFront origin_id extent s
    have hW4l : W4.length = 24 := commonFront_length _ _ _
    clear_value W4
    cases kind
    · simp only [isRequest, Bool.false_eq_true, ↓reduceIte, bind_ok] at hk1 ⊢
      subst hk1
      have hfront : E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) false = W4 := by
        simp [E2E.originHeader, hcommon]
      step with seal_header_spec a1 .Topic payload W4
        (by simp [hW4l, absFrameKind, E2E.headerSize]) (by rw [ha1, hW4l]) as ⟨ph, hknd, habs⟩
      exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩
    · simp only [isRequest, ↓reduceIte, lift, bind_ok, Array.to_slice_mut, Std.uncurry] at hk1 ⊢
      subst hk1
      step with encode_u32_big_endian_spec origin_id.raw as ⟨idb, hidb⟩
      have hidb_oct : octA idb = writeBE 4 origin_id.raw.val := by rw [octA, hidb, map_bv_mk8]
      step with write_append (Array.to_slice a1) (Array.to_slice idb) 24#usize W4 24
        (by rw [oct_to_slice, ha1]) (by simp [hW4l]) (by simp [Array.to_slice]) as ⟨s17, hs17⟩
      rw [oct_to_slice, hidb_oct] at hs17
      set W5 := W4 ++ writeBE 4 origin_id.raw.val with hW5
      have hW5l : W5.length = 28 := by simp [W5, hW4l, writeBE_4]
      clear_value W5
      have hid4 : (Array.to_slice idb).val.length = 4 := by simp [Array.to_slice]
      rw [hid4] at hs17
      set oct6 := a1.from_slice s17
      have h6 : octA oct6 = W5 ++ List.replicate 20 0 := by
        have hl : s17.val.length = 48 := len_of_oct a1 s17 _ _ hs17 (by simp [hW5l])
        rw [octA_from_slice _ _ hl, hs17]
      step with write_append (Array.to_slice oct6) (Array.to_slice (Array.make 1#usize [2#u8])) 28#usize W5 20
        (by rw [oct_to_slice, h6]) (by simp [hW5l]) (by simp [Array.to_slice, Array.make]) as ⟨s20, hs20⟩
      rw [oct_singleton] at hs20
      have h1s : (Array.to_slice (Array.make 1#usize [2#u8])).val.length = 1 := by simp [Array.to_slice, Array.make]
      rw [h1s] at hs20
      set W6 := W5 ++ [(2 : Octet)] ++ List.replicate 11 0 with hW6
      set oct7 := oct6.from_slice s20
      have hW6l : W6.length = 40 := by simp [W6, hW5l]
      have h7 : octA oct7 = W6 ++ List.replicate (48 - W6.length) 0 := by
        have hl : s20.val.length = 48 := len_of_oct oct6 s20 _ _ hs20 (by simp [hW5l])
        rw [octA_from_slice _ _ hl, hs20, hW6l]
        simp only [W6, List.append_assoc, show (20 : Nat) - 1 = 11 + 8 from rfl,
          show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]
        rfl
      have hfront : E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) true = W6 := by
        simp only [E2E.originHeader, hcommon, ↓reduceIte, W6, hW5, List.append_assoc]
        simp only [absOrigin, UScalar.bv_toNat]
      step with seal_header_spec oct7 .Request payload W6
        (by simp [hW6l, absFrameKind, E2E.headerSize]) h7 as ⟨ph, hknd, habs⟩
      exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩

/-- Spec reply prefix helper directly matching `E2E.replyHeader`. -/
def specReplyFront (r : response.ReplyDescriptor) (extent : Nat) : Bytes :=
  commonFront r.server_id extent r.sent_stamp ++ writeBE 4 r.client_id.raw.val ++
    [3, BitVec.ofNat 8 (outcomeRow r.outcome).1] ++ writeBE 2 (outcomeRow r.outcome).2.1 ++
    [BitVec.ofNat 8 (outcomeRow r.outcome).2.2] ++ List.replicate 7 0

/-- What the types of `ReplyDescriptor`'s fields guarantee. -/
def ReplyWF (r : response.ReplyDescriptor) : Prop := StampWF r.sent_stamp ∧ OutcomeWF r.outcome

/-- The spec status of an outcome. -/
def outcomeStatus : response.ReplyOutcome → UCode
  | .Value => .ok
  | .Failed c => absUCode c.refused_code
  | .FinalRefusal _ | .AdvisoryRefusal _ => .aborted

/-- The spec reply that a descriptor describes. -/
def absReply (r : response.ReplyDescriptor) : E2E.Reply :=
  ⟨r.server_id.raw.val, r.client_id.raw.val, absStamp r.sent_stamp, (outcomeRow r.outcome).1,
    outcomeStatus r.outcome, (outcomeRow r.outcome).2.2⟩

theorem outcomeStatus_toNat (o : response.ReplyOutcome) : (outcomeStatus o).toNat = (outcomeRow o).2.1 := by
  cases o <;> rfl

theorem specReplyFront_eq_replyHeader (r : response.ReplyDescriptor) (extent : Nat)
    (hext : extent < 2 ^ 32) (hw : ReplyWF r) :
    E2E.replyHeader (absReply r) extent = .ok (specReplyFront r extent) := by
  obtain ⟨⟨hc, hi⟩, ho⟩ := hw
  unfold CounterWF at hc
  unfold IncarnationWF at hi
  have hsrv : r.server_id.raw.val < 2 ^ 32 := r.server_id.raw.hBounds
  have hcli : r.client_id.raw.val < 2 ^ 32 := r.client_id.raw.hBounds
  simp only [E2E.replyHeader, E2E.Reply.checkFields, absReply, absStamp, outcomeStatus_toNat,
    outcomeRow_legal _ ho,
    show ¬ (extent ≥ 2 ^ 32) by omega, show ¬ (r.server_id.raw.val ≥ 2 ^ 32) by omega,
    show ¬ (r.client_id.raw.val ≥ 2 ^ 32) by omega,
    show ¬ (r.sent_stamp.counter.raw.val ≥ 2 ^ 48) by omega,
    show ¬ (r.sent_stamp.incarnation.raw.val ≥ 2 ^ 80) by omega, ↓reduceIte]
  rfl

theorem protect_reply_spec (reply : response.ReplyDescriptor) (payload : Slice U8) :
    profile1.E2eProfile1.impl.protect_reply reply payload ⦃ r =>
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat) ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_reply
  have hplen : payload.len.val = payload.val.length := by simp
  simp only
  step as ⟨o, ho⟩
  simp only [absFrameKind, E2E.headerSize, hplen] at ho
  set extent := 48 + payload.val.length with hextDef
  rcases o with _ | e
  · simp only at ho
    simp only [WP.spec_ok, ge_iff_le, ho, ↓reduceIte]
  · obtain ⟨he, hlt⟩ := ho
    have hge : ¬ extent ≥ 2 ^ 32 := by omega
    simp only [hge, ↓reduceIte]
    step with reply_outcome_to_fields_spec as ⟨fields, hfields⟩
    step as ⟨a1, ha1⟩
    rw [he] at ha1
    set W3 := commonFront reply.server_id extent reply.sent_stamp with hW3
    have hW3l : W3.length = 24 := commonFront_length _ _ _
    clear_value W3
    simp only [lift, bind_ok, Array.to_slice_mut, Std.uncurry]
    step with encode_u32_big_endian_spec reply.client_id.raw as ⟨a4, ha4⟩
    have ha4_oct : octA a4 = writeBE 4 reply.client_id.raw.val := by rw [octA, ha4, map_bv_mk8]
    step with write_append (Array.to_slice a1) (Array.to_slice a4) 24#usize W3 24
      (by rw [oct_to_slice, ha1]) (by simp [hW3l]) (by simp [Array.to_slice]) as ⟨s14, hs14⟩
    rw [oct_to_slice, ha4_oct] at hs14
    have h4len : (Array.to_slice a4).val.length = 4 := by simp [Array.to_slice]
    rw [h4len] at hs14
    set W4 := W3 ++ writeBE 4 reply.client_id.raw.val with hW4
    have hW4l : W4.length = 28 := by simp [W4, hW3l, writeBE_4]
    clear_value W4
    step with encode_u16_big_endian_spec fields.status as ⟨a5, ha5⟩
    step as ⟨st0, hst0⟩
    step as ⟨st1, hst1⟩
    set oct5 := a1.from_slice s14
    have h5 : octA oct5 = W4 ++ List.replicate 20 0 := by
      have hl : s14.val.length = 48 := len_of_oct a1 s14 _ _ hs14 (by simp [hW4l])
      rw [octA_from_slice _ _ hl, hs14]
    have h5arr : oct (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal])) =
        [3, BitVec.ofNat 8 fields.result.val] ++ writeBE 2 fields.status.val ++ [BitVec.ofNat 8 fields.refusal.val] := by
      have hst0_bv : st0.bv = BitVec.ofNat 8 (fields.status.val / 256) := by
        have h0 := get_bv_of a5 _ ha5 0 (by simp)
        rw [hst0, h0]; simp [writeBE_2]
      have hst1_bv : st1.bv = BitVec.ofNat 8 fields.status.val := by
        have h1 := get_bv_of a5 _ ha5 1 (by simp)
        rw [hst1, h1]; simp [writeBE_2]
      have hr_bv : fields.result.bv = BitVec.ofNat 8 fields.result.val := by
        apply BitVec.eq_of_toNat_eq; simp
      have hrf_bv : fields.refusal.bv = BitVec.ofNat 8 fields.refusal.val := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [oct_to_slice]
      simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
        hst0_bv, hst1_bv, hr_bv, hrf_bv, writeBE_2, List.cons_append, List.nil_append]
      rfl
    have h5len : (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal])).val.length = 5 := by
      simp [Array.to_slice, Array.make]
    step with write_append (Array.to_slice oct5) (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal]))
      28#usize W4 20 (by rw [oct_to_slice, h5]) (by simp [hW4l]) (by rw [h5len]; omega) as ⟨s17, hs17⟩
    rw [h5arr, h5len] at hs17
    have hf1 : fields.result.val = (outcomeRow reply.outcome).1 := congrArg Prod.fst hfields
    have hf2 : fields.status.val = (outcomeRow reply.outcome).2.1 := congrArg (fun p => p.2.1) hfields
    have hf3 : fields.refusal.val = (outcomeRow reply.outcome).2.2 := congrArg (fun p => p.2.2) hfields
    rw [hf1, hf2, hf3] at hs17
    have hfl : (specReplyFront reply extent).length = 40 := by
      simp [specReplyFront, commonFront_length, writeBE_4, writeBE_2]
    set oct6 := oct5.from_slice s17
    have h6 : octA oct6 = specReplyFront reply extent ++ List.replicate (48 - (specReplyFront reply extent).length) 0 := by
      have hl : s17.val.length = 48 := len_of_oct oct5 s17 _ _ hs17 (by simp [hW4l, writeBE_2])
      rw [octA_from_slice _ _ hl, hs17, hfl]
      simp only [specReplyFront, hW4, ← hW3, List.append_assoc, show (20 : Nat) - 5 = 7 + 8 from rfl,
        show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]
    step with seal_header_spec oct6 .Response payload (specReplyFront reply extent)
      (by simp [hfl, absFrameKind, E2E.headerSize]) h6 as ⟨ph, hknd, habs⟩
    exact ⟨ph, rfl, hknd, fun hw => ⟨_, specReplyFront_eq_replyHeader reply extent (by omega) hw, habs⟩⟩

/-- Wire `UCode` reported by `E2eError::to_status_code` (always non-OK). -/
def absErrorCode : profile1.E2eError → UCode
  | .Corrupt => .dataLoss
  | .UndeclaredId => .permissionDenied
  | .IdentityMismatch => .invalidArgument
  | .ExtentOverflow => .outOfRange
  | .CounterOutOfRange => .outOfRange
  | .StartOutOfRange => .outOfRange
  | .IncarnationOutOfRange => .outOfRange
  | .InvalidResultCode => .invalidArgument
  | .InvalidStatusCode => .invalidArgument
  | .InvalidRefusalCode => .invalidArgument
  | .InvalidSpan => .invalidArgument

theorem absErrorCode_ne_ok (e : profile1.E2eError) : absErrorCode e ≠ .ok := by
  cases e <;> decide

@[step]
theorem ustatus_from_code_spec (c : up_core.status.UCode) :
    up_core.status.UStatusCode.impl.from_code c ⦃ sc =>
      sc.raw.val = ((absUCode c).toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.from_code
  step as ⟨i, hi⟩
  exact hi

@[step]
theorem ustatus_invalid_argument_spec :
    up_core.status.UStatusCode.impl.INVALID_ARGUMENT ⦃ sc =>
      sc.raw.val = (UCode.invalidArgument.toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.INVALID_ARGUMENT
  exact ustatus_from_code_spec .InvalidArgument

@[step]
theorem ustatus_permission_denied_spec :
    up_core.status.UStatusCode.impl.PERMISSION_DENIED ⦃ sc =>
      sc.raw.val = (UCode.permissionDenied.toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.PERMISSION_DENIED
  exact ustatus_from_code_spec .PermissionDenied

@[step]
theorem ustatus_out_of_range_spec :
    up_core.status.UStatusCode.impl.OUT_OF_RANGE ⦃ sc =>
      sc.raw.val = (UCode.outOfRange.toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.OUT_OF_RANGE
  exact ustatus_from_code_spec .OutOfRange

@[step]
theorem ustatus_data_loss_spec :
    up_core.status.UStatusCode.impl.DATA_LOSS ⦃ sc =>
      sc.raw.val = (UCode.dataLoss.toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.DATA_LOSS
  exact ustatus_from_code_spec .DataLoss

@[step]
theorem e2e_error_to_status_code_spec (e : profile1.E2eError) :
    profile1.E2eError.impl.to_status_code e ⦃ sc =>
      sc.raw.val = ((absErrorCode e).toNat : Int) ∧ sc.raw.val ≠ 0 ⦄ := by
  cases e <;>
    simp only [profile1.E2eError.impl.to_status_code, absErrorCode,
      up_core.status.UStatusCode.impl.DATA_LOSS,
      up_core.status.UStatusCode.impl.PERMISSION_DENIED,
      up_core.status.UStatusCode.impl.INVALID_ARGUMENT,
      up_core.status.UStatusCode.impl.OUT_OF_RANGE,
      up_core.status.UStatusCode.impl.from_code,
      up_core.status.UCode.impl.to_i32, bind_ok, WP.spec_ok, UCode.toNat] <;>
    decide

/-! ### Multi-span Profile 1 coverage, protection, and verification -/

/-- Whether `spans` are in ascending non-overlapping order within `bs` starting at `cursor`. -/
def spansValid (bs : Bytes) : Nat → List profile1.CoveredSpan → Bool
  | _, [] => true
  | cursor, s :: rest =>
    decide (cursor ≤ s.offset.val ∧ s.offset.val + s.len.val ≤ bs.length) &&
      spansValid bs (s.offset.val + s.len.val) rest

/-- Concatenation of the covered span slices of `bs` in order (padding bytes outside spans excluded). -/
def coveredSpansBytes (bs : Bytes) (spans : List profile1.CoveredSpan) : Bytes :=
  spans.flatMap fun s => (bs.drop s.offset.val).take s.len.val

@[step]
theorem span_slice_spec (payload : Slice U8) (span : profile1.CoveredSpan) :
    profile1.span_slice payload span ⦃ r =>
      match r with
      | some s =>
          span.offset.val + span.len.val ≤ (oct payload).length ∧
          oct s = ((oct payload).drop span.offset.val).take span.len.val
      | none => ¬ (span.offset.val + span.len.val ≤ (oct payload).length) ⦄ := by
  unfold profile1.span_slice
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, oct_len]
  split
  · rename_i h1
    simp only [bind_ok]
    have hdrop_len : (payload.drop span.offset).length = payload.val.length - span.offset.val := by
      simp [Slice.drop, Slice.length]
    split
    · rename_i h2
      simp only [WP.spec_ok]
      have hle : span.offset.val + span.len.val ≤ payload.val.length := by
        simp [Slice.length] at h1
        rw [hdrop_len] at h2
        omega
      refine ⟨hle, ?_⟩
      rw [oct_take _ _ (by rw [← Slice.length, hdrop_len]; omega), oct_drop]
    · rename_i h2
      simp only [WP.spec_ok]
      simp [Slice.length] at h1
      rw [hdrop_len] at h2
      omega
  · rename_i h1
    simp only [bind_ok, WP.spec_ok]
    simp [Slice.length] at h1
    omega

theorem fold_covered_spans_unfold (payload : Slice U8) (spans : Slice profile1.CoveredSpan)
    (idx : Usize) (crc : checksum.Crc64Xz) (cursor : Usize) :
    profile1.fold_covered_spans_loop idx payload spans crc cursor = (do
      let cf ← profile1.fold_covered_spans_loop.body payload spans idx crc cursor
      match cf with
      | ControlFlow.cont (i', c', cur') =>
          profile1.fold_covered_spans_loop i' payload spans c' cur'
      | ControlFlow.done r => ok r) := by
  rw [profile1.fold_covered_spans_loop, loop.eq_1]
  congr 1
  funext z
  rcases z with ⟨i', c', cur'⟩ | r <;> rfl

theorem fold_covered_spans_loop_spec (payload : Slice U8) (spans : Slice profile1.CoveredSpan) :
    ∀ (k : Nat) (idx : Usize) (crc : checksum.Crc64Xz) (cursor : Usize),
      spans.val.length - idx.val = k →
      profile1.fold_covered_spans_loop idx payload spans crc cursor ⦃ r =>
        match r with
        | some out =>
            spansValid (oct payload) cursor.val (spans.val.drop idx.val) = true ∧
            out.bv = (coveredSpansBytes (oct payload) (spans.val.drop idx.val)).foldl
              E2E.feed crc.register.bv ^^^ 0xffffffffffffffff#64
        | none => spansValid (oct payload) cursor.val (spans.val.drop idx.val) = false ⦄
  | 0, idx, crc, cursor, hk => by
    have hi : spans.val.length ≤ idx.val := by omega
    rw [fold_covered_spans_unfold]
    simp only [profile1.fold_covered_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_none hi, bind_ok]
    step with crc_finalize_spec crc as ⟨out, hout⟩
    rw [List.drop_eq_nil_of_le hi]
    simp [spansValid, coveredSpansBytes, hout]
  | k + 1, idx, crc, cursor, hk => by
    have hi : idx.val < spans.val.length := by omega
    rw [fold_covered_spans_unfold]
    simp only [profile1.fold_covered_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    have hdrop : spans.val.drop idx.val = spans.val[idx.val] :: spans.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hi
    split
    · rename_i hlt
      have hnot : ¬ cursor.val ≤ (spans.val[idx.val]'hi).offset.val := by scalar_tac
      simp only [bind_ok, WP.spec_ok, hdrop, spansValid, hnot, false_and, decide_false, Bool.false_and]
    · rename_i hge
      have hcur : cursor.val ≤ (spans.val[idx.val]'hi).offset.val := by scalar_tac
      step with span_slice_spec payload (spans.val[idx.val]'hi) as ⟨o, ho⟩
      rcases o with _ | bytes
      · simp only at ho
        simp only [bind_ok, WP.spec_ok, hdrop, spansValid, ho, and_false, decide_false, Bool.false_and]
      · obtain ⟨hbound, hbytes⟩ := ho
        step with crc_update_spec crc bytes as ⟨crc1, hcrc1⟩
        simp only [lift, bind_ok]
        have hcur_next : (core.num.Usize.saturating_add (spans.val[idx.val]'hi).offset
            (spans.val[idx.val]'hi).len).val =
            (spans.val[idx.val]'hi).offset.val + (spans.val[idx.val]'hi).len.val := by
          change (UScalar.saturating_add _ _).val = _
          rw [sat_add_val_of_le]
          have hpl := slice_len_le_max payload
          rw [oct_len] at hbound
          rw [UScalar.max_USize_eq]; omega
        have hidx_next := usize_succ idx spans.val.length hi (slice_len_le_max spans)
        have ih := fold_covered_spans_loop_spec payload spans k
          (core.num.Usize.saturating_add idx 1#usize) crc1
          (core.num.Usize.saturating_add (spans.val[idx.val]'hi).offset (spans.val[idx.val]'hi).len)
          (by omega)
        rw [hidx_next, hcur_next] at ih
        apply WP.spec_mono ih
        intro r hr
        rw [hdrop]
        rcases r with _ | out
        · simp only [spansValid, hcur, hbound, and_self, decide_true, Bool.true_and]
          exact hr
        · obtain ⟨hval, hbv⟩ := hr
          refine ⟨?_, ?_⟩
          · simp only [spansValid, hcur, hbound, and_self, decide_true, Bool.true_and]
            exact hval
          · simp only [coveredSpansBytes, List.flatMap_cons, List.foldl_append]
            rw [hbv, hcrc1, hbytes]
            rfl

@[step]
theorem fold_covered_spans_spec (front payload : Slice U8) (spans : Slice profile1.CoveredSpan) :
    profile1.fold_covered_spans front payload spans ⦃ r =>
      match r with
      | some out =>
          spansValid (oct payload) 0 spans.val = true ∧
          out.bv = E2E.crc (oct front ++ coveredSpansBytes (oct payload) spans.val)
      | none => spansValid (oct payload) 0 spans.val = false ⦄ := by
  unfold profile1.fold_covered_spans
  step with crc_initial_spec as ⟨c0, hc0⟩
  step with crc_update_spec c0 front as ⟨c1, hc1⟩
  have hloop := fold_covered_spans_loop_spec payload spans spans.val.length 0#usize c1 0#usize (by simp)
  apply WP.spec_mono hloop
  intro r hr
  rcases r with _ | out
  · simpa using hr
  · obtain ⟨hval, hbv⟩ := hr
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hval hbv
    refine ⟨hval, ?_⟩
    simp only [E2E.crc, List.foldl_append]
    rw [hbv, hc1, hc0]
    rfl

theorem header_crc_spans_spec (octets : Array U8 48#usize) (front_len : Usize)
    (payload : Slice U8) (spans : Slice profile1.CoveredSpan) (hle : front_len.val ≤ 48) :
    profile1.header_crc_spans octets front_len payload spans ⦃ r =>
      match r with
      | some out =>
          spansValid (oct payload) 0 spans.val = true ∧
          out.bv = E2E.crc ((octA octets).take front_len.val ++ coveredSpansBytes (oct payload) spans.val)
      | none => spansValid (oct payload) 0 spans.val = false ⦄ := by
  unfold profile1.header_crc_spans
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have h48 : front_len.val ≤ (Array.to_slice octets).length := by simp [Array.to_slice]; omega
  simp only [h48, ↓reduceIte, bind_ok]
  step with fold_covered_spans_spec as ⟨r, hr⟩
  rw [oct_take _ _ h48, oct_to_slice] at hr
  exact hr

theorem seal_header_spans_spec (octets : Array U8 48#usize) (kind : profile1.FrameKind)
    (payload : Slice U8) (spans : Slice profile1.CoveredSpan)
    (front : Bytes) (hfl : front.length = E2E.headerSize (absFrameKind kind) - 8)
    (hoct : octA octets = front ++ List.replicate (48 - front.length) 0) :
    profile1.seal_header_spans { raw_octets := octets, header_kind := kind } payload spans ⦃ p =>
      match p.1 with
      | .Ok () =>
          spansValid (oct payload) 0 spans.val = true ∧
          p.2.header_kind = kind ∧
          absProtectedHeader p.2 =
            front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat
      | .Err e =>
          e = .InvalidSpan ∧ spansValid (oct payload) 0 spans.val = false ⦄ := by
  unfold profile1.seal_header_spans
  dsimp only
  have hhs_le : E2E.headerSize (absFrameKind kind) ≤ 48 := headerSize_le_48 kind
  have hhs_ge : 8 ≤ E2E.headerSize (absFrameKind kind) := by cases kind <;> decide
  step with frame_kind_crc_offset_spec kind as ⟨front_len, hfront_len⟩
  have hfl_eq : front_len.val = front.length := by omega
  step with header_crc_spans_spec octets front_len payload spans (by omega) as ⟨o, ho⟩
  have htake : (octA octets).take front_len.val = front := by
    rw [hoct, hfl_eq, List.take_left' rfl]
  rcases o with _ | c
  · simp only [WP.spec_ok]
    exact ⟨trivial, ho⟩
  · obtain ⟨hval, hbv⟩ := ho
    rw [htake] at hbv
    step with encode_u64_big_endian_spec c as ⟨tag, htag⟩
    simp only [lift, bind_ok, Array.to_slice_mut]
    have hs' : oct (Array.to_slice octets) = front ++ List.replicate (48 - front.length) 0 := by
      rw [oct_to_slice, hoct]
    have htlen : (Array.to_slice tag).val.length = 8 := by simp [Array.to_slice]
    step with write_append (Array.to_slice octets) (Array.to_slice tag) front_len front (48 - front.length)
      hs' hfl_eq (by omega) as ⟨s2, hs2⟩
    rw [oct_to_slice, htlen] at hs2
    have htag_oct : octA tag = writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat := by
      rw [octA, htag, map_bv_mk8]
      change writeBE 8 c.bv.toNat = _; rw [hbv]
    rw [htag_oct] at hs2
    simp only [absProtectedHeader]
    have hlen2 : s2.val.length = 48 := len_of_oct octets s2
      (front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat)
      (48 - front.length - 8) hs2 (by simp [writeBE_8]; omega)
    rw [octA_from_slice _ _ hlen2, hs2]
    have hfl8 : (front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat).length =
        E2E.headerSize (absFrameKind kind) := by
      simp [writeBE_8]; omega
    rw [List.take_left' hfl8]
    exact ⟨hval, rfl⟩

theorem check_integrity_spans_spec (k : profile1.FrameKind) (f : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    profile1.E2eProfile1.impl.check_integrity_spans k f spans ⦃ r =>
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok () =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true
      | .Err e =>
          (spansValid payload 0 spans.val = false ∨
            E2E.integrity (absFrameKind k) (oct f) covered true = false) ∧
          absFault? e = some .corrupt ⦄ := by
  unfold profile1.E2eProfile1.impl.check_integrity_spans
  simp only
  have hlen : (oct f).length = f.val.length := by simp [oct]
  step as ⟨h, hh⟩
  split
  · rename_i h1
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    simp [E2E.integrity, hlen, this, absFault?]
  · rename_i h1
    have hle : E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨a64, ha64⟩
    step as ⟨l64, hl64⟩
    have ha64' : a64.val = E2E.field (oct f) 4 4 := by
      have hlt := field_lt (oct f) 4 4
      rw [ha64, ha, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)]
    have hl64' : l64.val = f.val.length := by simpa using hl64
    split
    · rename_i h2
      rw [bne_true_val] at h2
      have : E2E.field (oct f) 4 4 ≠ f.val.length := by rw [← ha64', ← hl64']; exact h2
      simp [E2E.integrity, hlen, this, absFault?]
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      have h2' : E2E.field (oct f) 4 4 = f.val.length := by rw [← ha64', ← hl64']; exact h2
      step with check_method_fields_spec as ⟨b, hb⟩
      split
      · rename_i h3
        step as ⟨o, ho⟩
        simp only [core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get,
          core.slice.index.SliceIndexRangeFromUsizeSlice.get]
        have hof : o.val ≤ f.length := by simp; omega
        have hhf : h.val ≤ f.length := by simp; omega
        simp only [hof, hhf, ↓reduceIte, bind_ok]
        step with fold_covered_spans_spec as ⟨o2, ho2⟩
        rw [oct_take f o.val hof, oct_drop f h, ho, hh] at ho2
        rcases o2 with _ | computed
        · simp only [WP.spec_ok]
          exact ⟨Or.inl ho2, rfl⟩
        · obtain ⟨hval, hbv⟩ := ho2
          step with read_crc_spec as ⟨t, ht⟩
          have hcrc : computed.val =
              (E2E.crc (List.take (E2E.headerSize (absFrameKind k) - 8) (oct f) ++
                coveredSpansBytes ((oct f).drop (E2E.headerSize (absFrameKind k))) spans.val)).toNat := by
            change computed.bv.toNat = _
            rw [hbv]
          have hint : E2E.integrity (absFrameKind k) (oct f)
              (coveredSpansBytes ((oct f).drop (E2E.headerSize (absFrameKind k))) spans.val) true =
              decide (computed.val = t.val) := by
            simp only [E2E.integrity, hlen, hle, h2', ← hb, h3, hcrc, ht]; simp
          split
          · rename_i h4
            have h4' : computed.val = t.val := congrArg UScalar.val h4
            simp only [WP.spec_ok, hint, h4', decide_true]
            exact ⟨hval, trivial⟩
          · rename_i h4
            have hne : computed.val ≠ t.val := fun e => h4 ((UScalar.eq_equiv _ _).mpr e)
            simp [hint, hne, absFault?]
      · rename_i h3
        simp [E2E.integrity, ← hb, h3, absFault?]

@[step]
theorem verify_spans_spec (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) (spans : Slice profile1.CoveredSpan) :
    profile1.E2eProfile1.impl.verify_spans k expected declared f spans ⦃ r =>
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok v =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true ∧
          E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4) = none ∧
          v.frame_octets = f ∧ v.covered_spans = spans ∧ v.header_kind = k
      | .Err e =>
          ∃ fault, absFault? e = some fault ∧
            (if spansValid payload 0 spans.val && E2E.integrity (absFrameKind k) (oct f) covered true
             then E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4)
             else some .corrupt) = some fault ⦄ := by
  unfold profile1.E2eProfile1.impl.verify_spans
  step with check_integrity_spans_spec k f spans as ⟨r0, hr0⟩
  rcases r0 with _ | err
  · obtain ⟨hval, hint⟩ := hr0
    step as ⟨wid, hwid⟩
    step with classify_id_spec as ⟨r1, hr1⟩
    rw [hwid] at hr1
    rcases r1 with _ | err
    · simp only [WP.spec_ok]
      exact ⟨hval, hint, hr1, trivial, trivial, trivial⟩
    · obtain ⟨fault, hfault, hcls⟩ := hr1
      simp only [WP.spec_ok]
      exact ⟨fault, hfault, by simp [hval, hint, hcls]⟩
  · obtain ⟨hbad, hcorrupt⟩ := hr0
    simp only [WP.spec_ok]
    refine ⟨.corrupt, hcorrupt, ?_⟩
    rcases hbad with h1 | h2
    · simp [h1]
    · simp [h2]

theorem protect_origin_spans_spec (kind : profile1.OriginKind) (origin_id : data_id.DataId)
    (s : stamp.SequenceStamp) (payload : Slice U8) (spans : Slice profile1.CoveredSpan) :
    profile1.E2eProfile1.impl.protect_origin_spans kind origin_id s payload spans ⦃ r =>
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph =
          front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_origin_spans
  step as ⟨hk, hk1, hk2⟩
  have hsize : E2E.headerSize (absFrameKind hk) = if isRequest kind then 48 else 32 := by
    rw [hk2]; cases isRequest kind <;> rfl
  have hplen : payload.len.val = payload.val.length := by simp
  step as ⟨o, ho⟩
  rw [hsize, hplen] at ho
  set extent := (if isRequest kind then 48 else 32) + payload.val.length with hextDef
  rcases o with _ | e
  · simp only at ho
    simp only [WP.spec_ok, ge_iff_le, ho, ↓reduceIte]
  · obtain ⟨he, hlt⟩ := ho
    have hge : ¬ extent ≥ 2 ^ 32 := by omega
    simp only [hge, ↓reduceIte]
    step as ⟨a1, ha1⟩
    rw [he] at ha1
    have hcommon := common_eq origin_id extent s (by omega)
    set W4 := commonFront origin_id extent s
    have hW4l : W4.length = 24 := commonFront_length _ _ _
    clear_value W4
    cases kind
    · simp only [isRequest, Bool.false_eq_true, ↓reduceIte, bind_ok] at hk1 ⊢
      subst hk1
      have hfront : E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) false = W4 := by
        simp [E2E.originHeader, hcommon]
      step with seal_header_spans_spec a1 .Topic payload spans W4
        (by simp [hW4l, absFrameKind, E2E.headerSize]) (by rw [ha1, hW4l]) as ⟨res, ph, hp⟩
      rcases res with _ | err
      · obtain ⟨hval, hknd, habs⟩ := hp
        simp only [WP.spec_ok, hval, Bool.true_eq_false, ↓reduceIte]
        exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩
      · obtain ⟨herr, hval⟩ := hp
        simp only [WP.spec_ok, hval, ↓reduceIte, herr]
    · simp only [isRequest, ↓reduceIte, lift, bind_ok, Array.to_slice_mut, Std.uncurry] at hk1 ⊢
      subst hk1
      step with encode_u32_big_endian_spec origin_id.raw as ⟨idb, hidb⟩
      have hidb_oct : octA idb = writeBE 4 origin_id.raw.val := by rw [octA, hidb, map_bv_mk8]
      step with write_append (Array.to_slice a1) (Array.to_slice idb) 24#usize W4 24
        (by rw [oct_to_slice, ha1]) (by simp [hW4l]) (by simp [Array.to_slice]) as ⟨s17, hs17⟩
      rw [oct_to_slice, hidb_oct] at hs17
      set W5 := W4 ++ writeBE 4 origin_id.raw.val with hW5
      have hW5l : W5.length = 28 := by simp [W5, hW4l, writeBE_4]
      clear_value W5
      have hid4 : (Array.to_slice idb).val.length = 4 := by simp [Array.to_slice]
      rw [hid4] at hs17
      set oct6 := a1.from_slice s17
      have h6 : octA oct6 = W5 ++ List.replicate 20 0 := by
        have hl : s17.val.length = 48 := len_of_oct a1 s17 _ _ hs17 (by simp [hW5l])
        rw [octA_from_slice _ _ hl, hs17]
      step with write_append (Array.to_slice oct6) (Array.to_slice (Array.make 1#usize [2#u8])) 28#usize W5 20
        (by rw [oct_to_slice, h6]) (by simp [hW5l]) (by simp [Array.to_slice, Array.make]) as ⟨s20, hs20⟩
      rw [oct_singleton] at hs20
      have h1s : (Array.to_slice (Array.make 1#usize [2#u8])).val.length = 1 := by simp [Array.to_slice, Array.make]
      rw [h1s] at hs20
      set W6 := W5 ++ [(2 : Octet)] ++ List.replicate 11 0 with hW6
      set oct7 := oct6.from_slice s20
      have hW6l : W6.length = 40 := by simp [W6, hW5l]
      have h7 : octA oct7 = W6 ++ List.replicate (48 - W6.length) 0 := by
        have hl : s20.val.length = 48 := len_of_oct oct6 s20 _ _ hs20 (by simp [hW5l])
        rw [octA_from_slice _ _ hl, hs20, hW6l]
        simp only [W6, List.append_assoc, show (20 : Nat) - 1 = 11 + 8 from rfl,
          show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]
        rfl
      have hfront : E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) true = W6 := by
        simp only [E2E.originHeader, hcommon, ↓reduceIte, W6, hW5, List.append_assoc]
        simp only [absOrigin, UScalar.bv_toNat]
      step with seal_header_spans_spec oct7 .Request payload spans W6
        (by simp [hW6l, absFrameKind, E2E.headerSize]) h7 as ⟨res, ph, hp⟩
      rcases res with _ | err
      · obtain ⟨hval, hknd, habs⟩ := hp
        simp only [WP.spec_ok, hval, Bool.true_eq_false, ↓reduceIte]
        exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩
      · obtain ⟨herr, hval⟩ := hp
        simp only [WP.spec_ok, hval, ↓reduceIte, herr]

theorem protect_reply_spans_spec (reply : response.ReplyDescriptor) (payload : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    profile1.E2eProfile1.impl.protect_reply_spans reply payload spans ⦃ r =>
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph =
            front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat) ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_reply_spans
  have hplen : payload.len.val = payload.val.length := by simp
  simp only
  step as ⟨o, ho⟩
  simp only [absFrameKind, E2E.headerSize, hplen] at ho
  set extent := 48 + payload.val.length with hextDef
  rcases o with _ | e
  · simp only at ho
    simp only [WP.spec_ok, ge_iff_le, ho, ↓reduceIte]
  · obtain ⟨he, hlt⟩ := ho
    have hge : ¬ extent ≥ 2 ^ 32 := by omega
    simp only [hge, ↓reduceIte]
    step with reply_outcome_to_fields_spec as ⟨fields, hfields⟩
    step as ⟨a1, ha1⟩
    rw [he] at ha1
    set W3 := commonFront reply.server_id extent reply.sent_stamp with hW3
    have hW3l : W3.length = 24 := commonFront_length _ _ _
    clear_value W3
    simp only [lift, bind_ok, Array.to_slice_mut, Std.uncurry]
    step with encode_u32_big_endian_spec reply.client_id.raw as ⟨a4, ha4⟩
    have ha4_oct : octA a4 = writeBE 4 reply.client_id.raw.val := by rw [octA, ha4, map_bv_mk8]
    step with write_append (Array.to_slice a1) (Array.to_slice a4) 24#usize W3 24
      (by rw [oct_to_slice, ha1]) (by simp [hW3l]) (by simp [Array.to_slice]) as ⟨s14, hs14⟩
    rw [oct_to_slice, ha4_oct] at hs14
    have h4len : (Array.to_slice a4).val.length = 4 := by simp [Array.to_slice]
    rw [h4len] at hs14
    set W4 := W3 ++ writeBE 4 reply.client_id.raw.val with hW4
    have hW4l : W4.length = 28 := by simp [W4, hW3l, writeBE_4]
    clear_value W4
    step with encode_u16_big_endian_spec fields.status as ⟨a5, ha5⟩
    step as ⟨st0, hst0⟩
    step as ⟨st1, hst1⟩
    set oct5 := a1.from_slice s14
    have h5 : octA oct5 = W4 ++ List.replicate 20 0 := by
      have hl : s14.val.length = 48 := len_of_oct a1 s14 _ _ hs14 (by simp [hW4l])
      rw [octA_from_slice _ _ hl, hs14]
    have h5arr : oct (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal])) =
        [3, BitVec.ofNat 8 fields.result.val] ++ writeBE 2 fields.status.val ++ [BitVec.ofNat 8 fields.refusal.val] := by
      have hst0_bv : st0.bv = BitVec.ofNat 8 (fields.status.val / 256) := by
        have h0 := get_bv_of a5 _ ha5 0 (by simp)
        rw [hst0, h0]; simp [writeBE_2]
      have hst1_bv : st1.bv = BitVec.ofNat 8 fields.status.val := by
        have h1 := get_bv_of a5 _ ha5 1 (by simp)
        rw [hst1, h1]; simp [writeBE_2]
      have hr_bv : fields.result.bv = BitVec.ofNat 8 fields.result.val := by
        apply BitVec.eq_of_toNat_eq; simp
      have hrf_bv : fields.refusal.bv = BitVec.ofNat 8 fields.refusal.val := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [oct_to_slice]
      simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
        hst0_bv, hst1_bv, hr_bv, hrf_bv, writeBE_2, List.cons_append, List.nil_append]
      rfl
    have h5len : (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal])).val.length = 5 := by
      simp [Array.to_slice, Array.make]
    step with write_append (Array.to_slice oct5) (Array.to_slice (Array.make 5#usize [3#u8, fields.result, st0, st1, fields.refusal]))
      28#usize W4 20 (by rw [oct_to_slice, h5]) (by simp [hW4l]) (by rw [h5len]; omega) as ⟨s17, hs17⟩
    rw [h5arr, h5len] at hs17
    have hf1 : fields.result.val = (outcomeRow reply.outcome).1 := congrArg Prod.fst hfields
    have hf2 : fields.status.val = (outcomeRow reply.outcome).2.1 := congrArg (fun p => p.2.1) hfields
    have hf3 : fields.refusal.val = (outcomeRow reply.outcome).2.2 := congrArg (fun p => p.2.2) hfields
    rw [hf1, hf2, hf3] at hs17
    have hfl : (specReplyFront reply extent).length = 40 := by
      simp [specReplyFront, commonFront_length, writeBE_4, writeBE_2]
    set oct6 := oct5.from_slice s17
    have h6 : octA oct6 = specReplyFront reply extent ++ List.replicate (48 - (specReplyFront reply extent).length) 0 := by
      have hl : s17.val.length = 48 := len_of_oct oct5 s17 _ _ hs17 (by simp [hW4l, writeBE_2])
      rw [octA_from_slice _ _ hl, hs17, hfl]
      simp only [specReplyFront, hW4, ← hW3, List.append_assoc, show (20 : Nat) - 5 = 7 + 8 from rfl,
        show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]
    step with seal_header_spans_spec oct6 .Response payload spans (specReplyFront reply extent)
      (by simp [hfl, absFrameKind, E2E.headerSize]) h6 as ⟨res, ph, hp⟩
    rcases res with _ | err
    · obtain ⟨hval, hknd, habs⟩ := hp
      simp only [WP.spec_ok, hval, Bool.true_eq_false, ↓reduceIte]
      exact ⟨ph, rfl, hknd, fun hw => ⟨_, specReplyFront_eq_replyHeader reply extent (by omega) hw, habs⟩⟩
    · obtain ⟨herr, hval⟩ := hp
      simp only [WP.spec_ok, hval, ↓reduceIte, herr]

/-- What `VerifiedSpans` stands for: `verify_spans` is its only constructor. -/
def VerifiedSpansWF (v : profile1.VerifiedSpans) : Prop :=
  let payload := (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind))
  spansValid payload 0 v.covered_spans.val = true ∧
  E2E.integrity (absFrameKind v.header_kind) (oct v.frame_octets)
    (coveredSpansBytes payload v.covered_spans.val) true = true

theorem verified_spans_header_present {v : profile1.VerifiedSpans} (h : VerifiedSpansWF v) :
    E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
  have hi := h.2
  simp only [E2E.integrity, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.1.1.1.1

theorem verified_spans_row_legal {v : profile1.VerifiedSpans} (h : VerifiedSpansWF v)
    (hk : absFrameKind v.header_kind = .response) :
    E2E.responseTuple (E2E.field (oct v.frame_octets) 29 1) (E2E.field (oct v.frame_octets) 30 2)
      (E2E.field (oct v.frame_octets) 32 1) = true := by
  have hi := h.2
  simp only [E2E.integrity, Bool.and_eq_true] at hi
  have hm := hi.1.1.2
  rw [hk] at hm
  simp only [E2E.methodOK, Bool.and_eq_true] at hm
  exact hm.2

theorem verified_spans_reply_outcome_spec (v : profile1.VerifiedSpans) :
    profile1.VerifiedSpans.impl.reply_outcome v ⦃ r =>
      match r with
      | some o => v.header_kind = .Response ∧ OutcomeWF o ∧
          outcomeRow o = (E2E.field (oct v.frame_octets) 29 1, E2E.field (oct v.frame_octets) 30 2,
            E2E.field (oct v.frame_octets) 32 1)
      | none => absFrameKind v.header_kind = .response →
          E2E.responseTuple (E2E.field (oct v.frame_octets) 29 1)
            (E2E.field (oct v.frame_octets) 30 2) (E2E.field (oct v.frame_octets) 32 1) = false ⦄ := by
  unfold profile1.VerifiedSpans.impl.reply_outcome
  cases hk : v.header_kind
  · simp [absFrameKind]
  · simp [absFrameKind]
  · simp only
    step as ⟨f, hf⟩
    step as ⟨r, hr⟩
    simp only [rowOf, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    rcases r with o | e
    · obtain ⟨_, hrow, hwf⟩ := hr
      simp only [WP.spec_ok]
      exact ⟨hwf, by rw [hrow]; simp only [rowOf, h1, h2, h3]⟩
    · obtain ⟨se, _, hse⟩ := hr
      rw [h1, h2, h3] at hse
      simp only [WP.spec_ok]
      intro _
      rw [Bool.eq_false_iff, ne_eq, tuple_eq_check, hse]
      simp

theorem verified_spans_check_echo_spec (v : profile1.VerifiedSpans) (e : response.ReplyExpectation) :
    profile1.VerifiedSpans.impl.check_echo v e ⦃ r =>
      match r with
      | .Ok () => v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c ⦄ := by
  unfold profile1.VerifiedSpans.impl.check_echo
  cases hk : v.header_kind
  · simp [EchoCause]
  · simp [EchoCause]
  · simp only
    step as ⟨d, hd⟩
    split
    · rename_i h
      rw [bne_true_val, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 ≠ e.client_id.raw.val := h
      simp [EchoCause, E2E.echoes, absReplyExpectation, h']
    · rename_i h
      rw [bne_true_val, not_not, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 = e.client_id.raw.val := h
      step as ⟨s, hs, _⟩
      have hst : E2E.stamp (oct v.frame_octets) = absStamp e.sent_stamp ↔
          s.counter.raw.val = e.sent_stamp.counter.raw.val ∧
            s.incarnation.raw.val = e.sent_stamp.incarnation.raw.val := by
        rw [← hs]; simp [absStamp]
      split
      · rename_i hc
        rw [bne_true_val] at hc
        have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hc (hst.mp x).1
        simp [EchoCause, E2E.echoes, absReplyExpectation, this]
      · rename_i hc
        rw [bne_true_val, not_not] at hc
        split
        · rename_i hi
          rw [bne_true_val] at hi
          have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hi (hst.mp x).2
          simp [EchoCause, E2E.echoes, absReplyExpectation, this]
        · rename_i hi
          rw [bne_true_val, not_not] at hi
          have hst' := hst.mpr ⟨hc, hi⟩
          step as ⟨f, hf⟩
          simp only [rowOf, Prod.mk.injEq] at hf
          step as ⟨st, hstat⟩
          simp only [up_core.status.UStatusCode.impl.raw_code, bind_ok]
          have hstat' : st.val = (E2E.field (oct v.frame_octets) 30 2 : Int) := by
            rw [hstat, hf.2.1]
          split
          · rename_i hx
            have hne : (E2E.field (oct v.frame_octets) 30 2 : Int) ≠ e.outer_commstatus.raw.val := by
              rw [← hstat']; intro x
              rw [bne_iff_ne] at hx
              exact hx ((IScalar.eq_equiv _ _).mpr x)
            simp [EchoCause, E2E.echoes, absReplyExpectation, hne]
          · rename_i hx
            have heq : (E2E.field (oct v.frame_octets) 30 2 : Int) = e.outer_commstatus.raw.val := by
              rw [← hstat']
              simp only [bne_iff_ne, ne_eq, not_not] at hx
              rw [hx]
            simp [E2E.echoes, absReplyExpectation, h', hst', heq]

theorem verified_spans_span_spec (v : profile1.VerifiedSpans) (idx : Usize) :
    profile1.VerifiedSpans.impl.span v idx ⦃ r =>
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
               sp.offset.val + sp.len.val ≤ payload.length) ⦄ := by
  unfold profile1.VerifiedSpans.impl.span
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  by_cases hi : idx.val < v.covered_spans.val.length
  · simp only [List.getElem?_eq_getElem hi, bind_ok]
    set sp := v.covered_spans.val[idx.val]'hi
    step as ⟨hsz, hhsz⟩
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    split
    · rename_i hlen
      simp only [bind_ok]
      step with span_slice_spec as ⟨o, ho⟩
      rw [oct_drop, hhsz] at ho
      have hhe : E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
        rw [oct_len, ← hhsz]; simpa [Slice.length] using hlen
      rcases o with _ | s
      · intro _ hpair
        exact ho hpair.2
      · obtain ⟨hb, hs⟩ := ho
        exact ⟨hi, hhe, hb, hs⟩
    · rename_i hlen
      simp only [bind_ok, WP.spec_ok]
      have hnot : ¬ E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
        rw [oct_len, ← hhsz]; simpa [Slice.length] using hlen
      intro _ hpair
      exact hnot hpair.1
  · simp only [List.getElem?_eq_none (by omega : v.covered_spans.val.length ≤ idx.val), bind_ok,
      WP.spec_ok]
    intro hlt
    exact absurd hlt hi

end UpWireE2eCore
