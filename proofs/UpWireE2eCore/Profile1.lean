-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Checksum
import UpWireE2eCore.Replay
import UpWireE2eCore.DataId

/-!
# E2E Profile 1 framing, header checks, verification, and sealing

Refines `UPProtocol.Spec.Wires.Profile` (`Kind`, `headerSize`, `stored`, `stamp`,
`responseTuple`, `checkResponseFields`, `methodOK`, `integrity`, `classifyID`,
`verifySerialized`, `echoes`, `originHeader`, `replyHeader`) with exact error-branch
bijections on receive verification (`absFault?`) and send validation (`absSendError?`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

def absFrameKind : profile1.FrameKind → E2E.Kind
  | .Topic => .topic
  | .Request => .request
  | .Response => .response

/-- Exact bijection between receive-side `E2eError` variants and `E2E.Fault` (send-only errors map to `none`). -/
def absFault? : profile1.E2eError → Option E2E.Fault
  | .Corrupt => some .corrupt
  | .UndeclaredId => some .undeclaredID
  | .IdentityMismatch => some .identityMismatch
  | _ => none

/-- Exact bijection between send-side `E2eError` variants and `E2E.SendError` (receive faults map to `none`). -/
def absSendError? : profile1.E2eError → Option E2E.SendError
  | .ExtentOverflow => some .extent
  | .CounterOutOfRange => some (.fieldOutOfRange .counter)
  | .StartOutOfRange => some .start
  | .IncarnationOutOfRange => some (.fieldOutOfRange .incarnation)
  | .InvalidResultCode => some (.fieldOutOfRange .result)
  | .InvalidStatusCode => some (.fieldOutOfRange .status)
  | .InvalidRefusalCode => some (.fieldOutOfRange .refusalKind)
  | _ => none

theorem absFault?_injective {e1 e2 : profile1.E2eError} {f : E2E.Fault}
    (h1 : absFault? e1 = some f) (h2 : absFault? e2 = some f) : e1 = e2 := by
  have h := h1.trans h2.symm
  cases e1 <;> cases e2 <;> simp [absFault?] at h h1 ⊢

theorem absSendError?_injective {e1 e2 : profile1.E2eError} {s : E2E.SendError}
    (h1 : absSendError? e1 = some s) (h2 : absSendError? e2 = some s) : e1 = e2 := by
  have h := h1.trans h2.symm
  cases e1 <;> cases e2 <;> simp [absSendError?] at h h1 ⊢

def absNumbers (expected : data_id.DataId) (declared : Slice data_id.DataId) : E2E.Numbers :=
  ⟨expected.raw.val, declared.val.map fun d => d.raw.val⟩

def absReplyExpectation (e : profile1.ReplyExpectation) : E2E.Call :=
  ⟨e.client_id.raw.val, absStamp e.sent_stamp, e.outer_commstatus.val⟩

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

@[step]
theorem stored_crc_spec (k : profile1.FrameKind) (f : Slice U8) :
    profile1.E2eProfile1.impl.stored_crc k f ⦃ r => r.val = E2E.stored (absFrameKind k) (oct f) ⦄ := by
  unfold profile1.E2eProfile1.impl.stored_crc
  step as ⟨o, ho⟩
  step as ⟨x, hx⟩
  have hlt := field_lt (oct f) o.val 8
  have hcast : (UScalar.cast UScalarTy.U64 x).val = x.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp [hx]; norm_num at hlt; omega
  simp [E2E.stored, hcast, hx, ho]

@[step]
theorem extract_stamp_spec (f : Slice U8) :
    profile1.E2eProfile1.impl.extract_stamp f ⦃ s => absStamp s = E2E.stamp (oct f) ⦄ := by
  unfold profile1.E2eProfile1.impl.extract_stamp
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have hlt := field_lt (oct f) 8 6
  have hcv : (UScalar.cast UScalarTy.U64 a).val = E2E.field (oct f) 8 6 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp [ha]
    have h64 : 2 ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
    norm_num at hlt h64 ⊢; omega
  simp [replay.SequenceStamp.impl.new, absStamp, E2E.stamp, hcv, hc, hd]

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
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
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
  step as ⟨x, hx⟩
  rw [oct_to_slice] at hx
  have hlt := field_lt (octA h.raw_octets) 0 4
  have hcast : (UScalar.cast UScalarTy.U32 x).val = E2E.field (octA h.raw_octets) 0 4 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [hx] <;> omega
  step as ⟨d, hd⟩
  rw [hd, hcast]

@[step]
theorem protected_header_declared_extent_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.declared_extent h ⦃ e => e.val = E2E.field (octA h.raw_octets) 4 4 ⦄ := by
  unfold profile1.ProtectedHeader.impl.declared_extent
  simp only [lift, bind_ok]
  step as ⟨x, hx⟩
  rw [oct_to_slice] at hx
  have hlt := field_lt (octA h.raw_octets) 4 4
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [hx] <;> omega

@[step]
theorem protected_header_stamp_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.stamp h ⦃ s => absStamp s = E2E.stamp (octA h.raw_octets) ⦄ := by
  unfold profile1.ProtectedHeader.impl.stamp
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  rwa [oct_to_slice] at hs

@[step]
theorem protected_header_stored_crc_spec (h : profile1.ProtectedHeader) :
    profile1.ProtectedHeader.impl.stored_crc h ⦃ c => c.val = E2E.stored (absFrameKind h.header_kind) (octA h.raw_octets) ⦄ := by
  unfold profile1.ProtectedHeader.impl.stored_crc
  simp only [lift, bind_ok]
  step as ⟨c, hc⟩
  rwa [oct_to_slice] at hc

@[step]
theorem is_valid_response_tuple_spec (result status refusal : U128) :
    profile1.E2eProfile1.impl.is_valid_response_tuple result status refusal
      ⦃ b => b = E2E.responseTuple result.val status.val refusal.val ⦄ := by
  unfold profile1.E2eProfile1.impl.is_valid_response_tuple
  split
  · change _ ⦃ b => b = E2E.responseTuple 0 status.val refusal.val ⦄
    simp only [E2E.responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · change _ ⦃ b => b = E2E.responseTuple 1 status.val refusal.val ⦄
    simp only [E2E.responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · change _ ⦃ b => b = E2E.responseTuple 2 status.val refusal.val ⦄
    simp only [E2E.responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · change _ ⦃ b => b = E2E.responseTuple 3 status.val refusal.val ⦄
    simp only [E2E.responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · rename_i h0 h1 h2 h3
    have h0' : result.val ≠ 0 := fun e => h0 ((UScalar.eq_equiv _ _).mpr e)
    have h1' : result.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr e)
    have h2' : result.val ≠ 2 := fun e => h2 ((UScalar.eq_equiv _ _).mpr e)
    have h3' : result.val ≠ 3 := fun e => h3 ((UScalar.eq_equiv _ _).mpr e)
    simp only [WP.spec_ok, E2E.responseTuple]

@[step]
theorem check_response_fields_spec (result : U8) (status : U16) (refusal : U8) :
    profile1.E2eProfile1.impl.check_response_fields result status refusal ⦃ r =>
      match r with
      | .Ok () => E2E.checkResponseFields result.val status.val refusal.val = .ok ()
      | .Err e => ∃ se, absSendError? e = some se ∧
          E2E.checkResponseFields result.val status.val refusal.val = .error se ⦄ := by
  unfold profile1.E2eProfile1.impl.check_response_fields
  split
  · rename_i hgt
    have hgt' : 3 < result.val := hgt
    simp only [WP.spec_ok]
    refine ⟨.fieldOutOfRange .result, rfl, ?_⟩
    cases hr : result.val with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ _ => rfl
  · rename_i hle
    have hle' : result.val ≤ 3 := by scalar_tac
    split
    · have hrv : (0#8#uscalar : U8).val = 0 := rfl
      rw [hrv]; simp only [E2E.checkResponseFields]
      by_cases hs : status != 0#u16
      · have hs' : status.val ≠ 0 := (bne_true_val _ _).mp hs
        simp only [hs, eq_true hs', ↓reduceIte, WP.spec_ok]
        exact ⟨.fieldOutOfRange .status, rfl, rfl⟩
      · have hs' : ¬ status.val ≠ 0 := fun h => hs ((bne_true_val status 0#u16).mpr h)
        by_cases hr : refusal != 0#u8
        · have hr' : refusal.val ≠ 0 := (bne_true_val _ _).mp hr
          simp only [hs, hs', hr, eq_true hr', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩
        · have hr' : ¬ refusal.val ≠ 0 := fun h => hr ((bne_true_val refusal 0#u8).mpr h)
          simp only [hs, hs', hr, hr', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · have hrv : (1#8#uscalar : U8).val = 1 := rfl
      rw [hrv]; simp only [E2E.checkResponseFields]
      by_cases hs1 : 1#u16 ≤ status
      · by_cases hs2 : status ≤ 16#u16
        · have hs' : 1 ≤ status.val ∧ status.val ≤ 16 := ⟨hs1, hs2⟩
          by_cases hr : refusal != 0#u8
          · have hr' : refusal.val ≠ 0 := (bne_true_val _ _).mp hr
            simp only [hs', hs1, hs2, hr, eq_true hr', and_self, decide_true, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩
          · have hr' : ¬ refusal.val ≠ 0 := fun h => hr ((bne_true_val refusal 0#u8).mpr h)
            simp only [hs', hs1, hs2, hr, hr', and_self, decide_true, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        · have hs' : ¬ (1 ≤ status.val ∧ status.val ≤ 16) := by scalar_tac
          simp only [hs', hs1, hs2, decide_false, Bool.not_false, ↓reduceIte, WP.spec_ok]
          exact ⟨.fieldOutOfRange .status, rfl, rfl⟩
      · have hs' : ¬ (1 ≤ status.val ∧ status.val ≤ 16) := by scalar_tac
        simp only [hs', hs1, decide_false, Bool.not_false, ↓reduceIte, WP.spec_ok]
        exact ⟨.fieldOutOfRange .status, rfl, rfl⟩
    · rename_i h0 h1
      have h0' : result.val ≠ 0 := fun e => h0 ((UScalar.eq_equiv _ _).mpr e)
      have h1' : result.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr e)
      have h23 : result.val = 2 ∨ result.val = 3 := by omega
      rcases h23 with h23 | h23
      · rw [h23]; simp only [E2E.checkResponseFields]
        by_cases hs : status != 10#u16
        · have hs' : status.val ≠ 10 := (bne_true_val _ _).mp hs
          simp only [hs, eq_true hs', ↓reduceIte, WP.spec_ok]
          exact ⟨.fieldOutOfRange .status, rfl, rfl⟩
        · have hs' : ¬ status.val ≠ 10 := fun h => hs ((bne_true_val status 10#u16).mpr h)
          by_cases hr1 : 1#u8 ≤ refusal
          · by_cases hr2 : refusal ≤ 7#u8
            · have hr' : 1 ≤ refusal.val ∧ refusal.val ≤ 7 := ⟨hr1, hr2⟩
              simp only [hs, hs', hr', hr1, hr2, and_self, decide_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            · have hr' : ¬ (1 ≤ refusal.val ∧ refusal.val ≤ 7) := by scalar_tac
              simp only [hs, hs', hr', hr1, hr2, decide_false, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩
          · have hr' : ¬ (1 ≤ refusal.val ∧ refusal.val ≤ 7) := by scalar_tac
            simp only [hs, hs', hr', hr1, decide_false, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩
      · rw [h23]; simp only [E2E.checkResponseFields]
        by_cases hs : status != 10#u16
        · have hs' : status.val ≠ 10 := (bne_true_val _ _).mp hs
          simp only [hs, eq_true hs', ↓reduceIte, WP.spec_ok]
          exact ⟨.fieldOutOfRange .status, rfl, rfl⟩
        · have hs' : ¬ status.val ≠ 10 := fun h => hs ((bne_true_val status 10#u16).mpr h)
          by_cases hr1 : 1#u8 ≤ refusal
          · by_cases hr2 : refusal ≤ 7#u8
            · have hr' : 1 ≤ refusal.val ∧ refusal.val ≤ 7 := ⟨hr1, hr2⟩
              simp only [hs, hs', hr', hr1, hr2, and_self, decide_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            · have hr' : ¬ (1 ≤ refusal.val ∧ refusal.val ≤ 7) := by scalar_tac
              simp only [hs, hs', hr', hr1, hr2, decide_false, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩
          · have hr' : ¬ (1 ≤ refusal.val ∧ refusal.val ≤ 7) := by scalar_tac
            simp only [hs, hs', hr', hr1, decide_false, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨.fieldOutOfRange .refusalKind, rfl, rfl⟩

@[step]
theorem check_method_fields_spec (kind : profile1.FrameKind) (f : Slice U8) :
    profile1.E2eProfile1.impl.check_method_fields kind f ⦃ b => b = E2E.methodOK (absFrameKind kind) (oct f) ⦄ := by
  unfold profile1.E2eProfile1.impl.check_method_fields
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
      · step as ⟨d, hd⟩
        step as ⟨e, he⟩
        step as ⟨g, hg⟩
        step with is_valid_response_tuple_spec as ⟨r, hr⟩
        simp_all [UScalar.eq_equiv]
      · simp_all [UScalar.eq_equiv]
    · simp_all [UScalar.eq_equiv]

@[step]
theorem check_integrity_spec (k : profile1.FrameKind) (f payload : Slice U8) (row : Bool) :
    profile1.E2eProfile1.impl.check_integrity k f payload row
      ⦃ b => b = E2E.integrity (absFrameKind k) (oct f) (oct payload) row ⦄ := by
  unfold profile1.E2eProfile1.impl.check_integrity
  have hlen : (oct f).length = f.val.length := by simp [oct]
  step as ⟨h, hh⟩
  split
  · rename_i h1
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    simp [E2E.integrity, hlen, this]
  · rename_i h1
    have hle : E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    step as ⟨a, ha⟩
    simp only [lift, bind_ok]
    have hcv : (UScalar.cast UScalarTy.U128 f.len).val = f.val.length := by simp
    split
    · rename_i h2
      rw [bne_true_val] at h2
      have : E2E.field (oct f) 4 4 ≠ f.val.length := by rw [← ha, ← hcv]; exact h2
      simp [E2E.integrity, hlen, this]
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      have h2' : E2E.field (oct f) 4 4 = f.val.length := by rw [← ha, ← hcv]; exact h2
      step with check_method_fields_spec as ⟨b, hb⟩
      split
      · rename_i h3
        split
        · rename_i h4
          step as ⟨o, ho⟩
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
            core.slice.index.SliceIndexRangeToUsizeSlice.get]
          have hof : o.val ≤ f.length := by simp; omega
          simp only [hof, ↓reduceIte, bind_ok]
          step with crc_compute_pair_spec as ⟨r, hr⟩
          step with stored_crc_spec as ⟨t, ht⟩
          rw [oct_take f o.val hof, ho] at hr
          have hcrc : r.val = (E2E.crc (List.take (E2E.headerSize (absFrameKind k) - 8) (oct f) ++ oct payload)).toNat := by
            rw [← hr]; rfl
          simp only [WP.spec_ok, E2E.integrity, hlen, hle, h2', ← hb, h3, h4, UScalar.eq_equiv, hcrc, ht]
          simp
        · rename_i h4; simp [E2E.integrity, h4]
      · rename_i h3; simp [E2E.integrity, ← hb, h3]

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
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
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
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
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
      simp [E2E.classifyID, absNumbers, hnall, h2]
      exact ⟨x, hx, hxv.trans h2⟩
  · rename_i h
    rw [hb] at h
    have hm : wire_id.raw.val ∉ declared.val.map (fun d => d.raw.val) := of_decide_eq_false (by simpa using h)
    simp only [WP.spec_ok]
    exact ⟨.undeclaredID, rfl, by simp [E2E.classifyID, absNumbers, hm]⟩

/-- Exact error-branch bijection for `verify_serialized`: `Ok` iff spec returns `none` (with exact stamp),
and `Err e` iff `absFault? e = some fault` and spec returns `some fault` (ruling out send-only false rejections). -/
@[step]
theorem verify_serialized_spec (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) :
    profile1.E2eProfile1.impl.verify_serialized k expected declared f ⦃ r =>
      match r with
      | .Ok s =>
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = none ∧
          absStamp s = E2E.stamp (oct f)
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = some fault ⦄ := by
  unfold profile1.E2eProfile1.impl.verify_serialized
  step as ⟨h, hh⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · rename_i hle
    simp only [bind_ok]
    step with check_integrity_spec as ⟨b, hb⟩
    rw [oct_drop, hh] at hb
    split
    · rename_i hb1
      step as ⟨a, ha⟩
      simp only [lift, bind_ok]
      have hlt := field_lt (oct f) 0 4
      have hcv : (UScalar.cast UScalarTy.U32 a).val = E2E.field (oct f) 0 4 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [ha] <;> omega
      step as ⟨wid, hwid⟩
      step with classify_id_spec as ⟨r, hr⟩
      rw [hwid, hcv] at hr
      rcases r with _ | err
      · step with extract_stamp_spec as ⟨st, hst⟩
        refine ⟨?_, hst⟩
        simp [E2E.verifySerialized, ← hb, hb1, hr]
      · obtain ⟨fault, hfault, hspec⟩ := hr
        simp only [WP.spec_ok]
        exact ⟨fault, hfault, by simp [E2E.verifySerialized, ← hb, hb1, hspec]⟩
    · rename_i hb1
      simp only [WP.spec_ok]
      exact ⟨.corrupt, rfl, by simp [E2E.verifySerialized, ← hb, hb1]⟩
  · rename_i hle
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at hle ⊢; omega
    simp only [bind_ok, WP.spec_ok]
    exact ⟨.corrupt, rfl, by simp [E2E.verifySerialized, E2E.integrity, this, oct]⟩

@[step]
theorem echoes_request_spec (expectation : profile1.ReplyExpectation) (f : Slice U8) :
    profile1.E2eProfile1.impl.echoes_request expectation f ⦃ b => b = E2E.echoes (absReplyExpectation expectation) (oct f) ⦄ := by
  unfold profile1.E2eProfile1.impl.echoes_request
  step with extract_stamp_spec as ⟨s, hs⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast UScalarTy.U128 expectation.client_id.raw).val = expectation.client_id.raw.val := by simp
  have hst : E2E.stamp (oct f) = absStamp expectation.sent_stamp ↔
      s.counter.val = expectation.sent_stamp.counter.val ∧ s.incarnation.val = expectation.sent_stamp.incarnation.val := by
    rw [← hs]; simp [absStamp]
  split
  · rename_i h1
    rw [UScalar.eq_equiv] at h1
    split
    · rename_i h2
      rw [UScalar.eq_equiv] at h2
      split
      · rename_i h3
        rw [UScalar.eq_equiv] at h3
        split
        · rename_i h4
          step as ⟨d, hd⟩
          have hcs : 0 ≤ expectation.outer_commstatus.val := by scalar_tac
          have hcs2 : expectation.outer_commstatus.val < 2 ^ 31 := by
            have := expectation.outer_commstatus.hBounds; scalar_tac
          have hev : (IScalar.hcast UScalarTy.U32 expectation.outer_commstatus).val =
              expectation.outer_commstatus.val.toNat := by
            rw [IScalar.hcast_val_eq]; simp; omega
          have hgv : (UScalar.cast UScalarTy.U128 (IScalar.hcast UScalarTy.U32 expectation.outer_commstatus)).val =
              expectation.outer_commstatus.val.toNat := by simp [hev]
          simp only [WP.spec_ok, E2E.echoes, absReplyExpectation, hst.mpr ⟨h2, h3⟩]
          have key : d = UScalar.cast UScalarTy.U128 (IScalar.hcast UScalarTy.U32 expectation.outer_commstatus) ↔
              (E2E.field (oct f) 30 2 : Int) = expectation.outer_commstatus.val := by
            constructor
            · intro e; rw [UScalar.eq_equiv, hgv, hd] at e; omega
            · intro e; rw [UScalar.eq_equiv, hgv, hd]; omega
          have h1' : E2E.field (oct f) 24 4 = expectation.client_id.raw.val := by rw [← ha, ← hcv]; exact h1
          simp [key, h1']
        · rename_i h4
          have hneg : expectation.outer_commstatus.val < 0 := by scalar_tac
          simp only [WP.spec_ok, E2E.echoes, absReplyExpectation]
          have : ¬ ((E2E.field (oct f) 30 2 : Int) = expectation.outer_commstatus.val) := by omega
          simp [this]
      · rename_i h3
        rw [UScalar.eq_equiv] at h3
        simp only [WP.spec_ok, E2E.echoes, absReplyExpectation]
        have : E2E.stamp (oct f) ≠ absStamp expectation.sent_stamp := fun e => h3 (hst.mp e).2
        simp [this]
    · rename_i h2
      rw [UScalar.eq_equiv] at h2
      simp only [WP.spec_ok, E2E.echoes, absReplyExpectation]
      have : E2E.stamp (oct f) ≠ absStamp expectation.sent_stamp := fun e => h2 (hst.mp e).1
      simp [this]
  · rename_i h1
    rw [UScalar.eq_equiv] at h1
    simp only [WP.spec_ok, E2E.echoes, absReplyExpectation]
    have : E2E.field (oct f) 24 4 ≠ expectation.client_id.raw.val := by rw [← ha, ← hcv]; exact h1
    simp [this]

theorem header_crc_spec (octets : Array U8 48#usize) (front_len : Usize) (payload : Slice U8)
    (hle : front_len.val ≤ 48) :
    profile1.header_crc octets front_len payload
      ⦃ c => c.bv = E2E.crc ((octA octets).take front_len.val ++ oct payload) ⦄ := by
  unfold profile1.header_crc
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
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

theorem protect_origin_spec (origin_id : data_id.DataId) (counter start_millis : U64)
    (entropy : U32) (is_request : Bool) (payload : Slice U8) :
    profile1.E2eProfile1.impl.protect_origin origin_id counter start_millis entropy is_request payload ⦃ r =>
      let hLen := if is_request then 48 else 32
      let extent := hLen + payload.val.length
      if counter.val ≥ 2 ^ 48 then r = .Err .CounterOutOfRange
      else if start_millis.val ≥ 2 ^ 48 then r = .Err .StartOutOfRange
      else if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧
        let o : E2E.Origin := ⟨origin_id.raw.bv, BitVec.ofNat 48 counter.val, BitVec.ofNat 48 start_millis.val, entropy.bv⟩
        let front := E2E.originHeader o (BitVec.ofNat 32 extent) is_request
        ph.header_kind = (if is_request then .Request else .Topic) ∧
        absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_origin
  have hcb : replay.COUNTER_BOUND.val = 2 ^ 48 := by simp [replay.COUNTER_BOUND]
  by_cases hc : counter ≥ replay.COUNTER_BOUND
  · have hc' : counter.val ≥ 2 ^ 48 := by scalar_tac
    simp only [hc, hc', ↓reduceIte, WP.spec_ok]
  · have hc' : ¬ counter.val ≥ 2 ^ 48 := by scalar_tac
    simp only [hc, hc', ↓reduceIte]
    by_cases hs : start_millis ≥ replay.COUNTER_BOUND
    · have hs' : start_millis.val ≥ 2 ^ 48 := by scalar_tac
      simp only [hs, hs', ↓reduceIte, WP.spec_ok]
    · have hs' : ¬ start_millis.val ≥ 2 ^ 48 := by scalar_tac
      simp only [hs, hs', ↓reduceIte]
      have hhl : (if is_request then (ok 48#usize : Result Usize) else ok 32#usize) =
          ok (if is_request then 48#usize else 32#usize) := by cases is_request <;> rfl
      rw [hhl, bind_ok]
      simp only [lift, bind_ok, Array.to_slice_mut]
      have hlen_val : (if is_request then 48#usize else 32#usize).val = (if is_request then 48 else 32) := by
        cases is_request <;> rfl
      have hext_val : (core.num.U128.saturating_add (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize))
          (UScalar.cast UScalarTy.U128 payload.len)).val = (if is_request then 48 else 32) + payload.val.length := by
        change (UScalar.saturating_add _ _).val = _
        have hp := slice_len_lt payload
        have hle_m : (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize)).val +
            (UScalar.cast UScalarTy.U128 payload.len).val ≤ UScalar.max UScalarTy.U128 := by
          cases is_request <;> scalar_tac
        rw [sat_add_val_of_le _ _ hle_m]; simp [hlen_val]
      have hu32 : (profile1.MAX_EXTENT).val = 2 ^ 32 - 1 := max_extent_val
      by_cases hex : core.num.U128.saturating_add (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize))
          (UScalar.cast UScalarTy.U128 payload.len) > profile1.MAX_EXTENT
      · have hex' : (if is_request then 48 else 32) + payload.val.length ≥ 2 ^ 32 := by
          have : (core.num.U128.saturating_add (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize))
            (UScalar.cast UScalarTy.U128 payload.len)).val > (profile1.MAX_EXTENT).val := hex
          rw [hext_val, hu32] at this; omega
        simp only [hex, hex', ↓reduceIte, WP.spec_ok]
      · have hex' : ¬ (if is_request then 48 else 32) + payload.val.length ≥ 2 ^ 32 := by
          have : ¬ (core.num.U128.saturating_add (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize))
            (UScalar.cast UScalarTy.U128 payload.len)).val > (profile1.MAX_EXTENT).val := hex
          rw [hext_val, hu32] at this; omega
        simp only [hex, hex', ↓reduceIte]
        have hhk : (if is_request then (ok profile1.FrameKind.Request : Result profile1.FrameKind)
            else ok profile1.FrameKind.Topic) =
            ok (if is_request then profile1.FrameKind.Request else profile1.FrameKind.Topic) := by
          cases is_request <;> rfl
        rw [hhk, bind_ok]
        set extent := (if is_request then 48 else 32) + payload.val.length with hextDef
        have hext32 : (UScalar.cast UScalarTy.U32 (core.num.U128.saturating_add
            (UScalar.cast UScalarTy.U128 (if is_request then 48#usize else 32#usize))
            (UScalar.cast UScalarTy.U128 payload.len))).val = extent := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hext_val]; simp; omega
        step with encode_u32_big_endian_spec origin_id.raw as ⟨idb, hidb⟩
        have hidb_oct : octA idb = writeBE 4 origin_id.raw.val := by rw [octA, hidb, map_bv_mk8]
        have h0 : octA (Array.repeat 48#usize 0#u8) = [] ++ List.replicate 48 0 := by
          simp [octA, Array.repeat_val, List.map_replicate]
        step with write_append (Array.to_slice (Array.repeat 48#usize 0#u8)) (Array.to_slice idb) 0#usize [] 48
          (by rw [oct_to_slice, h0]) rfl (by simp [Array.to_slice]) as ⟨s2, hs2⟩
        rw [oct_to_slice, hidb_oct] at hs2
        set oct1 := (Array.repeat 48#usize 0#u8).from_slice s2
        have h1 : octA oct1 = writeBE 4 origin_id.raw.val ++ List.replicate 44 0 := by
          have hl : s2.val.length = 48 := len_of_oct (Array.repeat 48#usize 0#u8) s2 _ _ hs2 (by simp [writeBE_4])
          rw [octA_from_slice _ _ hl, hs2]; simp [Array.to_slice]
        step with encode_u32_big_endian_spec as ⟨a, ha⟩
        have ha_oct : octA a = writeBE 4 extent := by rw [octA, ha, map_bv_mk8, hext32]
        step with write_append (Array.to_slice oct1) (Array.to_slice a) 4#usize (writeBE 4 origin_id.raw.val) 44
          (by rw [oct_to_slice, h1]) (by simp [writeBE_4]) (by simp [Array.to_slice]) as ⟨s5, hs5⟩
        rw [oct_to_slice, ha_oct] at hs5
        set W1 := writeBE 4 origin_id.raw.val ++ writeBE 4 extent
        set oct2 := oct1.from_slice s5
        have h2 : octA oct2 = W1 ++ List.replicate 40 0 := by
          have hl : s5.val.length = 48 := len_of_oct oct1 s5 _ _ hs5 (by simp [W1, writeBE_4])
          rw [octA_from_slice _ _ hl, hs5]; simp [Array.to_slice, W1]
        step with encode_u48_big_endian_spec counter as ⟨a1, ha1⟩
        have ha1_oct : octA a1 = writeBE 6 counter.val := by rw [octA, ha1, map_bv_mk8]
        step with write_append (Array.to_slice oct2) (Array.to_slice a1) 8#usize W1 40
          (by rw [oct_to_slice, h2]) (by simp [W1, writeBE_4]) (by simp [Array.to_slice]) as ⟨s8, hs8⟩
        rw [oct_to_slice, ha1_oct] at hs8
        set W2 := W1 ++ writeBE 6 counter.val
        set oct3 := oct2.from_slice s8
        have h3 : octA oct3 = W2 ++ List.replicate 34 0 := by
          have hl : s8.val.length = 48 := len_of_oct oct2 s8 _ _ hs8 (by simp [W2, W1, writeBE_4, writeBE_6])
          rw [octA_from_slice _ _ hl, hs8]; simp [Array.to_slice, W2]
        step with encode_u48_big_endian_spec start_millis as ⟨a2, ha2⟩
        have ha2_oct : octA a2 = writeBE 6 start_millis.val := by rw [octA, ha2, map_bv_mk8]
        step with write_append (Array.to_slice oct3) (Array.to_slice a2) 14#usize W2 34
          (by rw [oct_to_slice, h3]) (by simp [W2, W1, writeBE_4, writeBE_6]) (by simp [Array.to_slice]) as ⟨s11, hs11⟩
        rw [oct_to_slice, ha2_oct] at hs11
        set W3 := W2 ++ writeBE 6 start_millis.val
        set oct4 := oct3.from_slice s11
        have h4 : octA oct4 = W3 ++ List.replicate 28 0 := by
          have hl : s11.val.length = 48 := len_of_oct oct3 s11 _ _ hs11 (by simp [W3, W2, W1, writeBE_4, writeBE_6])
          rw [octA_from_slice _ _ hl, hs11]; simp [Array.to_slice, W3]
        step with encode_u32_big_endian_spec entropy as ⟨a3, ha3⟩
        have ha3_oct : octA a3 = writeBE 4 entropy.val := by rw [octA, ha3, map_bv_mk8]
        step with write_append (Array.to_slice oct4) (Array.to_slice a3) 20#usize W3 28
          (by rw [oct_to_slice, h4]) (by simp [W3, W2, W1, writeBE_4, writeBE_6]) (by simp [Array.to_slice]) as ⟨s14, hs14⟩
        rw [oct_to_slice, ha3_oct] at hs14
        set W4 := W3 ++ writeBE 4 entropy.val
        set oct5 := oct4.from_slice s14
        have h5 : octA oct5 = W4 ++ List.replicate 24 0 := by
          have hl : s14.val.length = 48 := len_of_oct oct4 s14 _ _ hs14 (by simp [W4, W3, W2, W1, writeBE_4, writeBE_6])
          rw [octA_from_slice _ _ hl, hs14]; simp [Array.to_slice, W4]
        set oSpec : E2E.Origin := ⟨origin_id.raw.bv, BitVec.ofNat 48 counter.val, BitVec.ofNat 48 start_millis.val, entropy.bv⟩
        have hcommon : W4 = E2E.common oSpec (BitVec.ofNat 32 extent) := by
          simp only [W4, W3, W2, W1, E2E.common, oSpec, BitVec.toNat_ofNat, UScalar.bv_toNat]
          rw [Nat.mod_eq_of_lt (by omega : extent < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : counter.val < 2 ^ 48),
              Nat.mod_eq_of_lt (by omega : start_millis.val < 2 ^ 48)]
        have hW4l : W4.length = 24 := by simp [W4, W3, W2, W1, writeBE_4, writeBE_6]
        cases is_request
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hfront : E2E.originHeader oSpec (BitVec.ofNat 32 extent) false = W4 := by
            simp [E2E.originHeader, hcommon]
          step with seal_header_spec oct5 .Topic payload W4
            (by simp [hW4l, absFrameKind, E2E.headerSize]) (by rw [h5, hW4l]) as ⟨ph, hknd, habs⟩
          exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩
        · simp only [↓reduceIte]
          step with write_append (Array.to_slice oct5) (Array.to_slice idb) 24#usize W4 24
            (by rw [oct_to_slice, h5]) (by simp [hW4l]) (by simp [Array.to_slice]) as ⟨s17, hs17⟩
          rw [oct_to_slice, hidb_oct] at hs17
          set W5 := W4 ++ writeBE 4 origin_id.raw.val
          have hW5l : W5.length = 28 := by simp [W5, hW4l, writeBE_4]
          set oct6 := oct5.from_slice s17
          have h6 : octA oct6 = W5 ++ List.replicate 20 0 := by
            have hl : s17.val.length = 48 := by
              have := congrArg List.length hs17
              simp [oct, Array.to_slice, W4, W3, W2, W1, writeBE_4, writeBE_6] at this; exact this
            rw [octA_from_slice _ _ hl, hs17]
            simp [Array.to_slice, W5, W4, W3, W2, W1, List.append_assoc]; rfl
          step with write_append (Array.to_slice oct6) (Array.to_slice (Array.make 1#usize [2#u8])) 28#usize W5 20
            (by rw [oct_to_slice, h6]) (by simp [hW5l]) (by simp [Array.to_slice, Array.make]) as ⟨s20, hs20⟩
          rw [oct_singleton] at hs20
          have h1s : (Array.to_slice (Array.make 1#usize [2#u8])).val.length = 1 := by simp [Array.to_slice, Array.make]
          rw [h1s] at hs20
          set W6 := W5 ++ [(2 : Octet)] ++ List.replicate 11 0
          set oct7 := oct6.from_slice s20
          have hW6l : W6.length = 40 := by simp [W6, hW5l]
          have h7 : octA oct7 = W6 ++ List.replicate (48 - W6.length) 0 := by
            have hl : s20.val.length = 48 := by
              have := congrArg List.length hs20
              simp [oct, W5, hW4l, writeBE_4] at this; exact this
            rw [octA_from_slice _ _ hl, hs20, hW6l]
            simp only [W6, W5, W4, W3, W2, W1, List.append_assoc, show (20 : Nat) - 1 = 11 + 8 from rfl,
              show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]
            rfl
          have hfront : E2E.originHeader oSpec (BitVec.ofNat 32 extent) true = W6 := by
            simp [E2E.originHeader, W6, W5, hcommon, oSpec, UScalar.bv_toNat, List.append_assoc]
          step with seal_header_spec oct7 .Request payload W6
            (by simp [hW6l, absFrameKind, E2E.headerSize]) h7 as ⟨ph, hknd, habs⟩
          exact ⟨ph, rfl, hknd, by rw [hfront]; exact habs⟩

/-- Spec reply prefix helper directly matching `E2E.replyHeader`. -/
def specReplyFront (r : profile1.ReplyDescriptor) (extent : Nat) : Bytes :=
  writeBE 4 r.server_id.raw.val ++ writeBE 4 extent ++ writeBE 6 r.sent_stamp.counter.val ++
    writeBE 10 r.sent_stamp.incarnation.val ++ writeBE 4 r.client_id.raw.val ++
    [3, BitVec.ofNat 8 r.result_code.val] ++ writeBE 2 r.status_code.val ++
    [BitVec.ofNat 8 r.refusal_code.val] ++ List.replicate 7 0

theorem ucode_of_le_16 (n : Nat) (h : n ≤ 16) : ∃ u : UCode, u.toNat = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.ok, rfl⟩
  · exact ⟨.cancelled, rfl⟩
  · exact ⟨.unknown, rfl⟩
  · exact ⟨.invalidArgument, rfl⟩
  · exact ⟨.deadlineExceeded, rfl⟩
  · exact ⟨.notFound, rfl⟩
  · exact ⟨.alreadyExists, rfl⟩
  · exact ⟨.permissionDenied, rfl⟩
  · exact ⟨.resourceExhausted, rfl⟩
  · exact ⟨.failedPrecondition, rfl⟩
  · exact ⟨.aborted, rfl⟩
  · exact ⟨.outOfRange, rfl⟩
  · exact ⟨.unimplemented, rfl⟩
  · exact ⟨.internal, rfl⟩
  · exact ⟨.unavailable, rfl⟩
  · exact ⟨.dataLoss, rfl⟩
  · exact ⟨.unauthenticated, rfl⟩

theorem checkResponseFields_status_le_16 (res st ref : Nat)
    (h : E2E.checkResponseFields res st ref = .ok ()) : st ≤ 16 := by
  unfold E2E.checkResponseFields at h
  match res with
  | 0 =>
    simp only at h
    split at h <;> first | contradiction | (split at h <;> first | contradiction | omega)
  | 1 =>
    simp only at h
    split at h
    · contradiction
    · rename_i hs
      have : ¬st = 0 ∧ st ≤ 16 := by simpa using hs
      omega
  | 2 =>
    simp only at h
    split at h <;> first | contradiction | (split at h <;> first | contradiction | omega)
  | 3 =>
    simp only at h
    split at h <;> first | contradiction | (split at h <;> first | contradiction | omega)
  | n + 4 => simp at h

theorem specReplyFront_eq_replyHeader (r : profile1.ReplyDescriptor) (extent : Nat) (u : UCode)
    (hext : extent < 2 ^ 32) (hc : r.sent_stamp.counter.val < 2 ^ 48)
    (hi : r.sent_stamp.incarnation.val < 2 ^ 80) (hu : u.toNat = r.status_code.val)
    (hf : E2E.checkResponseFields r.result_code.val r.status_code.val r.refusal_code.val = .ok ()) :
    E2E.replyHeader ⟨r.server_id.raw.val, r.client_id.raw.val, absStamp r.sent_stamp,
      r.result_code.val, u, r.refusal_code.val⟩ extent = .ok (specReplyFront r extent) := by
  have hsrv : r.server_id.raw.val < 2 ^ 32 := r.server_id.raw.hBounds
  have hcli : r.client_id.raw.val < 2 ^ 32 := r.client_id.raw.hBounds
  simp only [E2E.replyHeader, E2E.Reply.checkFields, absStamp, hu, hf,
    show ¬ (extent ≥ 2 ^ 32) by omega, show ¬ (r.server_id.raw.val ≥ 2 ^ 32) by omega,
    show ¬ (r.client_id.raw.val ≥ 2 ^ 32) by omega,
    show ¬ (r.sent_stamp.counter.val ≥ 2 ^ 48) by omega,
    show ¬ (r.sent_stamp.incarnation.val ≥ 2 ^ 80) by omega, ↓reduceIte]
  rfl

theorem protect_reply_spec (reply : profile1.ReplyDescriptor) (payload : Slice U8) :
    profile1.E2eProfile1.impl.protect_reply reply payload ⦃ r =>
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
            absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat ⦄ := by
  unfold profile1.E2eProfile1.impl.protect_reply
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hcb : replay.COUNTER_BOUND.val = 2 ^ 48 := by simp [replay.COUNTER_BOUND]
  have hib : replay.INCARNATION_BOUND.val = 2 ^ 80 := by simp [replay.INCARNATION_BOUND]
  have hext_val : (core.num.U128.saturating_add 48#u128 (UScalar.cast UScalarTy.U128 payload.len)).val =
      48 + payload.val.length := by
    change (UScalar.saturating_add _ _).val = _
    have hp := slice_len_lt payload
    have h128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
    rw [sat_add_val_of_le _ _ (by simp [h128]; omega)]; simp
  have hu32 : (profile1.MAX_EXTENT).val = 2 ^ 32 - 1 := max_extent_val
  by_cases hex : core.num.U128.saturating_add 48#u128 (UScalar.cast UScalarTy.U128 payload.len) >
      profile1.MAX_EXTENT
  · have hex' : 48 + payload.val.length ≥ 2 ^ 32 := by
      have : (core.num.U128.saturating_add 48#u128 (UScalar.cast UScalarTy.U128 payload.len)).val >
        (profile1.MAX_EXTENT).val := hex
      rw [hext_val, hu32] at this; omega
    simp only [hex, hex', ↓reduceIte, WP.spec_ok]
  · have hex' : ¬ 48 + payload.val.length ≥ 2 ^ 32 := by
      have : ¬ (core.num.U128.saturating_add 48#u128 (UScalar.cast UScalarTy.U128 payload.len)).val >
        (profile1.MAX_EXTENT).val := hex
      rw [hext_val, hu32] at this; omega
    simp only [hex, hex', ↓reduceIte]
    by_cases hc : reply.sent_stamp.counter ≥ replay.COUNTER_BOUND
    · have hc' : reply.sent_stamp.counter.val ≥ 2 ^ 48 := by scalar_tac
      simp only [hc, hc', ↓reduceIte, WP.spec_ok]
    · have hc' : ¬ reply.sent_stamp.counter.val ≥ 2 ^ 48 := by scalar_tac
      simp only [hc, hc', ↓reduceIte]
      by_cases hi : reply.sent_stamp.incarnation ≥ replay.INCARNATION_BOUND
      · have hi' : reply.sent_stamp.incarnation.val ≥ 2 ^ 80 := by scalar_tac
        simp only [hi, hi', ↓reduceIte, WP.spec_ok]
      · have hi' : ¬ reply.sent_stamp.incarnation.val ≥ 2 ^ 80 := by scalar_tac
        simp only [hi, hi', ↓reduceIte]
        step with check_response_fields_spec as ⟨rf, hrf⟩
        rcases rf with _ | err
        · simp only [hrf]
          set extent := 48 + payload.val.length
          have hext32 : (UScalar.cast UScalarTy.U32 (core.num.U128.saturating_add 48#u128
              (UScalar.cast UScalarTy.U128 payload.len))).val = extent := by
            rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hext_val]; simp; omega
          have h0 : octA (Array.repeat 48#usize 0#u8) = [] ++ List.replicate 48 0 := by
            simp [octA, Array.repeat_val, List.map_replicate]
          step with encode_u32_big_endian_spec reply.server_id.raw as ⟨a, ha⟩
          have ha_oct : octA a = writeBE 4 reply.server_id.raw.val := by rw [octA, ha, map_bv_mk8]
          step with write_append (Array.to_slice (Array.repeat 48#usize 0#u8)) (Array.to_slice a) 0#usize [] 48
            (by rw [oct_to_slice, h0]) rfl (by simp [Array.to_slice]) as ⟨s2, hs2⟩
          rw [oct_to_slice, ha_oct] at hs2
          set oct1 := (Array.repeat 48#usize 0#u8).from_slice s2
          have h1 : octA oct1 = writeBE 4 reply.server_id.raw.val ++ List.replicate 44 0 := by
            have hl : s2.val.length = 48 := len_of_oct (Array.repeat 48#usize 0#u8) s2 _ _ hs2 (by simp [writeBE_4])
            rw [octA_from_slice _ _ hl, hs2]; simp [Array.to_slice]
          step with encode_u32_big_endian_spec as ⟨a1, ha1⟩
          have ha1_oct : octA a1 = writeBE 4 extent := by rw [octA, ha1, map_bv_mk8, hext32]
          step with write_append (Array.to_slice oct1) (Array.to_slice a1) 4#usize (writeBE 4 reply.server_id.raw.val) 44
            (by rw [oct_to_slice, h1]) (by simp [writeBE_4]) (by simp [Array.to_slice]) as ⟨s5, hs5⟩
          rw [oct_to_slice, ha1_oct] at hs5
          set W1 := writeBE 4 reply.server_id.raw.val ++ writeBE 4 extent
          set oct2 := oct1.from_slice s5
          have h2 : octA oct2 = W1 ++ List.replicate 40 0 := by
            have hl : s5.val.length = 48 := len_of_oct oct1 s5 _ _ hs5 (by simp [W1, writeBE_4])
            rw [octA_from_slice _ _ hl, hs5]; simp [Array.to_slice, W1]
          step with encode_u48_big_endian_spec reply.sent_stamp.counter as ⟨a2, ha2⟩
          have ha2_oct : octA a2 = writeBE 6 reply.sent_stamp.counter.val := by rw [octA, ha2, map_bv_mk8]
          step with write_append (Array.to_slice oct2) (Array.to_slice a2) 8#usize W1 40
            (by rw [oct_to_slice, h2]) (by simp [W1, writeBE_4]) (by simp [Array.to_slice]) as ⟨s8, hs8⟩
          rw [oct_to_slice, ha2_oct] at hs8
          set W2 := W1 ++ writeBE 6 reply.sent_stamp.counter.val
          set oct3 := oct2.from_slice s8
          have h3 : octA oct3 = W2 ++ List.replicate 34 0 := by
            have hl : s8.val.length = 48 := len_of_oct oct2 s8 _ _ hs8 (by simp [W2, W1, writeBE_4, writeBE_6])
            rw [octA_from_slice _ _ hl, hs8]; simp [Array.to_slice, W2]
          step with encode_u80_big_endian_spec reply.sent_stamp.incarnation as ⟨a3, ha3⟩
          have ha3_oct : octA a3 = writeBE 10 reply.sent_stamp.incarnation.val := by rw [octA, ha3, map_bv_mk8]
          step with write_append (Array.to_slice oct3) (Array.to_slice a3) 14#usize W2 34
            (by rw [oct_to_slice, h3]) (by simp [W2, W1, writeBE_4, writeBE_6]) (by simp [Array.to_slice]) as ⟨s11, hs11⟩
          rw [oct_to_slice, ha3_oct] at hs11
          set W3 := W2 ++ writeBE 10 reply.sent_stamp.incarnation.val
          set oct4 := oct3.from_slice s11
          have h4 : octA oct4 = W3 ++ List.replicate 24 0 := by
            have hl : s11.val.length = 48 := len_of_oct oct3 s11 _ _ hs11 (by simp [W3, W2, W1, writeBE_4, writeBE_6, writeBE_10])
            rw [octA_from_slice _ _ hl, hs11]; simp [Array.to_slice, W3]
          step with encode_u32_big_endian_spec reply.client_id.raw as ⟨a4, ha4⟩
          have ha4_oct : octA a4 = writeBE 4 reply.client_id.raw.val := by rw [octA, ha4, map_bv_mk8]
          step with write_append (Array.to_slice oct4) (Array.to_slice a4) 24#usize W3 24
            (by rw [oct_to_slice, h4]) (by simp [W3, W2, W1, writeBE_4, writeBE_6, writeBE_10]) (by simp [Array.to_slice]) as ⟨s14, hs14⟩
          rw [oct_to_slice, ha4_oct] at hs14
          set W4 := W3 ++ writeBE 4 reply.client_id.raw.val
          set oct5 := oct4.from_slice s14
          have h5 : octA oct5 = W4 ++ List.replicate 20 0 := by
            have hl : s14.val.length = 48 := len_of_oct oct4 s14 _ _ hs14 (by simp [W4, W3, W2, W1, writeBE_4, writeBE_6, writeBE_10])
            rw [octA_from_slice _ _ hl, hs14]; simp [Array.to_slice, W4]
          step with encode_u16_big_endian_spec reply.status_code as ⟨a5, ha5⟩
          step as ⟨st0, hst0⟩
          step as ⟨st1, hst1⟩
          have h5arr : oct (Array.to_slice (Array.make 5#usize [3#u8, reply.result_code, st0, st1, reply.refusal_code])) =
              [3, BitVec.ofNat 8 reply.result_code.val] ++ writeBE 2 reply.status_code.val ++ [BitVec.ofNat 8 reply.refusal_code.val] := by
            have hst0_bv : st0.bv = BitVec.ofNat 8 (reply.status_code.val / 256) := by
              have h0 := get_bv_of a5 _ ha5 0 (by simp)
              rw [hst0, h0]; simp [writeBE_2]
            have hst1_bv : st1.bv = BitVec.ofNat 8 reply.status_code.val := by
              have h1 := get_bv_of a5 _ ha5 1 (by simp)
              rw [hst1, h1]; simp [writeBE_2]
            have hr_bv : reply.result_code.bv = BitVec.ofNat 8 reply.result_code.val := by
              apply BitVec.eq_of_toNat_eq; simp
            have hrf_bv : reply.refusal_code.bv = BitVec.ofNat 8 reply.refusal_code.val := by
              apply BitVec.eq_of_toNat_eq; simp
            rw [oct_to_slice]
            simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
              hst0_bv, hst1_bv, hr_bv, hrf_bv, writeBE_2, List.cons_append, List.nil_append]
            rfl
          have h5len : (Array.to_slice (Array.make 5#usize [3#u8, reply.result_code, st0, st1, reply.refusal_code])).val.length = 5 := by
            simp [Array.to_slice, Array.make]
          step with write_append (Array.to_slice oct5) (Array.to_slice (Array.make 5#usize [3#u8, reply.result_code, st0, st1, reply.refusal_code]))
            28#usize W4 20 (by rw [oct_to_slice, h5])
            (by simp [W4, W3, W2, W1, writeBE_4, writeBE_6, writeBE_10]) (by rw [h5len]; omega) as ⟨s17, hs17⟩
          rw [h5arr, h5len] at hs17
          have hfront_eq : specReplyFront reply extent =
              W4 ++ ([3, BitVec.ofNat 8 reply.result_code.val] ++ writeBE 2 reply.status_code.val ++
                [BitVec.ofNat 8 reply.refusal_code.val]) ++ List.replicate 7 0 := by
            simp [specReplyFront, W4, W3, W2, W1, List.append_assoc]
          have hfl : (specReplyFront reply extent).length = 40 := by
            simp [specReplyFront, writeBE_4, writeBE_6, writeBE_10, writeBE_2]
          set oct6 := oct5.from_slice s17
          have h6 : octA oct6 = specReplyFront reply extent ++ List.replicate (48 - (specReplyFront reply extent).length) 0 := by
            have hl : s17.val.length = 48 := len_of_oct oct5 s17 _ _ hs17
              (by simp [W4, W3, W2, W1, writeBE_4, writeBE_6, writeBE_10, writeBE_2])
            rw [octA_from_slice _ _ hl, hs17, hfl, hfront_eq]
            simp only [W4, W3, W2, W1, List.append_assoc, show (20 : Nat) - 5 = 7 + 8 from rfl,
              show (48 : Nat) - 40 = 8 from rfl, List.replicate_add]; rfl
          step with seal_header_spec oct6 .Response payload (specReplyFront reply extent)
            (by simp [hfl, absFrameKind, E2E.headerSize]) h6 as ⟨ph, hknd, habs⟩
          obtain ⟨u, hu⟩ := ucode_of_le_16 reply.status_code.val (checkResponseFields_status_le_16 _ _ _ hrf)
          have hrh := specReplyFront_eq_replyHeader reply extent u (by omega) (by omega) (by omega) hu hrf
          exact ⟨ph, u, specReplyFront reply extent, rfl, hu, hrh, hknd, habs⟩
        · obtain ⟨se, hse, hspec⟩ := hrf
          simp only [hspec, WP.spec_ok]
          exact ⟨err, rfl, hse⟩

end UpWireE2eCore
