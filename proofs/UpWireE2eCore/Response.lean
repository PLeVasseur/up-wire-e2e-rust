-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Stamp

/-!
# RPC response rows

`ResponseFields::decode` refines `E2E.checkResponseFields` with an exact error correspondence, and
`ReplyOutcome::to_fields` is its inverse, so every sendable outcome has a legal row. The status
numbers go through the extracted `up-core` code (`UCode`, `RefusalCode`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

theorem from_be_bytes_i32_toNat (a : Array U8 4#usize) :
    (core.num.I32.from_be_bytes a).bv.toNat = readBE (octA a) := by
  simp only [core.num.I32.from_be_bytes, I32.bv, BitVec.toNat_cast, fromBEBytes_toNat]; rfl

@[step]
theorem u16_to_i32_spec (x : U16) : response.u16_to_i32 x ⦃ r => r.val = (x.val : Int) ⦄ := by
  unfold response.u16_to_i32
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 2 x.bv] at ha
  have hget := array_getElem_of_toBEBytes a 2 x.val
  step as ⟨b0, hb0⟩
  step as ⟨b1, hb1⟩
  have hlist : ([0#u8.bv, 0#u8.bv, BitVec.ofNat 8 (x.val / 256 ^ (2 - 1 - 0)),
      BitVec.ofNat 8 (x.val / 256 ^ (2 - 1 - 1))] : Bytes) =
      [0#8, 0#8] ++ writeBE 2 x.val := by
    simp [writeBE_2]
  have hnat : (core.num.I32.from_be_bytes (Array.make 4#usize [0#u8, 0#u8, b0, b1])).bv.toNat = x.val := by
    rw [from_be_bytes_i32_toNat]
    simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
      hb0, hb1, hget 0 ha (by decide) rfl, hget 1 ha (by decide) rfl, mk8_bv]
    rw [hlist, readBE_append, readBE_writeBE]
    have hzero : readBE [0#8, 0#8] = 0 := by decide
    have hlt : x.val < 256 ^ 2 := by have := x.hBounds; norm_num at this ⊢; exact this
    rw [hzero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt]
  have hxlt : 2 * x.val < 2 ^ 32 := by have := x.hBounds; norm_num at this ⊢; omega
  change (core.num.I32.from_be_bytes (Array.make 4#usize [0#u8, 0#u8, b0, b1])).bv.toInt = (x.val : Int)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hnat]; exact hxlt), hnat]

/-- Abstract the pinned `up-core` code to the spec's `UCode`. -/
def absUCode : up_core.status.UCode → UCode
  | .Ok => .ok
  | .Cancelled => .cancelled
  | .Unknown => .unknown
  | .InvalidArgument => .invalidArgument
  | .DeadlineExceeded => .deadlineExceeded
  | .NotFound => .notFound
  | .AlreadyExists => .alreadyExists
  | .PermissionDenied => .permissionDenied
  | .ResourceExhausted => .resourceExhausted
  | .FailedPrecondition => .failedPrecondition
  | .Aborted => .aborted
  | .OutOfRange => .outOfRange
  | .Unimplemented => .unimplemented
  | .Internal => .internal
  | .Unavailable => .unavailable
  | .DataLoss => .dataLoss
  | .Unauthenticated => .unauthenticated

theorem absUCode_le (c : up_core.status.UCode) : (absUCode c).toNat ≤ 16 := by cases c <;> decide

@[step]
theorem ucode_wire_status_spec (c : up_core.status.UCode) :
    response.ucode_wire_status c ⦃ n => n.val = (absUCode c).toNat ⦄ := by
  cases c <;> simp [response.ucode_wire_status, absUCode, UCode.toNat]

@[step]
theorem ucode_to_i32_spec (c : up_core.status.UCode) :
    up_core.status.UCode.impl.to_i32 c ⦃ n => n.val = ((absUCode c).toNat : Int) ⦄ := by
  cases c <;> simp [up_core.status.UCode.impl.to_i32, absUCode, UCode.toNat]

theorem ucode_from_i32_spec (x : I32) :
    up_core.status.UCode.impl.from_i32 x ⦃ r =>
      match r with
      | some c => x.val = ((absUCode c).toNat : Int)
      | none => ¬ (0 ≤ x.val ∧ x.val ≤ 16) ⦄ := by
  unfold up_core.status.UCode.impl.from_i32
  split <;> try (simp only [WP.spec_ok]; rfl)
  rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  simp only [WP.spec_ok]
  rintro ⟨hl, hu⟩
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 ∨ x.val = 16 := by omega
  rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · exact h0 ((IScalar.eq_equiv _ _).mpr e)
  · exact h1 ((IScalar.eq_equiv _ _).mpr e)
  · exact h2 ((IScalar.eq_equiv _ _).mpr e)
  · exact h3 ((IScalar.eq_equiv _ _).mpr e)
  · exact h4 ((IScalar.eq_equiv _ _).mpr e)
  · exact h5 ((IScalar.eq_equiv _ _).mpr e)
  · exact h6 ((IScalar.eq_equiv _ _).mpr e)
  · exact h7 ((IScalar.eq_equiv _ _).mpr e)
  · exact h8 ((IScalar.eq_equiv _ _).mpr e)
  · exact h9 ((IScalar.eq_equiv _ _).mpr e)
  · exact h10 ((IScalar.eq_equiv _ _).mpr e)
  · exact h11 ((IScalar.eq_equiv _ _).mpr e)
  · exact h12 ((IScalar.eq_equiv _ _).mpr e)
  · exact h13 ((IScalar.eq_equiv _ _).mpr e)
  · exact h14 ((IScalar.eq_equiv _ _).mpr e)
  · exact h15 ((IScalar.eq_equiv _ _).mpr e)
  · exact h16 ((IScalar.eq_equiv _ _).mpr e)

theorem ucode_is_ok_spec (c : up_core.status.UCode) :
    up_core.status.UCode.impl.is_ok c ⦃ b => b = decide (absUCode c = .ok) ⦄ := by
  cases c <;> simp [up_core.status.UCode.impl.is_ok, absUCode]

theorem refusal_code_from_code_spec (c : up_core.status.UCode) :
    up_core.status.RefusalCode.impl.from_code c ⦃ r =>
      match r with
      | some rc => rc.refused_code = c ∧ absUCode c ≠ .ok
      | none => absUCode c = .ok ⦄ := by
  unfold up_core.status.RefusalCode.impl.from_code
  step with ucode_is_ok_spec as ⟨b, hb⟩
  split <;> simp_all

/-- The refusal-kind octet of a kind. -/
def kindCode : response.RefusalKind → Nat
  | .Stale => 1
  | .Duplicate => 2
  | .OutOfWindow => 3
  | .BelowFloor => 4
  | .Contended => 5
  | .Retired => 6
  | .Older => 7

theorem kindCode_range (k : response.RefusalKind) : 1 ≤ kindCode k ∧ kindCode k ≤ 7 := by
  cases k <;> decide

@[step]
theorem refusal_kind_wire_code_spec (k : response.RefusalKind) :
    response.RefusalKind.impl.wire_code k ⦃ n => n.val = kindCode k ⦄ := by
  cases k <;> simp [response.RefusalKind.impl.wire_code, kindCode]

theorem refusal_kind_from_wire_code_spec (x : U8) :
    response.RefusalKind.impl.from_wire_code x ⦃ r =>
      match r with
      | some k => x.val = kindCode k
      | none => ¬ (1 ≤ x.val ∧ x.val ≤ 7) ⦄ := by
  unfold response.RefusalKind.impl.from_wire_code
  split <;> try (simp only [WP.spec_ok]; rfl)
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [WP.spec_ok]
  rintro ⟨hl, hu⟩
  have h : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
  rcases h with e | e | e | e | e | e | e
  · exact h1 ((UScalar.eq_equiv _ _).mpr e)
  · exact h2 ((UScalar.eq_equiv _ _).mpr e)
  · exact h3 ((UScalar.eq_equiv _ _).mpr e)
  · exact h4 ((UScalar.eq_equiv _ _).mpr e)
  · exact h5 ((UScalar.eq_equiv _ _).mpr e)
  · exact h6 ((UScalar.eq_equiv _ _).mpr e)
  · exact h7 ((UScalar.eq_equiv _ _).mpr e)

/-- The `(result, status, refusal)` row of an outcome. -/
def outcomeRow : response.ReplyOutcome → Nat × Nat × Nat
  | .Value => (0, 0, 0)
  | .Failed c => (1, (absUCode c.refused_code).toNat, 0)
  | .FinalRefusal k => (2, 10, kindCode k)
  | .AdvisoryRefusal k => (3, 10, kindCode k)

/-- `RefusalCode` is never success: enforced by the private field of the `up-core` type. -/
def OutcomeWF : response.ReplyOutcome → Prop
  | .Failed c => absUCode c.refused_code ≠ .ok
  | _ => True

/-- Abstract the raw Rust row. -/
def rowOf (f : response.ResponseFields) : Nat × Nat × Nat := (f.result.val, f.status.val, f.refusal.val)

theorem check_eq (r s k : Nat) : E2E.checkResponseFields r s k =
    if 3 < r then .error (.fieldOutOfRange .result)
    else if r = 0 then
      (if s ≠ 0 then .error (.fieldOutOfRange .status)
       else if k ≠ 0 then .error (.fieldOutOfRange .refusalKind) else .ok ())
    else if r = 1 then
      (if ¬ (1 ≤ s ∧ s ≤ 16) then .error (.fieldOutOfRange .status)
       else if k ≠ 0 then .error (.fieldOutOfRange .refusalKind) else .ok ())
    else
      (if s ≠ 10 then .error (.fieldOutOfRange .status)
       else if ¬ (1 ≤ k ∧ k ≤ 7) then .error (.fieldOutOfRange .refusalKind) else .ok ()) := by
  unfold E2E.checkResponseFields
  match r with
  | 0 => simp
  | 1 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | 2 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | 3 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | n + 4 => simp

/-- The Boolean row rule accepts exactly the rows without a named fault. -/
theorem tuple_eq_check (r s k : Nat) :
    E2E.responseTuple r s k = true ↔ E2E.checkResponseFields r s k = .ok () := by
  rw [check_eq]
  unfold E2E.responseTuple
  match r with
  | 0 => simp; split_ifs <;> simp_all
  | 1 => simp; split_ifs <;> simp_all
  | 2 => simp; split_ifs <;> simp_all
  | 3 => simp; split_ifs <;> simp_all
  | n + 4 => simp

theorem ucode_toNat_eq_zero (c : up_core.status.UCode) : (absUCode c).toNat = 0 ↔ absUCode c = .ok := by
  cases c <;> decide

theorem outcomeRow_legal (o : response.ReplyOutcome) (h : OutcomeWF o) :
    E2E.checkResponseFields (outcomeRow o).1 (outcomeRow o).2.1 (outcomeRow o).2.2 = .ok () := by
  rw [check_eq]
  cases o with
  | Value => simp [outcomeRow]
  | Failed c =>
    have h1 := absUCode_le c.refused_code
    have h2 := (ucode_toNat_eq_zero c.refused_code).not.mpr h
    simp [outcomeRow]; omega
  | FinalRefusal k => have := kindCode_range k; simp [outcomeRow, this]
  | AdvisoryRefusal k => have := kindCode_range k; simp [outcomeRow, this]

theorem reply_outcome_to_fields_spec (o : response.ReplyOutcome) :
    response.ReplyOutcome.impl.to_fields o ⦃ f => rowOf f = outcomeRow o ⦄ := by
  unfold response.ReplyOutcome.impl.to_fields
  have hrs : response.REFUSED_STATUS.val = 10 := by simp [response.REFUSED_STATUS]
  cases o with
  | Value => simp [rowOf, outcomeRow]
  | Failed c =>
    simp only [up_core.status.RefusalCode.impl.code, bind_ok]
    step as ⟨n, hn⟩
    simp [rowOf, outcomeRow, hn]
  | FinalRefusal k =>
    simp only [bind_ok]; step as ⟨n, hn⟩; simp [rowOf, outcomeRow, hrs, hn]
  | AdvisoryRefusal k =>
    simp only [bind_ok]; step as ⟨n, hn⟩; simp [rowOf, outcomeRow, hrs, hn]

/-- Exact row decision: `Ok` iff the spec finds no fault, and the outcome is that row. -/
@[step]
theorem response_fields_decode_spec (f : response.ResponseFields) :
    response.ResponseFields.impl.decode f ⦃ r =>
      match r with
      | .Ok o => E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .ok () ∧
          outcomeRow o = rowOf f ∧ OutcomeWF o
      | .Err e => ∃ se, absSendError? e = some se ∧
          E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .error se ⦄ := by
  unfold response.ResponseFields.impl.decode
  simp only [check_eq]
  have hrs : response.REFUSED_STATUS.val = 10 := by simp [response.REFUSED_STATUS]
  split
  · rename_i h
    have h' : 3 < f.result.val := by scalar_tac
    simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [h']⟩
  rename_i h
  have h3 : ¬ 3 < f.result.val := by scalar_tac
  split
  · rename_i h0
    have h0' : f.result.val = 0 := by simp [h0]
    split
    · rename_i hs
      rw [bne_true_val] at hs
      have hs' : f.status.val ≠ 0 := by simpa using hs
      simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [hs']⟩
    · rename_i hs
      rw [bne_true_val, not_not] at hs
      have hs' : f.status.val = 0 := by simpa using hs
      split
      · rename_i hk
        rw [bne_true_val] at hk
        have hk' : f.refusal.val ≠ 0 := by simpa using hk
        simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [hs', hk']⟩
      · rename_i hk
        rw [bne_true_val, not_not] at hk
        have hk' : f.refusal.val = 0 := by simpa using hk
        simp [h0', hs', hk', outcomeRow, rowOf, OutcomeWF]
  rename_i h0
  have h0' : f.result.val ≠ 0 := fun e => h0 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
  split
  · rename_i h1
    have h1' : f.result.val = 1 := by simp [h1]
    step as ⟨st, hst⟩
    step with ucode_from_i32_spec as ⟨o, ho⟩
    rcases o with _ | code
    · simp only [hst] at ho
      simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [h1']; omega⟩
    · simp only [hst] at ho
      have ho' : f.status.val = (absUCode code).toNat := by exact_mod_cast ho
      have hle := absUCode_le code
      simp only
      step with refusal_code_from_code_spec as ⟨o1, ho1⟩
      rcases o1 with _ | rc
      · have := (ucode_toNat_eq_zero code).mpr ho1
        simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [h1']; omega⟩
      · obtain ⟨hrc, hne⟩ := ho1
        have hnz := (ucode_toNat_eq_zero code).not.mpr hne
        simp only
        split
        · rename_i hk
          rw [bne_true_val] at hk
          have hk' : f.refusal.val ≠ 0 := by simpa using hk
          simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [hk']; omega⟩
        · rename_i hk
          rw [bne_true_val, not_not] at hk
          have hk' : f.refusal.val = 0 := by simpa using hk
          simp only [WP.spec_ok, outcomeRow, rowOf, OutcomeWF, hrc, h1', ho', hk']
          exact ⟨by simp; omega, by simpa using hne⟩
  rename_i h1
  have h1' : f.result.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
  split
  · rename_i hs
    rw [bne_true_val, hrs] at hs
    simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [hs]⟩
  · rename_i hs
    rw [bne_true_val, not_not, hrs] at hs
    step with refusal_kind_from_wire_code_spec as ⟨o, ho⟩
    rcases o with _ | k
    · simp only at ho
      simp only [WP.spec_ok]; exact ⟨_, rfl, by simp [hs]; omega⟩
    · simp only at ho
      have hk := kindCode_range k
      simp only
      split
      · rename_i h2
        have h2' : f.result.val = 2 := by simp [h2]
        simp [outcomeRow, rowOf, OutcomeWF, h2', hs, ho, hk]
      · rename_i h2
        have h2' : f.result.val ≠ 2 := fun e => h2 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
        have h33 : f.result.val = 3 := by omega
        simp [outcomeRow, rowOf, OutcomeWF, h33, hs, ho, hk]

end UpWireE2eCore
