-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Common

/-!
# Checked counters, start times, incarnations and stamps

Refines `E2E.Stamp` of `UPProtocol.Spec.Wires.Profile`. The Rust fields are private, so every
value satisfies `CounterWF` / `StartWF` / `IncarnationWF`; the constructors below establish them.
Also the exact correspondence between `E2eError` and `E2E.Fault` / `E2E.SendError`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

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

/-- Abstract `stamp.SequenceStamp` to `Wires.E2E.Stamp`. -/
def absStamp (s : stamp.SequenceStamp) : E2E.Stamp := ⟨s.counter.raw.val, s.incarnation.raw.val⟩

def CounterWF (c : stamp.SequenceCounter) : Prop := c.raw.val < 2 ^ 48
def StartWF (s : stamp.StartMillis) : Prop := s.raw.val < 2 ^ 48
def IncarnationWF (i : stamp.Incarnation) : Prop := i.raw.val < 2 ^ 80
def StampWF (s : stamp.SequenceStamp) : Prop := CounterWF s.counter ∧ IncarnationWF s.incarnation

theorem counter_bound_val : stamp.COUNTER_BOUND.val = 2 ^ 48 := by simp [stamp.COUNTER_BOUND]
theorem incarnation_bound_val : stamp.INCARNATION_BOUND.val = 2 ^ 80 := by simp [stamp.INCARNATION_BOUND]

theorem sequence_counter_new_spec (raw : U64) :
    stamp.SequenceCounter.impl.new raw ⦃ r =>
      match r with
      | .Ok c => c.raw = raw ∧ CounterWF c
      | .Err e => raw.val ≥ 2 ^ 48 ∧ absSendError? e = some (.fieldOutOfRange .counter) ⦄ := by
  unfold stamp.SequenceCounter.impl.new
  have hb := counter_bound_val
  split
  · simp only [WP.spec_ok, CounterWF, true_and]; scalar_tac
  · simp only [WP.spec_ok, absSendError?, and_true]; scalar_tac

theorem start_millis_new_spec (raw : U64) :
    stamp.StartMillis.impl.new raw ⦃ r =>
      match r with
      | .Ok s => s.raw = raw ∧ StartWF s
      | .Err e => raw.val ≥ 2 ^ 48 ∧ absSendError? e = some .start ⦄ := by
  unfold stamp.StartMillis.impl.new
  have hb := counter_bound_val
  split
  · simp only [WP.spec_ok, StartWF, true_and]; scalar_tac
  · simp only [WP.spec_ok, absSendError?, and_true]; scalar_tac

theorem incarnation_new_spec (raw : U128) :
    stamp.Incarnation.impl.new raw ⦃ r =>
      match r with
      | .Ok i => i.raw = raw ∧ IncarnationWF i
      | .Err e => raw.val ≥ 2 ^ 80 ∧ absSendError? e = some (.fieldOutOfRange .incarnation) ⦄ := by
  unfold stamp.Incarnation.impl.new
  have hb := incarnation_bound_val
  split
  · simp only [WP.spec_ok, IncarnationWF, true_and]; scalar_tac
  · simp only [WP.spec_ok, absSendError?, and_true]; scalar_tac

/-- Ten incarnation octets are the six start octets and the four entropy octets of `E2E.common`. -/
theorem writeBE_incarnation (n : Nat) :
    writeBE 10 n = writeBE 6 (n / 2 ^ 32) ++ writeBE 4 (n % 2 ^ 32) := by
  have h : ∀ k, k ≤ 24 → BitVec.ofNat 8 (n % 2 ^ 32 / 2 ^ k) = BitVec.ofNat 8 (n / 2 ^ k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have e : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have h0 := h 0 (by omega)
  simp only [Nat.pow_zero, Nat.div_one] at h0
  simp only [writeBE_10, writeBE_6, writeBE_4, h 24 (by omega), h 16 (by omega), h 8 (by omega), h0,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rfl

theorem incarnation_from_start_spec (start : stamp.StartMillis) (entropy : U32) (hs : StartWF start) :
    stamp.Incarnation.impl.from_start start entropy ⦃ i =>
      i.raw.val = start.raw.val * 2 ^ 32 + entropy.val ∧ IncarnationWF i ⦄ := by
  unfold stamp.Incarnation.impl.from_start
  unfold StartWF at hs
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 8 start.raw.bv] at ha
  have hsget := array_getElem_of_toBEBytes a 8 start.raw.val
  step as ⟨s0, hs0⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, hs6⟩
  step as ⟨s7, hs7⟩
  step as ⟨a1, ha1⟩
  rw [toBEBytes_eq_writeBE 4 entropy.bv] at ha1
  have heget := array_getElem_of_toBEBytes a1 4 entropy.val
  step as ⟨e0, he0⟩
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  simp only [lift, bind_ok, WP.spec_ok]
  have hv : (core.num.U128.from_be_bytes (Array.make 16#usize [
      0#u8, 0#u8, 0#u8, 0#u8, s0, s1, s2, s3, s4, s5, s6, s7, e0, e1, e2, e3])).val =
      start.raw.val * 2 ^ 32 + entropy.val := by
    rw [from_be_bytes_u128_val]
    simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, he0, he1, he2, he3,
      hsget 0 ha (by decide) rfl, hsget 1 ha (by decide) rfl,
      hsget 2 ha (by decide) rfl, hsget 3 ha (by decide) rfl,
      hsget 4 ha (by decide) rfl, hsget 5 ha (by decide) rfl,
      hsget 6 ha (by decide) rfl, hsget 7 ha (by decide) rfl,
      heget 0 ha1 (by decide) rfl, heget 1 ha1 (by decide) rfl,
      heget 2 ha1 (by decide) rfl, heget 3 ha1 (by decide) rfl, mk8_bv]
    have hlist : ([0#u8.bv, 0#u8.bv, 0#u8.bv, 0#u8.bv,
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 0)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 1)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 2)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 3)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 4)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 5)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 6)),
        BitVec.ofNat 8 (start.raw.val / 256 ^ (8 - 1 - 7)),
        BitVec.ofNat 8 (entropy.val / 256 ^ (4 - 1 - 0)),
        BitVec.ofNat 8 (entropy.val / 256 ^ (4 - 1 - 1)),
        BitVec.ofNat 8 (entropy.val / 256 ^ (4 - 1 - 2)),
        BitVec.ofNat 8 (entropy.val / 256 ^ (4 - 1 - 3))] : Bytes) =
        ([0#8, 0#8, 0#8, 0#8] ++ writeBE 8 start.raw.val) ++ writeBE 4 entropy.val := by
      simp [writeBE_8, writeBE_4]
    rw [hlist, readBE_append, readBE_append, readBE_writeBE, readBE_writeBE]
    have hzero : readBE [0#8, 0#8, 0#8, 0#8] = 0 := by decide
    have hs_lt : start.raw.val < 256 ^ 8 := by have := start.raw.hBounds; norm_num at this ⊢; exact this
    have he_lt : entropy.val < 256 ^ 4 := by have := entropy.hBounds; norm_num at this ⊢; exact this
    rw [hzero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt he_lt,
      writeBE_length]
    norm_num
  have hent : entropy.val < 2 ^ 32 := by
    have := entropy.hBounds; simp [UScalarTy.numBits] at this; exact this
  exact ⟨hv, by unfold IncarnationWF; dsimp only; rw [hv]; omega⟩

/-- `from_start` never fails, also outside `StartWF` (which the Rust type rules out). -/
theorem incarnation_from_start_total (start : stamp.StartMillis) (entropy : U32) :
    stamp.Incarnation.impl.from_start start entropy ⦃ i =>
      StartWF start → i.raw.val = start.raw.val * 2 ^ 32 + entropy.val ∧ IncarnationWF i ⦄ := by
  by_cases h : StartWF start
  · exact WP.spec_mono (incarnation_from_start_spec start entropy h) (fun _ hr _ => hr)
  · unfold stamp.Incarnation.impl.from_start
    step*

end UpWireE2eCore
