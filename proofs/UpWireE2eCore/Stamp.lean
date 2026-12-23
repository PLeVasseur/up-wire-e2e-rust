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
set_option linter.unnecessarySeqFocus false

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
  step as ⟨s128, hs128⟩
  step as ⟨sh, hsh⟩
  step as ⟨e128, he128⟩
  simp only [bind_ok, lift, WP.spec_ok]
  have hsval : s128.val = start.raw.val := by rw [hs128]; simp
  have heval : e128.val = entropy.val := by rw [he128]; simp
  have hshv : sh.val = start.raw.val * 2 ^ 32 := by
    rw [hsh, hsval, Nat.shiftLeft_eq]
    have : start.raw.val * 2 ^ 32 < 2 ^ 128 := by omega
    exact Nat.mod_eq_of_lt (by simpa [U128.size, U128.numBits] using this)
  have hent : entropy.val < 2 ^ 32 := by
    have := entropy.hBounds; simp [UScalarTy.numBits] at this; exact this
  have hv : (sh ||| e128).val = start.raw.val * 2 ^ 32 + entropy.val := by
    rw [UScalar.val_or, hshv, heval, mul_pow_or_add _ _ 32 hent]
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
