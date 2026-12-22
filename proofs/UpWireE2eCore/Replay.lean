-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Common
import UPProtocol.Spec.Wires.Window

/-!
# 64-position RW1 replay window, sequence stamps, and refusal taxonomy

Refines `UPProtocol.Spec.Wires.Window` (`Route`, `Cause`, `refusalKind`, `Window`,
`start`, `bit`, `slide`, `mark`, `evicted`, `judge`, `history`) and `E2E.Stamp`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem testBit_one' (i : Nat) : Nat.testBit 1 i = decide (i = 0) := by
  have := Nat.testBit_two_pow_sub_one 1 i
  simp only [pow_one, Nat.add_one_sub_one] at this
  rw [this]; simp

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- Abstract `replay.ReplayRoute` to `Wires.Replay.Route`. -/
def absRoute : replay.ReplayRoute → Replay.Route
  | .Topic => .topic
  | .Request => .request

/-- Abstract `replay.ReplayRefusal` to `Wires.Replay.Cause`. -/
def absRefusal : replay.ReplayRefusal → Replay.Cause
  | .BelowFloor => .belowFloor
  | .OutOfWindow => .outOfWindow
  | .Duplicate => .duplicate
  | .LateTopic => .lateTopic
  | .Stale => .stale
  | .Retired => .retired
  | .Older => .older
  | .Contended => .contended

/-- Abstract `replay.SequenceStamp` to `Wires.E2E.Stamp`. -/
def absStamp (s : replay.SequenceStamp) : E2E.Stamp := ⟨s.counter.val, s.incarnation.val⟩

/-- Abstract `replay.ReplayWindow` to `Wires.Replay.Window`. -/
def absWindow (w : replay.ReplayWindow) : Replay.Window :=
  ⟨w.epoch_floor.val, w.high_water.val, Vector.ofFn fun i => w.arrival_mask.val.testBit i.val⟩

/-- Abstract `replay.ReplayDecision` to `Wires.Replay.Judgment`. -/
def absDecision (d : replay.ReplayDecision) : Replay.Judgment :=
  ⟨absWindow d.window, d.refusal.map absRefusal, d.lost.val, d.gap⟩

/-- Well-formedness invariant of `ReplayWindow` (`floor <= high`), preserved by all transitions. -/
def WindowWF (w : replay.ReplayWindow) : Prop :=
  w.epoch_floor.val ≤ w.high_water.val

@[step]
theorem refusal_wire_code_spec (r : replay.ReplayRefusal) :
    replay.ReplayRefusal.impl.wire_code r ⦃ c => c.map UScalar.val = Replay.refusalKind (absRefusal r) ⦄ := by
  cases r <;> simp [replay.ReplayRefusal.impl.wire_code, absRefusal, Replay.refusalKind]

@[step]
theorem sequence_stamp_new_spec (c : U64) (inc : U128) :
    replay.SequenceStamp.impl.new c inc ⦃ s => absStamp s = ⟨c.val, inc.val⟩ ⦄ := by
  simp [replay.SequenceStamp.impl.new, absStamp]

@[step]
theorem sequence_stamp_is_wire_valid_spec (s : replay.SequenceStamp) :
    replay.SequenceStamp.impl.is_wire_valid s ⦃ b => b = decide (s.counter.val < 2 ^ 48 ∧ s.incarnation.val < 2 ^ 80) ⦄ := by
  unfold replay.SequenceStamp.impl.is_wire_valid
  have hc : replay.COUNTER_BOUND.val = 2 ^ 48 := by simp [replay.COUNTER_BOUND]
  have hi : replay.INCARNATION_BOUND.val = 2 ^ 80 := by simp [replay.INCARNATION_BOUND]
  split <;> simp_all <;> scalar_tac

@[step]
theorem sequence_stamp_from_parts_spec (counter start_millis : U64) (entropy : U32) :
    replay.SequenceStamp.impl.from_parts counter start_millis entropy
      ⦃ r => r.map absStamp =
        if counter.val < 2 ^ 48 ∧ start_millis.val < 2 ^ 48 then
          some ⟨counter.val, start_millis.val * 2 ^ 32 + entropy.val⟩
        else none ⦄ := by
  unfold replay.SequenceStamp.impl.from_parts
  have hc : replay.COUNTER_BOUND.val = 2 ^ 48 := by simp [replay.COUNTER_BOUND]
  by_cases h1 : counter < replay.COUNTER_BOUND
  · simp only [h1, ↓reduceIte]
    by_cases h2 : start_millis < replay.COUNTER_BOUND
    · simp only [h2, ↓reduceIte]
      have h1' : counter.val < 2 ^ 48 := by scalar_tac
      have h2' : start_millis.val < 2 ^ 48 := by scalar_tac
      step as ⟨s128, hs128⟩
      step as ⟨sh, hsh⟩
      step as ⟨e128, he128⟩
      simp only [bind_ok, lift, WP.spec_ok, Option.map_some, h1', h2', and_self, ↓reduceIte,
        absStamp, E2E.Stamp.mk.injEq, true_and]
      have hsval : s128.val = start_millis.val := by rw [hs128]; simp
      have heval : e128.val = entropy.val := by rw [he128]; simp
      have hshv : sh.val = start_millis.val * 2 ^ 32 := by
        rw [hsh, hsval, Nat.shiftLeft_eq]
        have : start_millis.val * 2 ^ 32 < 2 ^ 128 := by omega
        exact Nat.mod_eq_of_lt (by simpa [U128.size, U128.numBits] using this)
      have hent : entropy.val < 2 ^ 32 := by
        have := entropy.hBounds; simp [UScalarTy.numBits] at this; exact this
      rw [UScalar.val_or, hshv, heval, mul_pow_or_add _ _ 32 hent]
    · have h2' : ¬ start_millis.val < 2 ^ 48 := by scalar_tac
      simp [h2]; omega
  · have h1' : ¬ counter.val < 2 ^ 48 := by scalar_tac
    simp [h1]; omega

@[step]
theorem replay_start_spec (c : U64) :
    replay.ReplayWindow.impl.start c ⦃ w => absWindow w = Replay.start c.val ∧ WindowWF w ⦄ := by
  simp only [replay.ReplayWindow.impl.start, WP.spec_ok, absWindow, Replay.start, Replay.Window.mk.injEq,
    WindowWF, le_refl, and_true, true_and]
  have : (checksum.U64_ALL_ONES).val = 2 ^ 64 - 1 := u64_all_ones_val
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
  rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]

@[step]
theorem replay_floor_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.floor w ⦃ f => f = w.epoch_floor ∧ f.val = (absWindow w).floor ⦄ := by
  simp [replay.ReplayWindow.impl.floor, absWindow]

@[step]
theorem replay_high_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.high w ⦃ h => h = w.high_water ∧ h.val = (absWindow w).high ⦄ := by
  simp [replay.ReplayWindow.impl.high, absWindow]

theorem bit_ofFn (f h s : Nat) (i : Nat) :
    Replay.bit ⟨f, h, Vector.ofFn fun j => s.testBit j.val⟩ i = (decide (i < 64) && s.testBit i) := by
  unfold Replay.bit; split <;> simp_all

theorem absWindow_bit (w : replay.ReplayWindow) (i : Nat) :
    Replay.bit (absWindow w) i = (decide (i < 64) && w.arrival_mask.val.testBit i) := by
  unfold Replay.bit absWindow; split <;> simp_all

@[step]
theorem replay_seen_mask_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.seen_mask w ⦃ m =>
      m = w.arrival_mask ∧ ∀ i : Nat, i < 64 → m.val.testBit i = Replay.bit (absWindow w) i ⦄ := by
  simp only [replay.ReplayWindow.impl.seen_mask, WP.spec_ok, true_and]
  intro i hi
  rw [absWindow_bit]; simp [hi]

theorem wrapping_shr_u64_val (x offset : U64) (ho : offset.val < 64) :
    (core.num.U64.wrapping_shr x (UScalar.cast UScalarTy.U32 offset)).val = x.val >>> offset.val := by
  have hc : (UScalar.cast UScalarTy.U32 offset).val = offset.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  change (UScalar.wrapping_shr x (UScalar.cast UScalarTy.U32 offset)).bv.toNat = x.bv.toNat >>> offset.bv.toNat
  simp only [UScalar.wrapping_shr, BitVec.toNat_ushiftRight, UScalarTy.numBits]
  change x.bv.toNat >>> ((UScalar.cast UScalarTy.U32 offset).val % 64) = _
  rw [hc, Nat.mod_eq_of_lt ho]; rfl

theorem wrapping_shl_u64_val (x d : U64) (hd : d.val < 64) :
    (core.num.U64.wrapping_shl x (UScalar.cast UScalarTy.U32 d)).val = (x.val <<< d.val) % 2 ^ 64 := by
  have hc : (UScalar.cast UScalarTy.U32 d).val = d.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  change (UScalar.wrapping_shl x (UScalar.cast UScalarTy.U32 d)).bv.toNat = (x.bv.toNat <<< d.bv.toNat) % 2 ^ 64
  simp only [UScalar.wrapping_shl, BitVec.toNat_shiftLeft, UScalarTy.numBits]
  change (x.bv.toNat <<< ((UScalar.cast UScalarTy.U32 d).val % 64)) % 2 ^ 64 = _
  rw [hc, Nat.mod_eq_of_lt hd]; rfl

@[step]
theorem replay_is_seen_spec (w : replay.ReplayWindow) (i : U64) :
    replay.ReplayWindow.impl.is_seen w i ⦃ b => b = Replay.bit (absWindow w) i.val ⦄ := by
  unfold replay.ReplayWindow.impl.is_seen
  rw [absWindow_bit]
  split
  · rename_i h
    have h64 : i.val < 64 := by simp [replay.WINDOW_WIDTH] at h; scalar_tac
    simp only [bind_ok, lift, WP.spec_ok, UScalar.eq_equiv, UScalar.val_and, wrapping_shr_u64_val w.arrival_mask i h64]
    have : (1#u64).val = 1 := rfl
    rw [this]
    simp only [h64, decide_true, Bool.true_and]
    by_cases hb : w.arrival_mask.val.testBit i.val = true
    · simp [hb, (shr_and_one_eq_one _ _).mpr hb]
    · have hb' : w.arrival_mask.val.testBit i.val = false := by simpa using hb
      simp [hb', (shr_and_one_eq_zero _ _).mpr hb']
  · rename_i h
    have h64 : ¬ i.val < 64 := by simp [replay.WINDOW_WIDTH] at h; scalar_tac
    simp [h64]

/-- Guarded internal `slide`: advances iff `counter > high_water`, preserving monotonicity. -/
@[step]
theorem replay_slide_spec (w : replay.ReplayWindow) (c : U64) :
    replay.ReplayWindow.impl.slide w c ⦃ w' =>
      (absWindow w' = if w.high_water.val < c.val then Replay.slide (absWindow w) c.val else absWindow w) ∧
      w.high_water.val ≤ w'.high_water.val ∧
      w'.epoch_floor = w.epoch_floor ⦄ := by
  unfold replay.ReplayWindow.impl.slide
  by_cases hle : c ≤ w.high_water
  · have hnot : ¬ w.high_water.val < c.val := by scalar_tac
    simp only [hle, hnot, ↓reduceIte, WP.spec_ok, le_refl, and_self]
  · have hgt : w.high_water.val < c.val := by scalar_tac
    simp only [hle, hgt, ↓reduceIte, lift, bind_ok, Replay.slide, absWindow]
    have hd : (core.num.U64.saturating_sub c w.high_water).val = c.val - w.high_water.val := by
      change (UScalar.saturating_sub c w.high_water).val = _; exact sat_sub_val c w.high_water
    split
    · rename_i hge
      have hge' : 64 ≤ c.val - w.high_water.val := by simp [replay.WINDOW_WIDTH] at hge; scalar_tac
      simp only [WP.spec_ok, Replay.Window.mk.injEq, true_and]
      refine ⟨?_, Nat.le_of_lt hgt, trivial⟩
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn]
      have : (1#u64).val = 1 := rfl
      rw [this, testBit_one']
      by_cases h0 : i = 0
      · simp [h0]
      · have : i < c.val - w.high_water.val := by omega
        simp [h0, this]
    · rename_i hlt
      have hlt' : (core.num.U64.saturating_sub c w.high_water).val < 64 := by simp [replay.WINDOW_WIDTH] at hlt; scalar_tac
      simp only [bind_ok, lift, WP.spec_ok, Replay.Window.mk.injEq, true_and, UScalar.val_or,
        wrapping_shl_u64_val _ _ hlt']
      refine ⟨?_, Nat.le_of_lt hgt, trivial⟩
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn]
      have : (1#u64).val = 1 := rfl
      rw [Nat.testBit_or, this, testBit_one', Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, bit_ofFn, hd]
      by_cases h0 : i = 0
      · simp [h0]
      · by_cases hid : i < c.val - w.high_water.val
        · simp [h0, hid]; omega
        · have : i - (c.val - w.high_water.val) < 64 := by omega
          simp [h0, hid, hi, this]; omega

/-- Guarded internal `mark`: marks iff `epoch_floor <= counter <= high_water`. -/
@[step]
theorem replay_mark_spec (w : replay.ReplayWindow) (c : U64) :
    replay.ReplayWindow.impl.mark w c ⦃ w' =>
      (absWindow w' = if w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val
        then Replay.mark (absWindow w) c.val else absWindow w) ∧
      w'.epoch_floor = w.epoch_floor ∧ w'.high_water = w.high_water ⦄ := by
  unfold replay.ReplayWindow.impl.mark
  by_cases hlo : c < w.epoch_floor
  · have hnot : ¬ (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val) := by scalar_tac
    simp only [hlo, hnot, ↓reduceIte, WP.spec_ok, and_self]
  · by_cases hhi : c > w.high_water
    · have hnot : ¬ (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val) := by scalar_tac
      simp only [hlo, hhi, hnot, ↓reduceIte, WP.spec_ok, and_self]
    · have hin : w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val := by constructor <;> scalar_tac
      simp only [hlo, hhi, hin, and_self, ↓reduceIte, lift, bind_ok]
      have hk : (core.num.U64.saturating_sub w.high_water c).val = w.high_water.val - c.val := by
        change (UScalar.saturating_sub w.high_water c).val = _; exact sat_sub_val w.high_water c
      by_cases h2 : core.num.U64.saturating_sub w.high_water c ≥ replay.WINDOW_WIDTH
      · have hx : w.high_water.val - c.val ≥ 64 := by simp [replay.WINDOW_WIDTH] at h2; omega
        simp only [h2, ↓reduceIte, WP.spec_ok, Replay.mark, absWindow, Replay.Window.mk.injEq, true_and, and_true]
        apply Vector.ext
        intro i hi
        simp [bit_ofFn, hi, show i ≠ w.high_water.val - c.val by omega]
      · simp only [h2, ↓reduceIte, bind_ok, lift, WP.spec_ok, Replay.mark, absWindow, Replay.Window.mk.injEq, true_and, and_true]
        have hlt : (core.num.U64.saturating_sub w.high_water c).val < 64 := by simp [replay.WINDOW_WIDTH] at h2; omega
        apply Vector.ext
        intro i hi
        simp only [Vector.getElem_ofFn, UScalar.val_or, wrapping_shl_u64_val _ _ hlt]
        have : (1#u64).val = 1 := rfl
        rw [Nat.testBit_or, this, Nat.one_shiftLeft,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.testBit_two_pow, bit_ofFn, hk]
        by_cases hi' : i = w.high_water.val - c.val
        · simp [hi']
        · simp [hi', hi]; omega

/-- The eviction predicate on natural positions. -/
def evictPred (w : replay.ReplayWindow) (d : Nat) (n : Nat) : Bool :=
  decide (64 ≤ n + d ∧ w.epoch_floor.val + n ≤ w.high_water.val) && !w.arrival_mask.val.testBit n

theorem evicted_eq (w : replay.ReplayWindow) (d : Nat) :
    Replay.evicted (absWindow w) d = (List.range 64).countP (evictPred w d) := by
  unfold Replay.evicted
  rw [← map_val_finRange, List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp, evictPred, absWindow, Vector.getElem_ofFn]
  exact Iff.rfl

theorem evicted_loop_unfold (mask d span count idx : U64) :
    replay.ReplayWindow.impl.evicted_loop mask d span count idx =
      (do let r ← replay.ReplayWindow.impl.evicted_loop.body mask d span count idx
          match r with
          | ControlFlow.cont (a, j) => replay.ReplayWindow.impl.evicted_loop mask d span a j
          | ControlFlow.done x => ok x) := by
  rw [replay.ReplayWindow.impl.evicted_loop, loop.eq_1]
  congr 1; funext r; rcases r with ⟨a, j⟩ | x <;> rfl

theorem evicted_loop_spec (w : replay.ReplayWindow) (d span : U64)
    (hfh : w.epoch_floor.val ≤ w.high_water.val) (hspan : span.val = w.high_water.val - w.epoch_floor.val) :
    ∀ (t : Nat) (n i : U64), 64 - i.val = t → i.val ≤ 64 → n.val ≤ i.val →
      replay.ReplayWindow.impl.evicted_loop w.arrival_mask d span n i
        ⦃ r => r.val = n.val + (List.range' i.val (64 - i.val)).countP (evictPred w d.val) ⦄ := by
  intro t
  induction t with
  | zero =>
    intro n i ht hi hn
    rw [evicted_loop_unfold]
    unfold replay.ReplayWindow.impl.evicted_loop.body
    have : ¬ i < replay.WINDOW_WIDTH := by simp [replay.WINDOW_WIDTH]; scalar_tac
    simp only [this, ↓reduceIte, bind_ok, WP.spec_ok]
    have : 64 - i.val = 0 := by omega
    simp [this]
  | succ t ih =>
    intro n i ht hi hn
    rw [evicted_loop_unfold]
    unfold replay.ReplayWindow.impl.evicted_loop.body
    have hlt : i < replay.WINDOW_WIDTH := by simp [replay.WINDOW_WIDTH]; scalar_tac
    have hlt' : i.val < 64 := by omega
    have hW : replay.WINDOW_WIDTH.val = 64 := by simp [replay.WINDOW_WIDTH]
    have hm : (core.num.U64.saturating_sub replay.WINDOW_WIDTH i).val = 64 - i.val := by
      change (UScalar.saturating_sub _ _).val = _; rw [sat_sub_val, hW]
    have hi3 : (core.num.U64.saturating_add i 1#u64).val = i.val + 1 :=
      sat_add_val_of_le i 1#u64 (by scalar_tac)
    have hr : List.range' i.val (64 - i.val) = i.val :: List.range' (i.val + 1) (64 - (i.val + 1)) := by
      rw [show 64 - i.val = (64 - (i.val + 1)) + 1 by omega, List.range'_succ]
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hstep : (if core.num.U64.saturating_sub replay.WINDOW_WIDTH i ≤ d then
        if i ≤ span then
          if (core.num.U64.wrapping_shr w.arrival_mask (UScalar.cast UScalarTy.U32 i) &&& 1#u64) = 0#u64
          then ok (core.num.U64.saturating_add n 1#u64) else ok n
        else ok n
      else ok n : Result U64)
        ⦃ n1 => n1.val = n.val + (if evictPred w d.val i.val then 1 else 0) ∧ n1.val ≤ i.val + 1 ⦄ := by
      by_cases h1 : core.num.U64.saturating_sub replay.WINDOW_WIDTH i ≤ d
      · simp only [show (core.num.U64.saturating_sub replay.WINDOW_WIDTH i ≤ d) = True from eq_true h1, ↓reduceIte]
        by_cases h2 : i ≤ span
        · simp only [show (i ≤ span) = True from eq_true h2, ↓reduceIte]
          by_cases h3 : (core.num.U64.wrapping_shr w.arrival_mask (UScalar.cast UScalarTy.U32 i) &&& 1#u64) = 0#u64
          · simp only [show ((core.num.U64.wrapping_shr w.arrival_mask (UScalar.cast UScalarTy.U32 i) &&& 1#u64) = 0#u64) = True from eq_true h3, ↓reduceIte, WP.spec_ok]
            have hb : w.arrival_mask.val.testBit i.val = false := by
              rw [← shr_and_one_eq_zero]
              have := (UScalar.eq_equiv _ _).mp h3
              simpa [UScalar.val_and, wrapping_shr_u64_val w.arrival_mask i hlt'] using this
            have hq : evictPred w d.val i.val = true := by
              simp only [evictPred, hb, Bool.not_false, Bool.and_true, decide_eq_true_eq]; scalar_tac
            have hn1 : (core.num.U64.saturating_add n 1#u64).val = n.val + 1 :=
              sat_add_val_of_le n 1#u64 (by scalar_tac)
            simp only [hq, ↓reduceIte, hn1]; exact ⟨trivial, by omega⟩
          · simp only [show ((core.num.U64.wrapping_shr w.arrival_mask (UScalar.cast UScalarTy.U32 i) &&& 1#u64) = 0#u64) = False from eq_false h3, ↓reduceIte, WP.spec_ok]
            have hb : w.arrival_mask.val.testBit i.val = true := by
              rw [← shr_and_one_eq_one]
              have h3' : ¬ (core.num.U64.wrapping_shr w.arrival_mask (UScalar.cast UScalarTy.U32 i) &&& 1#u64).val = 0 :=
                fun h => h3 ((UScalar.eq_equiv _ _).mpr (by simpa using h))
              simp only [UScalar.val_and, wrapping_shr_u64_val w.arrival_mask i hlt'] at h3'
              have : (w.arrival_mask.val >>> i.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
              have : (1#u64).val = 1 := rfl
              simp only [this] at h3'; omega
            have hq : evictPred w d.val i.val = false := by simp [evictPred, hb]
            simp only [hq]; simp; omega
        · simp only [show (i ≤ span) = False from eq_false h2, ↓reduceIte, WP.spec_ok]
          have hq : evictPred w d.val i.val = false := by simp only [evictPred]; simp; scalar_tac
          simp only [hq]; simp; omega
      · simp only [show (core.num.U64.saturating_sub replay.WINDOW_WIDTH i ≤ d) = False from eq_false h1, ↓reduceIte, WP.spec_ok]
        have hq : evictPred w d.val i.val = false := by simp only [evictPred]; simp; scalar_tac
        simp only [hq]; simp; omega
    step with hstep as ⟨n1, hn1, hn1b⟩
    have := ih n1 (core.num.U64.saturating_add i 1#u64) (by omega) (by omega) (by omega)
    apply WP.spec_mono this
    intro r hr'
    rw [hr', hn1, hi3, hr, List.countP_cons]
    split <;> simp; omega

@[step]
theorem replay_evicted_spec (w : replay.ReplayWindow) (d : U64) :
    replay.ReplayWindow.impl.evicted w d
      ⦃ r => r.val = Replay.evicted (absWindow w) d.val ∧ r.val ≤ 64 ⦄ := by
  unfold replay.ReplayWindow.impl.evicted
  rw [evicted_eq]
  split
  · rename_i hgt
    simp only [WP.spec_ok]
    have hz : (List.range 64).countP (evictPred w d.val) = 0 := by
      rw [List.countP_eq_zero]
      intro a _
      simp only [evictPred, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_and]
      intro h; exfalso; have := of_decide_eq_true h; scalar_tac
    rw [hz]; simp
  · rename_i hle
    have hfh : w.epoch_floor.val ≤ w.high_water.val := by scalar_tac
    have hspan : (core.num.U64.saturating_sub w.high_water w.epoch_floor).val = w.high_water.val - w.epoch_floor.val := by
      change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val w.high_water w.epoch_floor
    simp only [lift, bind_ok]
    step with evicted_loop_spec w d (core.num.U64.saturating_sub w.high_water w.epoch_floor) hfh hspan 64 0#u64 0#u64 rfl (by simp) (by simp) as ⟨r, hr⟩
    have hle64 : (List.range' 0 64).countP (evictPred w d.val) ≤ 64 := by
      simpa using List.countP_le_length (p := evictPred w d.val) (l := List.range' 0 64)
    rw [hr]
    exact ⟨by simp [List.range_eq_range'], by simpa using hle64⟩

@[simp] theorem absWindow_floor (w : replay.ReplayWindow) : (absWindow w).floor = w.epoch_floor.val := rfl
@[simp] theorem absWindow_high (w : replay.ReplayWindow) : (absWindow w).high = w.high_water.val := rfl

@[step]
theorem replay_refuse_spec (w : replay.ReplayWindow) (cause : replay.ReplayRefusal) :
    replay.refuse w cause ⦃ d => absDecision d = ⟨absWindow w, some (absRefusal cause), 0, false⟩ ∧ d.window = w ⦄ := by
  simp [replay.refuse, absDecision]

/-- The spec's refusal for an unseen in-window counter. -/
def lateRefusal (r : Replay.Route) : Option Replay.Cause :=
  if r = Replay.Route.topic then some Replay.Cause.lateTopic else none

/-- The spec's judgment for an unseen in-window counter. -/
def lateJudgment (r : Replay.Route) (w : Replay.Window) (c : Nat) : Replay.Judgment :=
  { window := Replay.mark w c, refusal := lateRefusal r }

@[step]
theorem replay_judge_spec (w : replay.ReplayWindow) (route : replay.ReplayRoute) (c : U64) :
    replay.ReplayWindow.impl.judge w route c
      ⦃ d => absDecision d = Replay.judge (absRoute route) (absWindow w) c.val ∧
        w.high_water.val ≤ d.window.high_water.val ∧
        d.window.epoch_floor = w.epoch_floor ⦄ := by
  unfold replay.ReplayWindow.impl.judge Replay.judge
  have hW : replay.WINDOW_WIDTH.val = 64 := by simp [replay.WINDOW_WIDTH]
  by_cases h1 : c > w.high_water
  · have h1' : c.val > w.high_water.val := by scalar_tac
    simp only [show (c > w.high_water) = True from eq_true h1, ↓reduceIte, absWindow_high, h1', lift, bind_ok]
    have hd : (core.num.U64.saturating_sub c w.high_water).val = c.val - w.high_water.val := by
      change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val c w.high_water
    have hb : (core.num.U64.saturating_sub (core.num.U64.saturating_sub c w.high_water) replay.WINDOW_WIDTH).val =
        (c.val - w.high_water.val) - 64 := by
      change (UScalar.saturating_sub _ _).val = _; rw [sat_sub_val, hd, hW]
    step as ⟨ev, hev, hev64⟩
    have hlost : (core.num.U64.saturating_add ev (core.num.U64.saturating_sub (core.num.U64.saturating_sub c w.high_water) replay.WINDOW_WIDTH)).val =
        ev.val + ((c.val - w.high_water.val) - 64) := by
      change (UScalar.saturating_add _ _).val = _
      have hle_max : ev.val + (core.num.U64.saturating_sub (core.num.U64.saturating_sub c w.high_water) replay.WINDOW_WIDTH).val ≤ UScalar.max UScalarTy.U64 := by
        rw [hb]; scalar_tac
      rw [sat_add_val_of_le ev _ hle_max, hb]
    step as ⟨w1, hw1, hmono, hfl⟩
    simp only [h1', ↓reduceIte] at hw1
    simp only [absDecision, Option.map_none, Replay.Judgment.mk.injEq, hw1, true_and]
    refine ⟨⟨by rw [hlost, hev, hd], ?_⟩, hmono, hfl⟩
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> scalar_tac
  · have h1' : ¬ c.val > w.high_water.val := by scalar_tac
    simp only [show (c > w.high_water) = False from eq_false h1, ↓reduceIte, absWindow_high, absWindow_floor, h1']
    by_cases h2 : c < w.epoch_floor
    · have h2' : c.val < w.epoch_floor.val := by scalar_tac
      simp only [show (c < w.epoch_floor) = True from eq_true h2, ↓reduceIte, h2']
      step as ⟨d, hd, hdw⟩; simp [hd, hdw, absRefusal]
    · have h2' : ¬ c.val < w.epoch_floor.val := by scalar_tac
      simp only [show (c < w.epoch_floor) = False from eq_false h2, ↓reduceIte, h2', lift, bind_ok]
      have hk : (core.num.U64.saturating_sub w.high_water c).val = w.high_water.val - c.val := by
        change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val w.high_water c
      by_cases h3 : core.num.U64.saturating_sub w.high_water c ≥ replay.WINDOW_WIDTH
      · have h3' : w.high_water.val - c.val ≥ 64 := by scalar_tac
        simp only [show (core.num.U64.saturating_sub w.high_water c ≥ replay.WINDOW_WIDTH) = True from eq_true h3,
          ↓reduceIte, h3']
        step as ⟨d, hd, hdw⟩; simp [hd, hdw, absRefusal]
      · have h3' : ¬ w.high_water.val - c.val ≥ 64 := by scalar_tac
        simp only [show (core.num.U64.saturating_sub w.high_water c ≥ replay.WINDOW_WIDTH) = False from eq_false h3,
          ↓reduceIte, h3']
        step as ⟨b, hb⟩
        rw [hk] at hb
        simp only [← hb]
        cases b with
        | true =>
          simp only [↓reduceIte]
          step as ⟨d, hd, hdw⟩; simp [hd, hdw, absRefusal]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hin : w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val := by omega
          have hcases : ∀ r : Option replay.ReplayRefusal,
              r.map absRefusal = lateRefusal (absRoute route) →
              (do let w1 ← replay.ReplayWindow.impl.mark w c
                  ok ({ window := w1, refusal := r, lost := 0#u64, gap := false } : replay.ReplayDecision))
                ⦃ j => absDecision j = lateJudgment (absRoute route) (absWindow w) c.val ∧
                  w.high_water.val ≤ j.window.high_water.val ∧
                  j.window.epoch_floor = w.epoch_floor ⦄ := by
            intro r hr
            step as ⟨w1, hw1, hfl, hhi⟩
            simp only [hin, and_self, ↓reduceIte] at hw1
            simp [absDecision, hw1, hr, lateJudgment, hfl, hhi]
          cases route with
          | Topic =>
            have := hcases (some .LateTopic) (by simp [absRoute, absRefusal, lateRefusal])
            simp only [bind_ok]
            exact this
          | Request =>
            have := hcases none (by simp [absRoute, lateRefusal])
            simp only [bind_ok]
            exact this

@[step]
theorem replay_is_missing_spec (w : replay.ReplayWindow) (c : U64) :
    replay.ReplayWindow.impl.is_missing w c ⦃ b =>
      b = decide (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val ∧
        w.high_water.val - c.val < 64 ∧ !Replay.bit (absWindow w) (w.high_water.val - c.val)) ⦄ := by
  unfold replay.ReplayWindow.impl.is_missing
  have hW : replay.WINDOW_WIDTH.val = 64 := by simp [replay.WINDOW_WIDTH]
  have hk : (core.num.U64.saturating_sub w.high_water c).val = w.high_water.val - c.val := by
    change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val w.high_water c
  split
  · split
    · simp only [lift, bind_ok]
      split
      · step as ⟨seen, hseen⟩
        rw [hk] at hseen
        simp only [hseen, Bool.not_eq_true', WP.spec_ok]
        have hf : w.epoch_floor.val ≤ c.val := by scalar_tac
        have hh : c.val ≤ w.high_water.val := by scalar_tac
        have hd : w.high_water.val - c.val < 64 := by scalar_tac
        cases h : Replay.bit (absWindow w) (w.high_water.val - c.val) <;> simp [hf, hh, hd, h]
      · have : ¬ w.high_water.val - c.val < 64 := by scalar_tac
        simp [this]
    · have : ¬ c.val ≤ w.high_water.val := by scalar_tac
      simp [this]
  · have : ¬ w.epoch_floor.val ≤ c.val := by scalar_tac
    simp [this]

@[step]
theorem replay_pending_holes_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.pending_holes w ⦃ n => n.val = Replay.evicted (absWindow w) 64 ⦄ := by
  unfold replay.ReplayWindow.impl.pending_holes
  step as ⟨n, hn, _⟩
  simpa [replay.WINDOW_WIDTH] using hn

theorem apply_history_loop_spec (route : replay.ReplayRoute) (xs : Slice U64) :
    ∀ (k : Nat) (i : Usize) (w : replay.ReplayWindow), xs.val.length - i.val = k →
      replay.ReplayWindow.impl.apply_history_loop i route xs w
        ⦃ w' => absWindow w' = Replay.history (absRoute route) (absWindow w) ((xs.val.drop i.val).map UScalar.val) ∧
          w.high_water.val ≤ w'.high_water.val ∧
          w'.epoch_floor = w.epoch_floor ⦄
  | 0, i, w, hk => by
    have hi : xs.val.length ≤ i.val := by omega
    rw [replay.ReplayWindow.impl.apply_history_loop, loop.eq_1]
    simp [replay.ReplayWindow.impl.apply_history_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none hi, List.drop_eq_nil_of_le hi, Replay.history]
  | k + 1, i, w, hk => by
    have hi : i.val < xs.val.length := by omega
    rw [replay.ReplayWindow.impl.apply_history_loop, loop.eq_1]
    simp only [replay.ReplayWindow.impl.apply_history_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    step as ⟨d, hd, hmono1, hfl1⟩
    simp only [lift, bind_ok]
    have hn := usize_succ i xs.val.length hi (slice_len_le_max xs)
    have ih := apply_history_loop_spec route xs k (core.num.Usize.saturating_add i 1#usize) d.window (by omega)
    rw [hn] at ih
    simp only [replay.ReplayWindow.impl.apply_history_loop, replay.ReplayWindow.impl.apply_history_loop.body,
      core.slice.Slice.get, core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, lift, bind_ok] at ih
    apply WP.spec_mono ih
    intro w' ⟨hw', hmono2, hfl2⟩
    refine ⟨?_, Nat.le_trans hmono1 hmono2, hfl2.trans hfl1⟩
    rw [hw', List.drop_eq_getElem_cons hi, List.map_cons]
    unfold Replay.history
    rw [List.foldl_cons]
    have hwin : absWindow d.window = (Replay.judge (absRoute route) (absWindow w) (xs.val[i.val]).val).window := by
      have := congrArg Replay.Judgment.window hd
      exact this
    rw [hwin]

@[step]
theorem replay_apply_history_spec (w : replay.ReplayWindow) (route : replay.ReplayRoute) (xs : Slice U64) :
    replay.ReplayWindow.impl.apply_history w route xs
      ⦃ w' => absWindow w' = Replay.history (absRoute route) (absWindow w) (xs.val.map UScalar.val) ∧
        w.high_water.val ≤ w'.high_water.val ∧
        w'.epoch_floor = w.epoch_floor ⦄ := by
  simpa using apply_history_loop_spec route xs xs.val.length 0#usize w (by simp)

end UpWireE2eCore
