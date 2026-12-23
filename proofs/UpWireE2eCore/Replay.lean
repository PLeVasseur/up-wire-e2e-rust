-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Response
import UPProtocol.Spec.Wires.Window

/-!
# 64-position RW1 replay window and its refusals

Refines `UPProtocol.Spec.Wires.Window` (`Route`, `Cause`, `refusalKind`, `Window`,
`start`, `bit`, `slide`, `mark`, `evicted`, `judge`, `history`).

`judge` takes `&mut self`, so its model returns the new window beside the result. Every refusal
keeps `floor` and `high`, and every refusal except `LateTopic` returns the same window. The spec
marks a late topic counter without delivering it, so that one refusal sets one mask bit.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore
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

/-- Abstract `replay.ReplayWindow` to `Wires.Replay.Window`. -/
def absWindow (w : replay.ReplayWindow) : Replay.Window :=
  ⟨w.epoch_floor.val, w.high_water.val, Vector.ofFn fun i => w.arrival_mask.val.testBit i.val⟩

/-- The spec judgment that a `judge` result and the window it leaves behind stand for. -/
def absJudgment (r : core.result.Result replay.ReplayDelivery replay.ReplayRefusal)
    (w : replay.ReplayWindow) : Replay.Judgment :=
  match r with
  | .Ok d => ⟨absWindow w, none, d.lost.val, d.gap⟩
  | .Err c => ⟨absWindow w, some (absRefusal c), 0, false⟩

/-- Invariant of `ReplayWindow`: `floor <= high`, and `high` is a 48-bit counter. -/
def WindowWF (w : replay.ReplayWindow) : Prop :=
  w.epoch_floor.val ≤ w.high_water.val ∧ w.high_water.val < 2 ^ 48

@[step]
theorem refusal_kind_spec (r : replay.ReplayRefusal) :
    replay.ReplayRefusal.impl.refusal_kind r ⦃ k => k.map kindCode = Replay.refusalKind (absRefusal r) ⦄ := by
  cases r <;> simp [replay.ReplayRefusal.impl.refusal_kind, absRefusal, Replay.refusalKind, kindCode]

@[step]
theorem replay_start_spec (c : stamp.SequenceCounter) :
    replay.ReplayWindow.impl.start c ⦃ w =>
      absWindow w = Replay.start c.raw.val ∧ (CounterWF c → WindowWF w) ⦄ := by
  simp only [replay.ReplayWindow.impl.start, WP.spec_ok, absWindow, Replay.start, Replay.Window.mk.injEq,
    WindowWF, CounterWF, le_refl, true_and]
  refine ⟨?_, fun h => h⟩
  have : (checksum.U64_ALL_ONES).val = 2 ^ 64 - 1 := u64_all_ones_val
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
  rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]

@[step]
theorem replay_floor_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.floor w ⦃ f => f.raw = w.epoch_floor ∧ f.raw.val = (absWindow w).floor ⦄ := by
  simp [replay.ReplayWindow.impl.floor, absWindow]

@[step]
theorem replay_high_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.high w ⦃ h => h.raw = w.high_water ∧ h.raw.val = (absWindow w).high ⦄ := by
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
  simp only [UScalar.wrapping_shr, UScalarTy.numBits]
  change x.bv.toNat >>> ((UScalar.cast UScalarTy.U32 offset).val % 64) = _
  rw [hc, Nat.mod_eq_of_lt ho]; rfl

theorem wrapping_shl_u64_val (x d : U64) (hd : d.val < 64) :
    (core.num.U64.wrapping_shl x (UScalar.cast UScalarTy.U32 d)).val = (x.val <<< d.val) % 2 ^ 64 := by
  have hc : (UScalar.cast UScalarTy.U32 d).val = d.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  change (UScalar.wrapping_shl x (UScalar.cast UScalarTy.U32 d)).bv.toNat = (x.bv.toNat <<< d.bv.toNat) % 2 ^ 64
  simp only [UScalar.wrapping_shl, UScalarTy.numBits]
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
      w'.high_water = (if w.high_water.val < c.val then c else w.high_water) ∧
      w'.epoch_floor = w.epoch_floor ⦄ := by
  unfold replay.ReplayWindow.impl.slide
  by_cases hle : c > w.high_water
  swap
  · have hnot : ¬ w.high_water.val < c.val := by scalar_tac
    simp only [hle, hnot, ↓reduceIte, WP.spec_ok, and_self]
  · have hgt : w.high_water.val < c.val := by scalar_tac
    simp only [hle, hgt, ↓reduceIte, lift, bind_ok, Replay.slide, absWindow]
    have hd : (core.num.U64.saturating_sub c w.high_water).val = c.val - w.high_water.val := by
      change (UScalar.saturating_sub c w.high_water).val = _; exact sat_sub_val c w.high_water
    split
    · rename_i hge
      have hge' : 64 ≤ c.val - w.high_water.val := by simp [replay.WINDOW_WIDTH] at hge; scalar_tac
      simp only [WP.spec_ok, Replay.Window.mk.injEq, true_and]
      refine ⟨?_, trivial⟩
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
      simp only [WP.spec_ok, Replay.Window.mk.injEq, true_and, UScalar.val_or,
        wrapping_shl_u64_val _ _ hlt']
      refine ⟨?_, trivial⟩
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
  by_cases hlo : w.epoch_floor ≤ c
  swap
  · have hnot : ¬ (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val) := by scalar_tac
    simp only [hlo, hnot, ↓reduceIte, WP.spec_ok, and_self]
  · by_cases hhi : c ≤ w.high_water
    swap
    · have hnot : ¬ (w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val) := by scalar_tac
      simp only [hlo, hhi, hnot, ↓reduceIte, WP.spec_ok, and_self]
    · have hin : w.epoch_floor.val ≤ c.val ∧ c.val ≤ w.high_water.val := by constructor <;> scalar_tac
      simp only [hlo, hhi, hin, and_self, ↓reduceIte, lift, bind_ok]
      have hk : (core.num.U64.saturating_sub w.high_water c).val = w.high_water.val - c.val := by
        change (UScalar.saturating_sub w.high_water c).val = _; exact sat_sub_val w.high_water c
      by_cases h2 : core.num.U64.saturating_sub w.high_water c < replay.WINDOW_WIDTH
      swap
      · have hx : w.high_water.val - c.val ≥ 64 := by simp [replay.WINDOW_WIDTH] at h2; omega
        simp only [h2, ↓reduceIte, WP.spec_ok, Replay.mark, absWindow, Replay.Window.mk.injEq, true_and, and_true]
        apply Vector.ext
        intro i hi
        simp [bit_ofFn, show i ≠ w.high_water.val - c.val by omega]
      · simp only [h2, ↓reduceIte, WP.spec_ok, Replay.mark, absWindow, Replay.Window.mk.injEq, true_and, and_true]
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

/-- `judge` on one counter. Beyond the spec judgment: the floor never changes, `high` is either kept
or becomes the counter, a refusal keeps `high`, and only a late topic changes a refused window. -/
@[step]
theorem replay_judge_spec (w : replay.ReplayWindow) (route : replay.ReplayRoute) (c : stamp.SequenceCounter) :
    replay.ReplayWindow.impl.judge w route c
      ⦃ r w' => absJudgment r w' = Replay.judge (absRoute route) (absWindow w) c.raw.val ∧
        w'.epoch_floor = w.epoch_floor ∧
        w'.high_water = (if w.high_water.val < c.raw.val then c.raw else w.high_water) ∧
        (∀ e, r = .Err e → w'.high_water = w.high_water ∧ (e ≠ .LateTopic → w' = w)) ⦄ := by
  unfold replay.ReplayWindow.impl.judge Replay.judge
  have hW : replay.WINDOW_WIDTH.val = 64 := by simp [replay.WINDOW_WIDTH]
  by_cases h1 : c.raw > w.high_water
  · have h1' : c.raw.val > w.high_water.val := by scalar_tac
    simp only [show (c.raw > w.high_water) = True from eq_true h1, ↓reduceIte, absWindow_high, h1', lift, bind_ok]
    have hd : (core.num.U64.saturating_sub c.raw w.high_water).val = c.raw.val - w.high_water.val := by
      change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val c.raw w.high_water
    have hb : (core.num.U64.saturating_sub (core.num.U64.saturating_sub c.raw w.high_water) replay.WINDOW_WIDTH).val =
        (c.raw.val - w.high_water.val) - 64 := by
      change (UScalar.saturating_sub _ _).val = _; rw [sat_sub_val, hd, hW]
    step as ⟨ev, hev, hev64⟩
    have hlost : (core.num.U64.saturating_add ev (core.num.U64.saturating_sub (core.num.U64.saturating_sub c.raw w.high_water) replay.WINDOW_WIDTH)).val =
        ev.val + ((c.raw.val - w.high_water.val) - 64) := by
      change (UScalar.saturating_add _ _).val = _
      have hle_max : ev.val + (core.num.U64.saturating_sub (core.num.U64.saturating_sub c.raw w.high_water) replay.WINDOW_WIDTH).val ≤ UScalar.max UScalarTy.U64 := by
        rw [hb]; scalar_tac
      rw [sat_add_val_of_le ev _ hle_max, hb]
    step as ⟨w1, hw1, hhi, hfl⟩
    simp only [h1', ↓reduceIte] at hw1 hhi
    simp only [absJudgment, Replay.Judgment.mk.injEq, hw1, true_and]
    refine ⟨⟨by rw [hlost, hev, hd], ?_⟩, hfl, by rw [hhi], by simp⟩
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> scalar_tac
  · have h1' : ¬ c.raw.val > w.high_water.val := by scalar_tac
    have h1'' : ¬ w.high_water.val < c.raw.val := h1'
    simp only [show (c.raw > w.high_water) = False from eq_false h1, ↓reduceIte, absWindow_high, absWindow_floor, h1']
    by_cases h2 : c.raw < w.epoch_floor
    · have h2' : c.raw.val < w.epoch_floor.val := by scalar_tac
      simp [show (c.raw < w.epoch_floor) = True from eq_true h2, h2', absJudgment, absRefusal]
    · have h2' : ¬ c.raw.val < w.epoch_floor.val := by scalar_tac
      simp only [show (c.raw < w.epoch_floor) = False from eq_false h2, ↓reduceIte, h2', lift, bind_ok]
      have hk : (core.num.U64.saturating_sub w.high_water c.raw).val = w.high_water.val - c.raw.val := by
        change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val w.high_water c.raw
      by_cases h3 : core.num.U64.saturating_sub w.high_water c.raw ≥ replay.WINDOW_WIDTH
      · have h3' : w.high_water.val - c.raw.val ≥ 64 := by scalar_tac
        simp [show (core.num.U64.saturating_sub w.high_water c.raw ≥ replay.WINDOW_WIDTH) = True from eq_true h3,
          h3', absJudgment, absRefusal]
      · have h3' : ¬ w.high_water.val - c.raw.val ≥ 64 := by scalar_tac
        simp only [show (core.num.U64.saturating_sub w.high_water c.raw ≥ replay.WINDOW_WIDTH) = False from eq_false h3,
          ↓reduceIte, h3']
        step as ⟨b, hb⟩
        rw [hk] at hb
        simp only [← hb]
        cases b with
        | true => simp [absJudgment, absRefusal]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hin : w.epoch_floor.val ≤ c.raw.val ∧ c.raw.val ≤ w.high_water.val := by omega
          step as ⟨w1, hw1, hfl, hhi⟩
          simp only [hin, and_self, ↓reduceIte] at hw1
          cases route with
          | Topic => simp [absJudgment, hw1, absRoute, absRefusal, hfl, hhi]
          | Request => simp [absJudgment, hw1, absRoute, hfl, hhi]

/-- The window invariant survives every judgment of a 48-bit counter. -/
theorem replay_judge_wf (w w' : replay.ReplayWindow) (c : stamp.SequenceCounter)
    (hw : WindowWF w) (hc : CounterWF c) (hf : w'.epoch_floor = w.epoch_floor)
    (hh : w'.high_water = (if w.high_water.val < c.raw.val then c.raw else w.high_water)) : WindowWF w' := by
  obtain ⟨h1, h2⟩ := hw
  unfold CounterWF at hc
  unfold WindowWF
  rw [hf, hh]
  split <;> constructor <;> omega

@[step]
theorem replay_is_missing_spec (w : replay.ReplayWindow) (c : stamp.SequenceCounter) :
    replay.ReplayWindow.impl.is_missing w c ⦃ b =>
      b = decide (w.epoch_floor.val ≤ c.raw.val ∧ c.raw.val ≤ w.high_water.val ∧
        w.high_water.val - c.raw.val < 64 ∧ !Replay.bit (absWindow w) (w.high_water.val - c.raw.val)) ⦄ := by
  unfold replay.ReplayWindow.impl.is_missing
  have hW : replay.WINDOW_WIDTH.val = 64 := by simp [replay.WINDOW_WIDTH]
  have hk : (core.num.U64.saturating_sub w.high_water c.raw).val = w.high_water.val - c.raw.val := by
    change (UScalar.saturating_sub _ _).val = _; exact sat_sub_val w.high_water c.raw
  split
  · split
    · simp only [lift, bind_ok]
      split
      · step as ⟨seen, hseen⟩
        rw [hk] at hseen
        simp only [hseen, Bool.not_eq_true']
        have hf : w.epoch_floor.val ≤ c.raw.val := by scalar_tac
        have hh : c.raw.val ≤ w.high_water.val := by scalar_tac
        have hd : w.high_water.val - c.raw.val < 64 := by scalar_tac
        cases h : Replay.bit (absWindow w) (w.high_water.val - c.raw.val) <;> simp [hf, hh, hd]
      · have : ¬ w.high_water.val - c.raw.val < 64 := by scalar_tac
        simp [this]
    · have : ¬ c.raw.val ≤ w.high_water.val := by scalar_tac
      simp [this]
  · have : ¬ w.epoch_floor.val ≤ c.raw.val := by scalar_tac
    simp [this]

@[step]
theorem replay_pending_holes_spec (w : replay.ReplayWindow) :
    replay.ReplayWindow.impl.pending_holes w ⦃ n => n.val = Replay.evicted (absWindow w) 64 ⦄ := by
  unfold replay.ReplayWindow.impl.pending_holes
  step as ⟨n, hn, _⟩
  simpa [replay.WINDOW_WIDTH] using hn

theorem apply_history_loop_spec (route : replay.ReplayRoute) (xs : Slice stamp.SequenceCounter) :
    ∀ (k : Nat) (i : Usize) (w : replay.ReplayWindow), xs.val.length - i.val = k →
      replay.ReplayWindow.impl.apply_history_loop i w route xs
        ⦃ w' => absWindow w' = Replay.history (absRoute route) (absWindow w) ((xs.val.drop i.val).map fun c => c.raw.val) ∧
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
    step as ⟨p, hd, hfl1, hhi1, _⟩
    obtain ⟨r, w1⟩ := p
    dsimp only at hd hfl1 hhi1
    have hmono1 : w.high_water.val ≤ w1.high_water.val := by rw [hhi1]; split <;> omega
    simp only [lift, bind_ok]
    simp only [Std.uncurry, bind_ok]
    have hn := usize_succ i xs.val.length hi (slice_len_le_max xs)
    have ih := apply_history_loop_spec route xs k (core.num.Usize.saturating_add i 1#usize) w1 (by omega)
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
    have hwin : absWindow w1 = (Replay.judge (absRoute route) (absWindow w) (xs.val[i.val]).raw.val).window := by
      rw [← hd]; cases r <;> rfl
    rw [hwin]

@[step]
theorem replay_apply_history_spec (w : replay.ReplayWindow) (route : replay.ReplayRoute) (xs : Slice stamp.SequenceCounter) :
    replay.ReplayWindow.impl.apply_history w route xs
      ⦃ w' => absWindow w' = Replay.history (absRoute route) (absWindow w) (xs.val.map fun c => c.raw.val) ∧
        w.high_water.val ≤ w'.high_water.val ∧
        w'.epoch_floor = w.epoch_floor ⦄ := by
  simpa using apply_history_loop_spec route xs xs.val.length 0#usize w (by simp)

end UpWireE2eCore
