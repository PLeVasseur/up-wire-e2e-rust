-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Replay
import UpWireE2eCore.Profile1

/-!
# Atomic verify-then-advance (`ReplayWindow::admit`)

`admit` composes `E2E.verifySerialized`, an incarnation check and `Replay.judge`, in that order. The
window it returns is the input window for every refusal that precedes the replay check, and `floor`
and `high` survive every refusal. A late topic counter is the one refusal that the spec records.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

@[step]
theorem replay_route_frame_kind_spec (r : replay.ReplayRoute) :
    replay.ReplayRoute.impl.frame_kind r ⦃ k => absFrameKind k = (absRoute r).kind ⦄ := by
  cases r <;> simp [replay.ReplayRoute.impl.frame_kind, absRoute, absFrameKind, Replay.Route.kind]

/-- What `admit` decides, stated on the spec: verification first, then the incarnation, then the
replay judgment. `w` is the window before and `w'` the window after. -/
def AdmitOutcome (w : replay.ReplayWindow) (slot : replay.SlotExpectation) (frame : Slice U8)
    (r : core.result.Result replay.AdmittedFrame replay.AdmitError) (w' : replay.ReplayWindow) : Prop :=
  match E2E.verifySerialized (absRoute slot.route).kind (absNumbers slot.source_id slot.declared) (oct frame) with
  | some fault => w' = w ∧ ∃ e, r = .Err (.Frame e) ∧ absFault? e = some fault
  | none =>
    if (E2E.stamp (oct frame)).incarnation ≠ slot.incarnation.raw.val then
      w' = w ∧ ∃ i, r = .Err (.OtherIncarnation i) ∧ i.raw.val = (E2E.stamp (oct frame)).incarnation
    else
      let j := Replay.judge (absRoute slot.route) (absWindow w) (E2E.stamp (oct frame)).counter
      absWindow w' = j.window ∧
      match j.refusal with
      | some c => ∃ e, r = .Err (.Replay e) ∧ absRefusal e = c
      | none => ∃ a, r = .Ok a ∧ a.verified_frame.frame_octets = frame ∧
          absFrameKind a.verified_frame.header_kind = (absRoute slot.route).kind ∧
          a.window_delivery.lost.val = j.lost ∧ a.window_delivery.gap = j.gap

/-- No refusal advances the window: the marks are kept, and the whole window is kept unless the
refusal is the late topic counter that the spec marks as seen. -/
def RefusalKeepsWindow (w : replay.ReplayWindow)
    (r : core.result.Result replay.AdmittedFrame replay.AdmitError) (w' : replay.ReplayWindow) : Prop :=
  ∀ e, r = .Err e → w'.epoch_floor = w.epoch_floor ∧ w'.high_water = w.high_water ∧
    (e ≠ .Replay .LateTopic → w' = w)

@[step]
theorem replay_admit_spec (w : replay.ReplayWindow) (slot : replay.SlotExpectation) (frame : Slice U8) :
    replay.ReplayWindow.impl.admit w slot frame ⦃ r w' =>
      AdmitOutcome w slot frame r w' ∧ RefusalKeepsWindow w r w' ∧ (WindowWF w → WindowWF w') ⦄ := by
  unfold replay.ReplayWindow.impl.admit
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  rcases r with v | e
  · obtain ⟨hv, hvf, hvk⟩ := hr
    rw [hk] at hv
    simp only [profile1.VerifiedPayload.impl.stamp]
    step as ⟨s, hs, hsw⟩
    rw [hvf] at hs
    have hsc : (E2E.stamp (oct frame)).counter = s.counter.raw.val := by rw [← hs]; rfl
    have hsi : (E2E.stamp (oct frame)).incarnation = s.incarnation.raw.val := by rw [← hs]; rfl
    split
    · rename_i hi
      rw [bne_true_val] at hi
      simp only [WP.spec_ok]
      refine ⟨?_, ?_, id⟩
      · simp [AdmitOutcome, hv, hsi, hi]
      · intro e _; exact ⟨rfl, rfl, fun _ => rfl⟩
    · rename_i hi
      rw [bne_true_val, not_not] at hi
      step as ⟨r1, w1, hj, hf, hh, hkeep⟩
      have hwf : WindowWF w → WindowWF w1 := fun hw => replay_judge_wf w w1 s.counter hw hsw.1 hf hh
      rcases r1 with d | c
      · simp only [WP.spec_ok]
        refine ⟨?_, ?_, hwf⟩
        · simp only [AdmitOutcome, hv, hsi, hi, hsc, ← hj, ne_eq, not_true_eq_false, ↓reduceIte, absJudgment]
          exact ⟨trivial, _, rfl, hvf, by rw [hvk, hk], rfl, rfl⟩
        · intro e he; simp at he
      · simp only [WP.spec_ok]
        refine ⟨?_, ?_, hwf⟩
        · simp only [AdmitOutcome, hv, hsi, hi, hsc, ← hj, ne_eq, not_true_eq_false, ↓reduceIte, absJudgment]
          exact ⟨trivial, _, rfl, rfl⟩
        · intro e he
          obtain ⟨h1, h2⟩ := hkeep c rfl
          refine ⟨hf, h1, fun hne => h2 ?_⟩
          rintro rfl
          simp at he
          exact hne he.symm
  · obtain ⟨fault, hfault, hspec⟩ := hr
    rw [hk] at hspec
    simp only [WP.spec_ok]
    refine ⟨?_, ?_, id⟩
    · simp [AdmitOutcome, hspec, hfault]
    · intro e _; exact ⟨rfl, rfl, fun _ => rfl⟩

end UpWireE2eCore
