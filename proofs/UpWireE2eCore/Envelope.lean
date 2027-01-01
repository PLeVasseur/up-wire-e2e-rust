-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Profile1

/-!
# `up_core::WireEnvelope` adapter (`E2eEnvelope`)

Proves that `E2eEnvelope` implements `up_core::wire::WireEnvelope` faithfully over E2E Profile 1:
* `header_len` is `E2E.headerSize` (`32` for topics, `48` for RPC requests and responses), and
  `trailer_len` is `0`.
* `seal` rejects mismatched header or non-empty trailer slices with `INVALID_ARGUMENT` without
  mutating the buffers, rejects extent overflow with `OUT_OF_RANGE`, and otherwise writes the exact
  `E2E.originHeader` or `E2E.replyHeader` plus CRC-64/XZ into `header`.
* `verify` delegates to `E2eProfile1::verify_serialized`, returning the post-header payload on
  exact spec acceptance or a fail-closed non-OK `UStatusCode` matching `E2E.Fault`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

/-- Spec frame kind selected by an `EnvelopeMode`. -/
def absModeKind : envelope.EnvelopeMode → E2E.Kind
  | .Origin k _ _ => if isRequest k then .request else .topic
  | .Reply _ => .response

/-- Expected wire Data-ID selected by an `EnvelopeMode`. -/
def absModeExpectedId : envelope.EnvelopeMode → data_id.DataId
  | .Origin _ sid _ => sid
  | .Reply r => r.server_id

/-- Spec verification identity table (`E2E.Numbers`) for an `E2eEnvelope`. -/
def absEnvelopeNumbers (env : envelope.E2eEnvelope) : E2E.Numbers :=
  absNumbers (absModeExpectedId env.mode) env.declared

@[step]
theorem e2e_envelope_frame_kind_spec (env : envelope.E2eEnvelope) :
    envelope.E2eEnvelope.impl.frame_kind env ⦃ k =>
      absFrameKind k = absModeKind env.mode ⦄ := by
  cases hm : env.mode with
  | Origin okind sid st =>
    unfold envelope.E2eEnvelope.impl.frame_kind
    rw [hm]
    step as ⟨k, _, hk⟩
    exact hk
  | Reply rep =>
    simp [envelope.E2eEnvelope.impl.frame_kind, hm, absFrameKind, absModeKind]

@[step]
theorem e2e_envelope_expected_id_spec (env : envelope.E2eEnvelope) :
    envelope.E2eEnvelope.impl.expected_id env ⦃ d =>
      d = absModeExpectedId env.mode ⦄ := by
  cases hm : env.mode <;> simp [envelope.E2eEnvelope.impl.expected_id, hm, absModeExpectedId]

@[step]
theorem e2e_envelope_header_len_spec (env : envelope.E2eEnvelope) :
    envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.header_len env ⦃ n =>
      n.val = E2E.headerSize (absModeKind env.mode) ⦄ := by
  unfold envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.header_len
  step as ⟨fk, hfk⟩
  step as ⟨n, hn⟩
  rw [hn, hfk]

@[step]
theorem e2e_envelope_trailer_len_spec (env : envelope.E2eEnvelope) :
    envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.trailer_len env ⦃ n =>
      n.val = 0 ⦄ := by
  simp [envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.trailer_len]

private theorem patch_full (dest src : Bytes) (h : src.length = dest.length) :
    patch dest 0 src = src := by
  rw [patch_eq dest 0 src (by omega)]
  simp [h]

private theorem slice_is_empty_spec (s : Slice U8) :
    core.slice.Slice.is_empty s ⦃ b => b = decide (s.val.length = 0) ⦄ := by
  simp [core.slice.Slice.is_empty, Slice.length]

/-- Spec-level postcondition for `E2eEnvelope::seal`. -/
def SealPost (env : envelope.E2eEnvelope) (header payload trailer : Slice U8)
    (res : core.result.Result Unit up_core.status.UStatusCode)
    (header' trailer' : Slice U8) : Prop :=
  trailer' = trailer ∧
  if header.val.length ≠ E2E.headerSize (absModeKind env.mode) ∨ trailer.val.length ≠ 0 then
    header' = header ∧
    ∃ sc, res = .Err sc ∧ sc.raw.val = (UCode.invalidArgument.toNat : Int) ∧ sc.raw.val ≠ 0
  else
    match env.mode with
    | .Origin kind sid st =>
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then
        header' = header ∧
        ∃ sc, res = .Err sc ∧ sc.raw.val = (UCode.outOfRange.toNat : Int) ∧ sc.raw.val ≠ 0
      else
        let front := E2E.originHeader (absOrigin sid st) (BitVec.ofNat 32 extent) rpc
        res = .Ok () ∧
        oct header' = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat
    | .Reply reply =>
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then
        header' = header ∧
        ∃ sc, res = .Err sc ∧ sc.raw.val = (UCode.outOfRange.toNat : Int) ∧ sc.raw.val ≠ 0
      else
        res = .Ok () ∧ (oct header').length = 48 ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          oct header' = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat)

theorem e2e_envelope_seal_spec (env : envelope.E2eEnvelope)
    (header payload trailer : Slice U8) :
    envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.seal env header payload trailer
      ⦃ res header' trailer' => SealPost env header payload trailer res header' trailer' ⦄ := by
  unfold envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.seal
  step with e2e_envelope_header_len_spec env as ⟨hlen, hhlen⟩
  have hlen_val : header.len.val = header.val.length := by simp
  split
  · rename_i hne
    rw [bne_true_val, hlen_val, hhlen] at hne
    step as ⟨sc, hsc⟩
    unfold SealPost
    rw [ite_eq_left (Or.inl hne)]
    exact ⟨rfl, rfl, sc, rfl, hsc, by rw [hsc]; decide⟩
  · rename_i hne
    rw [bne_true_val, not_not, hlen_val, hhlen] at hne
    step with slice_is_empty_spec trailer as ⟨b, hb⟩
    split
    · rename_i hemp
      have ht0 : trailer.val.length = 0 := of_decide_eq_true (hb ▸ hemp)
      have hbad : ¬ (header.val.length ≠ E2E.headerSize (absModeKind env.mode) ∨
          trailer.val.length ≠ 0) := by omega
      cases hm : env.mode with
      | Origin kind sid st =>
        step with protect_origin_spec kind sid st payload as ⟨r, hr⟩
        by_cases hov : (if isRequest kind then 48 else 32) + payload.val.length ≥ 2 ^ 32
        · simp only [hov, ↓reduceIte] at hr
          rw [hr]
          step as ⟨sc, hsc1, hsc2⟩
          unfold SealPost
          rw [ite_eq_right hbad, hm]
          dsimp only
          rw [ite_eq_left hov]
          exact ⟨rfl, rfl, sc, rfl, hsc1, hsc2⟩
        · simp only [hov, ↓reduceIte] at hr
          obtain ⟨ph, hr_eq, hph_kind, hph_abs⟩ := hr
          rw [hr_eq]
          step as ⟨s, hs⟩
          step with write_slice_spec as ⟨header1, hhdr1⟩
          have hs_len : (oct s).length = (oct header).length := by
            rw [hs, oct_len, hne, hm, absModeKind, absProtectedHeader, List.length_take, octA_length]
            have h48 : (48#usize).val = 48 := rfl
            have hle := headerSize_le_48 ph.header_kind
            have hk_eq : absFrameKind ph.header_kind =
                if isRequest kind then E2E.Kind.request else E2E.Kind.topic := by
              rw [hph_kind]; cases isRequest kind <;> rfl
            rw [hk_eq] at hle ⊢
            omega
          unfold SealPost
          rw [ite_eq_right hbad, hm]
          dsimp only
          rw [ite_eq_right hov]
          refine ⟨rfl, rfl, ?_⟩
          rw [hhdr1, patch_full (oct header) (oct s) hs_len, hs, hph_abs]
      | Reply reply =>
        step with protect_reply_spec reply payload as ⟨r, hr⟩
        by_cases hov : 48 + payload.val.length ≥ 2 ^ 32
        · simp only [hov, ↓reduceIte] at hr
          rw [hr]
          step as ⟨sc, hsc1, hsc2⟩
          unfold SealPost
          rw [ite_eq_right hbad, hm]
          dsimp only
          rw [ite_eq_left hov]
          exact ⟨rfl, rfl, sc, rfl, hsc1, hsc2⟩
        · simp only [hov, ↓reduceIte] at hr
          obtain ⟨ph, hr_eq, hph_kind, hph_wf⟩ := hr
          rw [hr_eq]
          step as ⟨s, hs⟩
          step with write_slice_spec as ⟨header1, hhdr1⟩
          have hhs48 : E2E.headerSize (absModeKind (envelope.EnvelopeMode.Reply reply)) = 48 := rfl
          have hs_len : (oct s).length = (oct header).length := by
            rw [hs, oct_len, hne, hm, hhs48, absProtectedHeader, hph_kind, List.length_take, octA_length]
            rfl
          have hhdr1_eq : oct header1 = absProtectedHeader ph := by
            rw [hhdr1, patch_full (oct header) (oct s) hs_len, hs]
          unfold SealPost
          rw [ite_eq_right hbad, hm]
          dsimp only
          rw [ite_eq_right hov]
          refine ⟨rfl, rfl, ?_, ?_⟩
          · rw [hhdr1_eq, ← hs, hs_len, oct_len, hne, hm, hhs48]
          · intro hwf
            obtain ⟨front, hf_ok, hf_abs⟩ := hph_wf hwf
            exact ⟨front, hf_ok, hhdr1_eq.trans hf_abs⟩
    · rename_i hne_emp
      have htne : trailer.val.length ≠ 0 := by
        have : decide (trailer.val.length = 0) = false := by
          cases h : decide (trailer.val.length = 0) <;> simp_all
        exact of_decide_eq_false this
      step as ⟨sc, hsc⟩
      unfold SealPost
      rw [ite_eq_left (Or.inr htne)]
      exact ⟨rfl, rfl, sc, rfl, hsc, by rw [hsc]; decide⟩

theorem e2e_envelope_verify_spec (env : envelope.E2eEnvelope) (frame : Slice U8) :
    envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.verify env frame ⦃ r =>
      match r with
      | .Ok payload =>
          E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = none ∧
          oct payload = (oct frame).drop (E2E.headerSize (absModeKind env.mode))
      | .Err sc =>
          ∃ fault e, absFault? e = some fault ∧
            sc.raw.val = ((absErrorCode e).toNat : Int) ∧ sc.raw.val ≠ 0 ∧
            E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = some fault ⦄ := by
  unfold envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.verify
  step as ⟨fk, hfk⟩
  step as ⟨exp, hexp⟩
  step with verify_serialized_spec fk exp env.declared frame as ⟨r, hr⟩
  rw [hfk, hexp] at hr
  rcases r with vp | err
  · obtain ⟨hver, hvf, hvk⟩ := hr
    step as ⟨p, hp⟩
    rw [hvf, hvk, hfk] at hp
    exact ⟨hver, hp⟩
  · obtain ⟨fault, hfault, hver⟩ := hr
    step as ⟨sc, hsc1, hsc2⟩
    exact ⟨fault, err, hfault, hsc1, hsc2, hver⟩

end UpWireE2eCore
