-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Common

/-!
# CRC-64/XZ, `Crc64Block`, and single-octet fault detection

Refines `UPProtocol.Spec.Wires.Profile` (`E2E.bitStep`, `E2E.feed`, `E2E.crc`) and
`UPProtocol.Spec.Safety.Checksum` (`Safety.crcBit`, `Safety.crcByte`, `Safety.crc`,
`Safety.Block`, `Safety.sealBlock`, `Safety.covered`, `Safety.serialize`, `Safety.OctetFault`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore

/-- Abstract a Rust `Crc64Block` to `UPProtocol.Safety.Block`. -/
def absBlock (b : checksum.Crc64Block) : Safety.Block :=
  ⟨absBytes b.header, UInt64.ofBitVec b.tag.bv, absBytes b.payload⟩

@[step]
theorem crc_initial_spec :
    checksum.Crc64Xz.impl.initial ⦃ c => c.register.bv = 0xffffffffffffffff#64 ⦄ := by
  simp [checksum.Crc64Xz.impl.initial]

@[step]
theorem crc_step_bit_spec (x : U64) :
    checksum.Crc64Xz.impl.step_bit x ⦃ y => y.bv = E2E.bitStep x.bv ⦄ := by
  unfold checksum.Crc64Xz.impl.step_bit
  step as ⟨v, hv⟩
  have hv' : v.bv = x.bv >>> 1 := by
    apply BitVec.eq_of_toNat_eq
    simpa using hv
  have hbit : (x &&& 1#u64 = 1#u64) ↔ x.bv.getLsbD 0 = true := by
    rw [UScalar.eq_equiv, UScalar.val_and]
    exact shr_and_one_eq_one x.val 0
  simp only [bind_ok, lift, E2E.bitStep, hbit]
  split <;> simp [hv', checksum.CRC64_XZ_POLYNOMIAL]

theorem crc_feed_loop_spec (k : Nat) (x n : U64) (hk : n.val = k) :
    checksum.Crc64Xz.impl.feed_byte_loop x n ⦃ y => y.bv = E2E.steps k x.bv ⦄ := by
  induction k generalizing x n with
  | zero =>
    have hn : ¬ n > 0#u64 := by scalar_tac
    rw [checksum.Crc64Xz.impl.feed_byte_loop, loop.eq_1]
    simp [checksum.Crc64Xz.impl.feed_byte_loop.body, hn, E2E.steps]
  | succ k ih =>
    have hn : n > 0#u64 := by scalar_tac
    rw [checksum.Crc64Xz.impl.feed_byte_loop, loop.eq_1]
    simp only [checksum.Crc64Xz.impl.feed_byte_loop.body, hn, ↓reduceIte, lift, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (crc_step_bit_spec x)
    simp only [ha, bind_ok, E2E.steps]
    have ht := ih a (core.num.U64.saturating_sub n 1#u64) (by
      have hs : (core.num.U64.saturating_sub n 1#u64).val = n.val - 1 := sat_sub_val n 1#u64
      omega)
    rw [show E2E.bitStep x.bv = a.bv from hav.symm]
    simpa only [checksum.Crc64Xz.impl.feed_byte_loop, checksum.Crc64Xz.impl.feed_byte_loop.body, lift, bind_ok] using ht

@[step]
theorem crc_feed_byte_spec (x : U64) (b : U8) :
    checksum.Crc64Xz.impl.feed_byte x b ⦃ y => y.bv = E2E.feed x.bv b.bv ⦄ := by
  unfold checksum.Crc64Xz.impl.feed_byte
  step as ⟨u, hu⟩
  simp only [lift, bind_ok]
  apply WP.spec_mono (crc_feed_loop_spec 8 _ _ rfl)
  intro y hy
  have hbv : u.bv = b.bv.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, UScalar.bv_toNat, hu,
      Nat.mod_eq_of_lt (lt_of_lt_of_le b.hBounds (by decide))]
  simpa [E2E.feed, hbv] using hy

theorem crc_update_loop_spec (bs : Slice U8) :
    ∀ (k : Nat) (i : Usize) (x : U64), bs.val.length - i.val = k →
      checksum.Crc64Xz.impl.update_loop i bs x ⦃ y => y.bv = ((oct bs).drop i.val).foldl E2E.feed x.bv ⦄
  | 0, i, x, hk => by
    have hi : bs.val.length ≤ i.val := by omega
    rw [checksum.Crc64Xz.impl.update_loop, loop.eq_1]
    simp [checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct bs).length ≤ i.val by simpa [oct] using hi)]
  | k + 1, i, x, hk => by
    have hi : i.val < bs.val.length := by omega
    rw [checksum.Crc64Xz.impl.update_loop, loop.eq_1]
    simp only [checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (crc_feed_byte_spec x bs.val[i.val])
    simp only [ha, lift, bind_ok]
    have hn := usize_succ i bs.val.length hi (slice_len_le_max bs)
    have recStep := crc_update_loop_spec bs k (core.num.Usize.saturating_add i 1#usize) a (by omega)
    rw [hn] at recStep
    rw [List.drop_eq_getElem_cons (show i.val < (oct bs).length by simpa [oct] using hi)]
    simp only [List.foldl_cons]
    simp only [checksum.Crc64Xz.impl.update_loop, checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      lift, bind_ok] at recStep
    apply WP.spec_mono recStep
    intro y hy
    rw [hy, hav]
    simp [oct]

@[step]
theorem crc_update_spec (c : checksum.Crc64Xz) (bs : Slice U8) :
    checksum.Crc64Xz.impl.update c bs ⦃ c' => c'.register.bv = (oct bs).foldl E2E.feed c.register.bv ⦄ := by
  unfold checksum.Crc64Xz.impl.update
  step with crc_update_loop_spec bs bs.val.length 0#usize c.register (by simp) as ⟨r, hr⟩
  simpa using hr

@[step]
theorem crc_finalize_spec (c : checksum.Crc64Xz) :
    checksum.Crc64Xz.impl.finalize c ⦃ y => y.bv = c.register.bv ^^^ 0xffffffffffffffff#64 ⦄ := by
  simp [checksum.Crc64Xz.impl.finalize]

@[step]
theorem crc_compute_spec (bs : Slice U8) :
    checksum.Crc64Xz.impl.compute bs ⦃ y => y.bv = E2E.crc (oct bs) ⦄ := by
  unfold checksum.Crc64Xz.impl.compute
  step as ⟨c0, hc0⟩
  step as ⟨c1, hc1⟩
  step as ⟨y, hy⟩
  simp [E2E.crc, hy, hc1, hc0]

@[step]
theorem crc_compute_pair_spec (a b : Slice U8) :
    checksum.Crc64Xz.impl.compute_pair a b ⦃ y => y.bv = E2E.crc (oct a ++ oct b) ⦄ := by
  unfold checksum.Crc64Xz.impl.compute_pair
  step as ⟨c0, hc0⟩
  step as ⟨c1, hc1⟩
  step as ⟨c2, hc2⟩
  step as ⟨y, hy⟩
  simp [E2E.crc, hy, hc2, hc1, hc0, List.foldl_append]

theorem crc_compute_safety (bs : Slice U8) :
    checksum.Crc64Xz.impl.compute bs ⦃ y => y.bv = (Safety.crc (absBytes bs)).toBitVec ⦄ := by
  apply WP.spec_mono (crc_compute_spec bs)
  intro y hy
  simpa [Safety.crc, absBytes_map_toBitVec] using hy

theorem fault_cons (a b : UInt8) (xs ys : List UInt8) :
    Safety.OctetFault (a :: xs) (b :: ys) ↔
    (a ≠ b ∧ xs = ys) ∨ (a = b ∧ Safety.OctetFault xs ys) := by
  constructor
  · rintro ⟨_ | ⟨z, zs⟩, post, x, y, h, hx, hy⟩
    · simp at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      exact .inl ⟨h, rfl⟩
    · simp at hx hy
      exact .inr ⟨hx.1.trans hy.1.symm, zs, post, x, y, h, hx.2, hy.2⟩
  · rintro (⟨ne, rfl⟩ | ⟨rfl, pre, post, x, y, h, hx, hy⟩)
    · exact ⟨[], xs, a, b, ne, rfl, rfl⟩
    · exact ⟨a :: pre, post, x, y, h, by simp [hx], by simp [hy]⟩

theorem single_octet_fault_unfold (a b : Slice U8) (i : Usize) (c : Bool) :
    checksum.Crc64Xz.impl.single_octet_fault_loop i a b c = (do
      let cf ← checksum.Crc64Xz.impl.single_octet_fault_loop.body a b i c
      match cf with
      | ControlFlow.cont (j, d) => checksum.Crc64Xz.impl.single_octet_fault_loop j a b d
      | ControlFlow.done r => ok r) := by
  rw [checksum.Crc64Xz.impl.single_octet_fault_loop, loop.eq_1]
  congr 1
  funext z
  rcases z with ⟨j, d⟩ | r <;> rfl

theorem single_octet_fault_loop_spec (a b : Slice U8) (i : Usize) (c : Bool) (hl : a.val.length = b.val.length) :
    checksum.Crc64Xz.impl.single_octet_fault_loop i a b c ⦃ v => v = true ↔
      if c then (absBytes a).drop i.val = (absBytes b).drop i.val
      else Safety.OctetFault ((absBytes a).drop i.val) ((absBytes b).drop i.val) ⦄ := by
  generalize ht : a.val.length - i.val = n
  induction n generalizing i c with
  | zero =>
    have ha : a.val.length ≤ i.val := by omega
    have h1 : (absBytes a).length ≤ i.val := by simpa [absBytes]
    have h2 : (absBytes b).length ≤ i.val := by simp [absBytes, ← hl, ha]
    rw [single_octet_fault_unfold]
    cases c <;> simp [checksum.Crc64Xz.impl.single_octet_fault_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none ha, List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2, Safety.OctetFault]
  | succ n ih =>
    have ha : i.val < a.val.length := by omega
    have hb : i.val < b.val.length := by omega
    have h1 : i.val < (absBytes a).length := by simpa [absBytes]
    have h2 : i.val < (absBytes b).length := by simpa [absBytes]
    have hj := usize_succ i a.val.length ha (slice_len_le_max a)
    have next := fun t => ih (core.num.Usize.saturating_add i 1#usize) t (by omega)
    rw [hj] at next
    have he : (absBytes a)[i.val] = (absBytes b)[i.val] ↔ a.val[i.val] = b.val[i.val] := by
      rw [← UInt8.toNat_inj, absBytes_getElem_toNat a i ha, absBytes_getElem_toNat b i hb, UScalar.eq_equiv]
    rw [single_octet_fault_unfold, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
    simp only [checksum.Crc64Xz.impl.single_octet_fault_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, bind_ok, bne_iff_ne, lift, fault_cons, List.cons.injEq, ne_eq, he]
    by_cases h : a.val[i.val] = b.val[i.val]
    · simpa [h] using next c
    · cases c
      · simpa [h] using next true
      · simp [h]

@[step]
theorem single_octet_fault_spec (a b : Slice U8) :
    checksum.Crc64Xz.impl.single_octet_fault a b ⦃ v => v = true ↔ Safety.OctetFault (absBytes a) (absBytes b) ⦄ := by
  simp only [checksum.Crc64Xz.impl.single_octet_fault, bne_iff_ne]
  split
  · rename_i h
    simp at h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨pre, post, x, y, _, he, hf⟩
    have hh : (absBytes a).length = (absBytes b).length := by rw [he, hf]; simp
    exact h (by simpa [absBytes] using hh)
  · rename_i h
    simp at h
    simpa using single_octet_fault_loop_spec a b 0#usize false h

@[step]
theorem crc_block_seal_spec (h p : Slice U8) :
    checksum.Crc64Block.impl.seal h p ⦃ b => absBlock b = Safety.sealBlock (absBytes h) (absBytes p) ⦄ := by
  unfold checksum.Crc64Block.impl.seal
  step as ⟨t, ht⟩
  simp [absBlock, Safety.sealBlock, Safety.crc, List.map_append, absBytes_map_toBitVec, ht]

@[step]
theorem crc_block_verify_spec (b : checksum.Crc64Block) :
    checksum.Crc64Block.impl.verify b ⦃ okb => okb = decide (Safety.crc (Safety.covered (absBlock b)) = (absBlock b).tag) ⦄ := by
  unfold checksum.Crc64Block.impl.verify
  step as ⟨t, ht⟩
  have hcrc : Safety.crc (Safety.covered (absBlock b)) = UInt64.ofBitVec t.bv := by
    simp [Safety.covered, absBlock, Safety.crc, List.map_append, absBytes_map_toBitVec, ht]
  rw [hcrc]
  simp only [absBlock]
  apply decide_eq_decide.mpr
  constructor
  · intro heq; subst heq; rfl
  · intro heq
    apply (UScalar.eq_equiv _ _).mpr
    have := congrArg UInt64.toBitVec heq
    exact congrArg BitVec.toNat this

@[step]
theorem crc_block_covered_spec (b : checksum.Crc64Block) :
    checksum.Crc64Block.impl.covered b ⦃ segs => absBytes segs.1 ++ absBytes segs.2 = Safety.covered (absBlock b) ⦄ := by
  simp [checksum.Crc64Block.impl.covered, Safety.covered, absBlock]

@[step]
theorem crc_block_serialize_spec (b : checksum.Crc64Block) :
    checksum.Crc64Block.impl.serialize b ⦃ segs =>
      (absBytes segs.1 ++ absBytesA segs.2.1 ++ absBytes segs.2.2).toArray = Safety.serialize (absBlock b) ⦄ := by
  unfold checksum.Crc64Block.impl.serialize
  step with encode_u64_big_endian_safety as ⟨tagBytes, htag⟩
  simp [Safety.serialize, absBlock, htag]

end UpWireE2eCore
