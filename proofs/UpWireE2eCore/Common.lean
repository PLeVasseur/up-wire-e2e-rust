-- SPDX-License-Identifier: Apache-2.0
import UpWireE2e.Funs
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Safety.Checksum

/-!
# Shared refinement vocabulary, internal big-endian codecs, and checked slice writes

Covers `checksum.encode_u{16,32,48,64,80}_big_endian`,
`checksum.read_big_endian_field`, and `data_id.write_slice`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires

namespace UpWireE2eCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

/-! ### Literal all-ones constants (`u64::MAX`, `u32::MAX` spelled as literals in Rust) -/

@[simp] theorem u64_all_ones_bv : checksum.U64_ALL_ONES.bv = 0xffffffffffffffff#64 := by
  unfold checksum.U64_ALL_ONES; decide

@[simp] theorem u64_all_ones_val : checksum.U64_ALL_ONES.val = 2 ^ 64 - 1 := by
  unfold checksum.U64_ALL_ONES; decide

@[simp] theorem max_extent_val : profile1.MAX_EXTENT.val = 2 ^ 32 - 1 := by
  unfold profile1.MAX_EXTENT; decide

theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  revert h
  refine Result.cases (motive := fun m => WP.spec m p → ∃ r, m = ok r ∧ p r) m ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

/-- A Rust `&[u8]` as the spec's `Bytes` (`List (BitVec 8)`). -/
def oct (s : Slice U8) : Bytes := s.val.map UScalar.bv

/-- A Rust `[u8; N]` as the spec's `Bytes`. -/
def octA {n : Usize} (a : Array U8 n) : Bytes := a.val.map UScalar.bv

/-- A Rust `&[u8]` as `List UInt8` for `UPProtocol.Safety`. -/
def absBytes (s : Slice U8) : List UInt8 := s.val.map fun x => UInt8.ofBitVec x.bv

/-- A Rust `[u8; N]` as `List UInt8`. -/
def absBytesA {n : Usize} (a : Array U8 n) : List UInt8 := a.val.map fun x => UInt8.ofBitVec x.bv

/-- An octet value as a Rust `u8`. -/
def mk8 (b : Octet) : U8 := ⟨b⟩

@[simp] theorem mk8_bv (b : Octet) : (mk8 b).bv = b := rfl

@[simp] theorem map_bv_mk8 (l : Bytes) : (l.map mk8).map UScalar.bv = l := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem oct_length (s : Slice U8) : (oct s).length = s.length := by
  simp [oct, Slice.length]

@[simp] theorem octA_length {n : Usize} (a : Array U8 n) : (octA a).length = n.val := by
  simp [octA]

theorem oct_to_slice {n : Usize} (a : Array U8 n) : oct (Array.to_slice a) = octA a := by
  simp [oct, octA, Array.to_slice]

theorem oct_take (f : Slice U8) (n : Nat) (_h : n ≤ f.val.length) :
    oct (Slice.from (f.val.slice 0 n) (by have := f.property; simp [List.slice])) = (oct f).take n := by
  simp [oct, List.slice, List.map_take]

theorem oct_drop (f : Slice U8) (i : Usize) : oct (f.drop i) = (oct f).drop i.val := by
  simp [oct, Slice.drop, List.map_drop]

theorem absBytes_map_toBitVec (s : Slice U8) : (absBytes s).map UInt8.toBitVec = oct s := by
  simp [absBytes, oct, List.map_map, Function.comp_def]

theorem absBytesA_map_toBitVec {n : Usize} (a : Array U8 n) : (absBytesA a).map UInt8.toBitVec = octA a := by
  simp [absBytesA, octA, List.map_map, Function.comp_def]

theorem absBytes_getElem_toNat (s : Slice U8) (i : Usize) (hi : i.val < s.val.length) :
    ((absBytes s)[i.val]'(by simpa [absBytes] using hi)).toNat = (s.val[i.val]'hi).val := by
  simp only [absBytes, List.getElem_map]
  rfl

theorem get_bv_of {n : Usize} (d : Array U8 n) (l : Bytes) (h : d.val = l.map mk8) (k : Nat)
    (hk : k < d.val.length) : (d.val[k]'hk).bv = l[k]'(by rw [h] at hk; simpa using hk) := by
  have : d.val[k]'hk = (l.map mk8)[k]'(by rw [h] at hk; exact hk) := by simp only [h]
  rw [this, List.getElem_map, mk8_bv]

theorem cast_u8_eq {ty : UScalarTy} (y : UScalar ty) (m : Nat) (h : y.val % 256 = m % 256) :
    UScalar.cast UScalarTy.U8 y = mk8 (BitVec.ofNat 8 m) := by
  rw [UScalar.eq_equiv]
  simp only [UScalar.cast_val_eq, mk8]
  change _ = (BitVec.ofNat 8 m).toNat
  simpa using h

theorem cast_u8_mk {ty : UScalarTy} (y : UScalar ty) :
    UScalar.cast UScalarTy.U8 y = mk8 (BitVec.ofNat 8 y.val) := cast_u8_eq y y.val rfl

theorem shr_and_one_eq_one (x i : Nat) : ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]; simp

theorem shr_and_one_eq_zero (x i : Nat) : ((x >>> i) &&& 1 = 0) ↔ x.testBit i = false := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]; simp

theorem readBE_append_single (l : Bytes) (x : Octet) :
    readBE (l ++ [x]) = readBE l * 256 + x.toNat := by
  simp [readBE, readLE]; ring

theorem readLE_lt : ∀ (l : Bytes), readLE l < 256 ^ l.length
  | [] => by simp [readLE]
  | b :: bs => by
    have h1 := readLE_lt bs
    have h2 : b.toNat < 256 := b.isLt
    simp only [readLE, List.length_cons, pow_succ]
    omega

theorem readBE_lt (l : Bytes) : readBE l < 256 ^ l.length := by
  simpa [readBE] using readLE_lt l.reverse

theorem sat_add_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_add x y).val = min (UScalar.max ty) (x.val + y.val) := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : UScalar.max ty = 2 ^ ty.numBits - 1 := by simp [UScalar.max]
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  omega

theorem sat_add_val_of_le {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    (UScalar.saturating_add x y).val = x.val + y.val := by
  rw [sat_add_val]; omega

theorem sat_sub_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  omega

theorem usize_succ (j : Usize) (m : Nat) (h : j.val < m) (hm : m ≤ Usize.max) :
    (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
  change (UScalar.saturating_add j 1#usize).val = _
  rw [sat_add_val_of_le]
  · simp
  · rw [UScalar.max_USize_eq]; simp; omega

theorem slice_len_le_max {α} (s : Slice α) : s.val.length ≤ Usize.max := s.length_ineq

theorem usize_max_le : Usize.max ≤ 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  simp only [Usize.max, Usize.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_lt (u : Usize) : u.val < 2 ^ 64 := by
  have := u.hBounds; have := usize_max_le; scalar_tac

theorem slice_len_lt {α} (s : Slice α) : s.val.length < 2 ^ 64 := by
  have := s.length_ineq; have := usize_max_le; omega

@[simp] theorem cast_u128_usize (u : Usize) : (UScalar.cast UScalarTy.U128 u).val = u.val := by
  have := usize_lt u
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega

@[simp] theorem cast_u128_len {α} (f : Slice α) : (UScalar.cast UScalarTy.U128 f.len).val = f.val.length := by
  rw [cast_u128_usize]; simp

theorem writeBE_1 (n : Nat) : writeBE 1 n = [BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE]
theorem writeBE_2 (n : Nat) : writeBE 2 n = [BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE]
theorem writeBE_4 (n : Nat) : writeBE 4 n =
    [BitVec.ofNat 8 (n / 2^24), BitVec.ofNat 8 (n / 2^16), BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]
theorem writeBE_6 (n : Nat) : writeBE 6 n =
    [BitVec.ofNat 8 (n / 2^40), BitVec.ofNat 8 (n / 2^32), BitVec.ofNat 8 (n / 2^24),
     BitVec.ofNat 8 (n / 2^16), BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]
theorem writeBE_8 (n : Nat) : writeBE 8 n =
    [BitVec.ofNat 8 (n / 2^56), BitVec.ofNat 8 (n / 2^48), BitVec.ofNat 8 (n / 2^40),
     BitVec.ofNat 8 (n / 2^32), BitVec.ofNat 8 (n / 2^24), BitVec.ofNat 8 (n / 2^16),
     BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]
theorem writeBE_10 (n : Nat) : writeBE 10 n =
    [BitVec.ofNat 8 (n / 2^72), BitVec.ofNat 8 (n / 2^64), BitVec.ofNat 8 (n / 2^56),
     BitVec.ofNat 8 (n / 2^48), BitVec.ofNat 8 (n / 2^40), BitVec.ofNat 8 (n / 2^32),
     BitVec.ofNat 8 (n / 2^24), BitVec.ofNat 8 (n / 2^16), BitVec.ofNat 8 (n / 2^8),
     BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]

theorem ofNat8_mod_mul (n k : Nat) : BitVec.ofNat 8 (n % (256 * k)) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mul_right_mod]

theorem writeLE_mod : ∀ (w n : Nat), writeLE w (n % 256 ^ w) = writeLE w n
  | 0, _ => by simp [writeLE]
  | w + 1, n => by
    have h1 : 256 ^ (w + 1) = 256 * 256 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [writeLE]
    rw [h1, ofNat8_mod_mul, Nat.mod_mul_right_div_self, writeLE_mod w (n / 256)]

theorem writeBE_mod (w n : Nat) : writeBE w (n % 256 ^ w) = writeBE w n := by
  simp [writeBE, writeLE_mod]

@[step]
theorem encode_u16_big_endian_spec (x : U16) :
    checksum.encode_u16_big_endian x ⦃ r => r.val = (writeBE 2 x.val).map mk8 ⦄ := by
  unfold checksum.encode_u16_big_endian
  step*
  simp [Array.make, writeBE_2, cast_u8_mk, *, Nat.shiftRight_eq_div_pow]

@[step]
theorem encode_u32_big_endian_spec (x : U32) :
    checksum.encode_u32_big_endian x ⦃ r => r.val = (writeBE 4 x.val).map mk8 ⦄ := by
  unfold checksum.encode_u32_big_endian
  step*
  simp [Array.make, writeBE_4, cast_u8_mk, *, Nat.shiftRight_eq_div_pow]

@[step]
theorem encode_u48_big_endian_spec (x : U64) :
    checksum.encode_u48_big_endian x ⦃ r => r.val = (writeBE 6 x.val).map mk8 ⦄ := by
  unfold checksum.encode_u48_big_endian
  step*
  simp [Array.make, writeBE_6, cast_u8_mk, *, Nat.shiftRight_eq_div_pow]

@[step]
theorem encode_u64_big_endian_spec (x : U64) :
    checksum.encode_u64_big_endian x ⦃ r => r.val = (writeBE 8 x.val).map mk8 ⦄ := by
  unfold checksum.encode_u64_big_endian
  step*
  simp [Array.make, writeBE_8, cast_u8_mk, *, Nat.shiftRight_eq_div_pow]

theorem encode_u64_big_endian_safety (x : U64) :
    checksum.encode_u64_big_endian x ⦃ r => absBytesA r = Safety.bigEndian 8 x.val ⦄ := by
  apply WP.spec_mono (encode_u64_big_endian_spec x)
  intro r hr
  simp [absBytesA, Safety.bigEndian, hr, List.map_map, Function.comp_def]

@[step]
theorem encode_u80_big_endian_spec (x : U128) :
    checksum.encode_u80_big_endian x ⦃ r => r.val = (writeBE 10 x.val).map mk8 ⦄ := by
  unfold checksum.encode_u80_big_endian
  step*
  simp [Array.make, writeBE_10, cast_u8_mk, *, Nat.shiftRight_eq_div_pow]

theorem list_eta8 {α : Type} (l : List α) (h : l.length = 8) :
    l = [l[0]'(by rw [h]; decide), l[1]'(by rw [h]; decide), l[2]'(by rw [h]; decide),
         l[3]'(by rw [h]; decide), l[4]'(by rw [h]; decide), l[5]'(by rw [h]; decide),
         l[6]'(by rw [h]; decide), l[7]'(by rw [h]; decide)] := by
  rcases l with _ | ⟨a0, l⟩; · simp at h
  rcases l with _ | ⟨a1, l⟩; · simp at h
  rcases l with _ | ⟨a2, l⟩; · simp at h
  rcases l with _ | ⟨a3, l⟩; · simp at h
  rcases l with _ | ⟨a4, l⟩; · simp at h
  rcases l with _ | ⟨a5, l⟩; · simp at h
  rcases l with _ | ⟨a6, l⟩; · simp at h
  rcases l with _ | ⟨a7, l⟩; · simp at h
  rcases l with _ | ⟨_, _⟩
  · rfl
  · simp at h

theorem mul_pow_or_add (a b : Nat) : ∀ k, b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b
  | 0, hb => by have hb0 : b = 0 := by omega
                rw [hb0]; simp
  | k + 1, hb => by
    have ih := mul_pow_or_add a (b / 2) k (by rw [Nat.pow_succ] at hb; omega)
    have h1 : (a * 2 ^ (k + 1)) ||| b = 2 * ((a * 2 ^ k) ||| (b / 2)) + b % 2 := by
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
          Nat.pow_succ, ← Nat.mul_assoc]
        have h0 : a * 2 ^ k * 2 % 2 = 0 := by omega
        have h2 : (2 * (a * 2 ^ k ||| b / 2) + b % 2) % 2 = b % 2 := by omega
        simp [h0, h2]
      | succ m =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          Nat.pow_succ, ← Nat.mul_assoc]
        have hdiv1 : a * 2 ^ k * 2 / 2 = a * 2 ^ k := by omega
        have hdiv2 : (2 * (a * 2 ^ k ||| b / 2) + b % 2) / 2 = a * 2 ^ k ||| b / 2 := by omega
        rw [hdiv1, hdiv2, Nat.testBit_or]
    rw [h1, ih, Nat.pow_succ, ← Nat.mul_assoc]; omega

theorem read_big_endian_field_loop_spec (width : Usize) (tail : Slice U8) :
    ∀ (k : Nat) (acc : U128) (idx : Usize), width.val - idx.val = k → idx.val ≤ width.val →
      acc.bv = BitVec.ofNat 128 (readBE ((oct tail).take idx.val)) →
      checksum.read_big_endian_field_loop width tail acc idx
        ⦃ r => r.bv = BitVec.ofNat 128 (readBE ((oct tail).take width.val)) ⦄
  | 0, acc, idx, hk, hj, hacc => by
    rw [checksum.read_big_endian_field_loop, loop.eq_1]
    have hjw : ¬ idx < width := by scalar_tac
    have : idx.val = width.val := by omega
    simp [checksum.read_big_endian_field_loop.body, hjw, ← this, hacc]
  | k + 1, acc, idx, hk, hj, hacc => by
    rw [checksum.read_big_endian_field_loop, loop.eq_1]
    have hjw : idx < width := by scalar_tac
    by_cases hin : idx.val < tail.length
    · have hlt : idx.val < tail.val.length := hin
      simp only [checksum.read_big_endian_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt, bind_ok, lift]
      have hsucc := usize_succ idx width.val (by scalar_tac) (by scalar_tac)
      have ih := read_big_endian_field_loop_spec width tail k
        (core.num.U128.wrapping_add (core.num.U128.wrapping_mul acc 256#u128)
          (UScalar.cast UScalarTy.U128 tail.val[idx.val]))
        (core.num.Usize.saturating_add idx 1#usize) (by omega) (by omega) (by
          rw [hsucc, List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
            Option.toList_some, readBE_append_single]
          simp only [core.num.U128.wrapping_add_bv_eq, core.num.U128.wrapping_mul_bv_eq, hacc,
            UScalar.cast_bv_eq]
          apply BitVec.eq_of_toNat_eq
          simp [oct, BitVec.toNat_mul, BitVec.toNat_add])
      simp only [checksum.read_big_endian_field_loop, checksum.read_big_endian_field_loop.body,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, bind_ok, lift] at ih
      exact ih
    · have hlt : ¬ idx.val < tail.val.length := hin
      simp only [checksum.read_big_endian_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega : tail.val.length ≤ idx.val), bind_ok,
        WP.spec_ok]
      rw [hacc, List.take_of_length_le (by simp [oct]; omega),
        List.take_of_length_le (by simp [oct]; omega)]

theorem read_big_endian_field_spec (frame : Slice U8) (offset width : Usize) :
    checksum.read_big_endian_field frame offset width
      ⦃ r => r.bv = BitVec.ofNat 128 (E2E.field (oct frame) offset.val width.val) ⦄ := by
  unfold checksum.read_big_endian_field
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, bind_ok]
  split
  · simp only [bind_ok]
    have hd : oct (frame.drop offset) = (oct frame).drop offset.val := by
      simp [oct, Slice.drop, List.map_drop]
    have := read_big_endian_field_loop_spec width (frame.drop offset) width.val 0#u128 0#usize
      (by simp) (by simp) (by simp [readBE, readLE])
    rw [hd] at this
    simpa [E2E.field] using this
  · simp only [bind_ok, WP.spec_ok]
    have : (oct frame).length ≤ offset.val := by simp [Slice.length] at *; omega
    simp [E2E.field, List.drop_of_length_le this, readBE, readLE]

theorem field_lt (f : Bytes) (o w : Nat) : E2E.field f o w < 256 ^ w := by
  unfold E2E.field
  have h1 := readBE_lt ((f.drop o).take w)
  have h2 : ((f.drop o).take w).length ≤ w := by simp
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

@[step]
theorem read_big_endian_field_val_spec (f : Slice U8) (o w : Usize) (hw : w.val ≤ 16) :
    checksum.read_big_endian_field f o w ⦃ r => r.val = E2E.field (oct f) o.val w.val ⦄ := by
  apply WP.spec_mono (read_big_endian_field_spec f o w)
  intro r hr
  have hlt : E2E.field (oct f) o.val w.val < 2 ^ 128 :=
    lt_of_lt_of_le (field_lt _ _ _) (by
      calc 256 ^ w.val ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) hw
        _ = 2 ^ 128 := by norm_num)
  have := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hlt] at this
  exact this

theorem list_set_opt_none {α} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => by simp
  | _ :: xs, 0 => by simp
  | _ :: xs, i + 1 => by simp [List.set_opt, list_set_opt_none xs i]

theorem list_set_opt_some {α} : ∀ (l : List α) (i : Nat) (y : α), l.set_opt i (some y) = l.set i y
  | [], _, _ => by simp
  | _ :: xs, 0, _ => by simp
  | _ :: xs, i + 1, y => by simp [List.set_opt, list_set_opt_some xs i y]

/-- `write_slice` semantics: overwrite `s` starting at `p0`, dropping octets past the end. -/
def patch : Bytes → Nat → Bytes → Bytes
  | s, _, [] => s
  | s, p0, x :: xs => patch (s.set p0 x) (p0 + 1) xs

theorem patch_length : ∀ (s : Bytes) (p0 : Nat) (src : Bytes), (patch s p0 src).length = s.length
  | _, _, [] => rfl
  | _, p0, _ :: xs => by simp [patch, patch_length _ (p0 + 1) xs]

theorem patch_eq : ∀ (s : Bytes) (p0 : Nat) (src : Bytes), p0 + src.length ≤ s.length →
    patch s p0 src = s.take p0 ++ src ++ s.drop (p0 + src.length)
  | s, p0, [], _ => by simp [patch]
  | s, p0, x :: xs, h => by
    simp only [List.length_cons] at h
    rw [patch, patch_eq _ (p0 + 1) xs (by simp; omega)]
    have hat : p0 < s.length := by omega
    simp only [List.length_cons]
    rw [List.take_add_one, List.getElem?_set_self (by simpa using hat)]
    simp only [Option.toList_some, List.take_set_of_le (Nat.le_refl p0), List.drop_set_of_lt (by omega),
      List.append_assoc, List.singleton_append, List.cons_append]
    rw [show p0 + 1 + xs.length = p0 + (xs.length + 1) by omega]
    have : List.drop (p0 + (xs.length + 1)) (List.set s p0 x) = List.drop (p0 + (xs.length + 1)) s := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2
        simp only [List.getElem_drop, List.getElem_set]
        split <;> first | omega | rfl
    simp [this]

theorem patch_append (W src : Bytes) (k : Nat) (h : src.length ≤ k) :
    patch (W ++ List.replicate k 0) W.length src = (W ++ src) ++ List.replicate (k - src.length) 0 := by
  rw [patch_eq _ _ _ (by simp; omega)]
  simp [List.take_append_of_le_length, List.drop_append, List.drop_replicate]

theorem write_slice_body_some (p0 : Usize) (src : Slice U8) (i : Usize) (dest : Slice U8)
    (hi : i.val < src.val.length) :
    data_id.write_slice_loop.body p0 src i dest =
      ok (ControlFlow.cont (core.num.Usize.saturating_add i 1#usize,
        dest.set_opt (core.num.Usize.saturating_add p0 i)
          (if (dest.val[(core.num.Usize.saturating_add p0 i).val]?).isSome then some src.val[i.val]
           else none))) := by
  unfold data_id.write_slice_loop.body
  simp only [core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok, lift,
    core.slice.Slice.get_mut, core.slice.index.Usize.get_mut]
  cases h : dest.val[(core.num.Usize.saturating_add p0 i).val]? <;> simp_all

theorem write_slice_loop_spec (p0 : Usize) (src : Slice U8) :
    ∀ (k : Nat) (i : Usize) (dest : Slice U8), src.val.length - i.val = k →
      data_id.write_slice_loop i dest p0 src
        ⦃ r => oct r = patch (oct dest) (p0.val + i.val) ((oct src).drop i.val) ⦄
  | 0, i, dest, hk => by
    have hi : src.val.length ≤ i.val := by omega
    rw [data_id.write_slice_loop, loop.eq_1]
    simp [data_id.write_slice_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct src).length ≤ i.val by simpa [oct] using hi), patch]
  | k + 1, i, dest, hk => by
    have hi : i.val < src.val.length := by omega
    rw [data_id.write_slice_loop, loop.eq_1]
    simp only [write_slice_body_some p0 src i dest hi, bind_ok]
    generalize hidx : core.num.Usize.saturating_add p0 i = idx
    have hidxv : idx.val = min Usize.max (p0.val + i.val) := by
      rw [← hidx]; change (UScalar.saturating_add p0 i).val = _; rw [sat_add_val, UScalar.max_USize_eq]
    have hoct : oct (dest.set_opt idx (if (dest.val[idx.val]?).isSome then some src.val[i.val] else none)) =
        (oct dest).set (p0.val + i.val) (src.val[i.val]).bv := by
      by_cases hin : idx.val < dest.val.length
      · have he : idx.val = p0.val + i.val := by have := slice_len_le_max dest; omega
        have hin' : p0.val + i.val < dest.val.length := by omega
        simp [oct, Slice.set_opt, he, List.getElem?_eq_getElem hin, hin', list_set_opt_some, List.map_set]
      · have hge : dest.val.length ≤ p0.val + i.val := by have := slice_len_le_max dest; omega
        simp [oct, Slice.set_opt, list_set_opt_none, List.getElem?_eq_none (by omega : dest.val.length ≤ idx.val)]
        rw [List.set_eq_of_length_le (by simpa using hge)]
    have hn := usize_succ i src.val.length hi (slice_len_le_max src)
    have ih := write_slice_loop_spec p0 src k (core.num.Usize.saturating_add i 1#usize)
      (dest.set_opt idx (if (dest.val[idx.val]?).isSome then some src.val[i.val] else none)) (by omega)
    rw [hn] at ih
    rw [data_id.write_slice_loop] at ih
    apply WP.spec_mono ih
    intro r hr
    rw [hr, hoct, List.drop_eq_getElem_cons (show i.val < (oct src).length by simpa [oct] using hi)]
    simp [patch, oct, Nat.add_assoc]

@[step]
theorem write_slice_spec (dest : Slice U8) (p0 : Usize) (src : Slice U8) :
    data_id.write_slice dest p0 src ⦃ r => oct r = patch (oct dest) p0.val (oct src) ⦄ := by
  simpa using write_slice_loop_spec p0 src _ 0#usize dest rfl

theorem oct_singleton (b : U8) : oct (Array.to_slice (Array.make 1#usize [b])) = [b.bv] := by
  simp [oct, Array.to_slice, Array.make]

theorem oct_len (s : Slice U8) : (oct s).length = s.val.length := by simp [oct]

theorem write_append (buf src : Slice U8) (p0 : Usize) (W : Bytes) (k : Nat)
    (hb : oct buf = W ++ List.replicate k 0) (hp : p0.val = W.length) (hk : src.val.length ≤ k) :
    data_id.write_slice buf p0 src ⦃ r => oct r = (W ++ oct src) ++ List.replicate (k - src.val.length) 0 ⦄ := by
  apply WP.spec_mono (write_slice_spec buf p0 src)
  intro r hr
  rw [hr, hb, hp, patch_append _ _ _ (by rw [oct_len]; exact hk), oct_len]

theorem octA_from_slice {n : Usize} (a : Array U8 n) (sl : Slice U8) (h : sl.val.length = n.val) :
    octA (Array.from_slice a sl) = oct sl := by
  simp [octA, oct, Array.from_slice_val _ _ h]

theorem len_of_oct {n : Usize} (_ : Array U8 n) (sl : Slice U8) (W : Bytes) (k : Nat)
    (h : oct sl = W ++ List.replicate k 0) (hl : W.length + k = n.val) : sl.val.length = n.val := by
  have := congrArg List.length h
  simp [oct] at this; omega

theorem bne_true_val {ty : UScalarTy} (a c : UScalar ty) : (a != c) = true ↔ a.val ≠ c.val := by
  rw [bne_iff_ne]; constructor
  · intro h e; exact h ((UScalar.eq_equiv _ _).mpr e)
  · intro h e; exact h (congrArg UScalar.val e)

end UpWireE2eCore
