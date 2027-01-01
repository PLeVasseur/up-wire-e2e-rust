-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Common
import UPProtocol.Spec.Wires.Identity

/-!
# SHA-256 refinement (`UPProtocol.Wires.E2E.sha256`)

Reproduces the four private SHA-256 helpers from `Spec/Wires/Identity.lean` and proves
`specSha256_eq : E2E.sha256 bs = specSha256 bs` by `rfl`, then proves `checksum.sha256`
equals `E2E.sha256` on every byte slice.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E

namespace UpWireE2eCore

def specInitial : _root_.Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
   0x1f83d9ab, 0x5be0cd19]

def specConstants : _root_.Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
   0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
   0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
   0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
   0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
   0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def specRotate (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

def specCompress (h : _root_.Array UInt32) (block : Bytes) : _root_.Array UInt32 := Id.run do
  let mut w : _root_.Array UInt32 := #[]
  for i in [:16] do
    w := w.push (readBE ((block.drop (4*i)).take 4)).toUInt32
  for i in [16:64] do
    let a := w[i-15]!
    let b := w[i-2]!
    let s := specRotate a 7 ^^^ specRotate a 18 ^^^ (a >>> 3)
    let t := specRotate b 17 ^^^ specRotate b 19 ^^^ (b >>> 10)
    w := w.push (w[i-16]! + s + w[i-7]! + t)
  let mut v := h
  for i in [:64] do
    let a := v[0]!
    let b := v[1]!
    let c := v[2]!
    let e := v[4]!
    let ch := (e &&& v[5]!) ^^^ (~~~e &&& v[6]!)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let x := specRotate e 6 ^^^ specRotate e 11 ^^^ specRotate e 25
    let y := specRotate a 2 ^^^ specRotate a 13 ^^^ specRotate a 22
    let t := v[7]! + x + ch + specConstants[i]! + w[i]!
    v := #[t + y + maj, a, b, c, v[3]! + t, e, v[5]!, v[6]!]
  return h.zipWith (· + ·) v

def specSha256 (bs : Bytes) : Bytes :=
  let n := bs.length
  let bytes := bs ++ [128] ++ List.replicate ((119 - n % 64) % 64) 0 ++ writeBE 8 (8*n)
  let h := (List.range (bytes.length / 64)).foldl
    (fun h i => specCompress h ((bytes.drop (64*i)).take 64)) specInitial
  h.toList.flatMap fun x => writeBE 4 x.toNat

/-- Definitional identity with the frozen `UPProtocol.Wires.E2E.sha256`. -/
theorem specSha256_eq (bs : Bytes) : E2E.sha256 bs = specSha256 bs := rfl

/-- Rust `u32` as Lean `UInt32`. -/
def toU (x : U32) : UInt32 := UInt32.ofBitVec x.bv

theorem rot_bv (u n : UInt32) (h0 : 0 < n.toNat) (h1 : n.toNat < 32) :
    (specRotate u n).toBitVec = u.toBitVec.rotateRight n.toNat := by
  rw [BitVec.rotateRight_def]
  simp only [specRotate, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  have e1 : (n.toBitVec % 32).toNat = n.toNat % 32 := by simp [BitVec.toNat_umod]
  have e2 : ((32 - n).toBitVec % 32).toNat = 32 - n.toNat % 32 := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub]; omega
  rw [e1, e2]

theorem rot_eq (x n : U32) (h0 : 0 < n.val) (h1 : n.val < 32) :
    toU (core.num.U32.rotate_right x n) = specRotate (toU x) (UInt32.ofBitVec n.bv) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [rot_bv _ _ (by simpa using h0) (by simpa using h1)]
  simp only [toU, core.num.U32.rotate_right, UScalar.rotate_right, UInt32.toBitVec_ofBitVec]
  rfl

def sig0 (a : UInt32) : UInt32 := specRotate a 7 ^^^ specRotate a 18 ^^^ (a >>> 3)
def sig1 (b : UInt32) : UInt32 := specRotate b 17 ^^^ specRotate b 19 ^^^ (b >>> 10)
def bigSig0 (a : UInt32) : UInt32 := specRotate a 2 ^^^ specRotate a 13 ^^^ specRotate a 22
def bigSig1 (e : UInt32) : UInt32 := specRotate e 6 ^^^ specRotate e 11 ^^^ specRotate e 25
def chF (e f g : UInt32) : UInt32 := (e &&& f) ^^^ (~~~e &&& g)
def majF (a b c : UInt32) : UInt32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

@[simp] theorem toU_xor (a b : U32) : toU (a ^^^ b) = toU a ^^^ toU b := rfl
@[simp] theorem toU_and (a b : U32) : toU (a &&& b) = toU a &&& toU b := rfl
@[simp] theorem toU_not (a : U32) : toU (~~~ a) = ~~~ toU a := rfl
@[simp] theorem toU_add (a b : U32) : toU (core.num.U32.wrapping_add a b) = toU a + toU b := by
  apply UInt32.eq_of_toBitVec_eq; simp [toU]
@[simp] theorem toU_toNat (x : U32) : (toU x).toNat = x.val := rfl

theorem toU_shr (x r : U32) (k : Nat) (hk : k < 32) (h : r.bv = x.bv >>> k) :
    toU r = toU x >>> (UInt32.ofNat k) := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [toU, UInt32.toBitVec_ofBitVec, UInt32.toBitVec_shiftRight, h, BitVec.ushiftRight_eq']
  congr 1; simp; omega

@[step]
theorem sha256_small_sigma0_spec (x : U32) :
    checksum.sha256_small_sigma0 x ⦃ r => toU r = sig0 (toU x) ⦄ := by
  unfold checksum.sha256_small_sigma0
  simp only [lift, bind_ok]
  step as ⟨c, _, hc1⟩
  simp only [toU_xor, rot_eq x 7#u32 (by decide) (by decide),
    rot_eq x 18#u32 (by decide) (by decide), toU_shr x c 3 (by omega) hc1, sig0]
  rfl

@[step]
theorem sha256_small_sigma1_spec (x : U32) :
    checksum.sha256_small_sigma1 x ⦃ r => toU r = sig1 (toU x) ⦄ := by
  unfold checksum.sha256_small_sigma1
  simp only [lift, bind_ok]
  step as ⟨c, _, hc1⟩
  simp only [toU_xor, rot_eq x 17#u32 (by decide) (by decide),
    rot_eq x 19#u32 (by decide) (by decide), toU_shr x c 10 (by omega) hc1, sig1]
  rfl

@[step]
theorem sha256_big_sigma0_spec (x : U32) :
    checksum.sha256_big_sigma0 x ⦃ r => toU r = bigSig0 (toU x) ⦄ := by
  unfold checksum.sha256_big_sigma0
  simp only [lift, bind_ok, WP.spec_ok, toU_xor,
    rot_eq x 2#u32 (by decide) (by decide), rot_eq x 13#u32 (by decide) (by decide),
    rot_eq x 22#u32 (by decide) (by decide), bigSig0]
  rfl

@[step]
theorem sha256_big_sigma1_spec (x : U32) :
    checksum.sha256_big_sigma1 x ⦃ r => toU r = bigSig1 (toU x) ⦄ := by
  unfold checksum.sha256_big_sigma1
  simp only [lift, bind_ok, WP.spec_ok, toU_xor,
    rot_eq x 6#u32 (by decide) (by decide), rot_eq x 11#u32 (by decide) (by decide),
    rot_eq x 25#u32 (by decide) (by decide), bigSig1]
  rfl

@[step]
theorem sha256_choose_spec (e f g : U32) :
    checksum.sha256_choose e f g ⦃ r => toU r = chF (toU e) (toU f) (toU g) ⦄ := by
  simp only [checksum.sha256_choose, chF, lift, bind_ok, WP.spec_ok, toU_xor, toU_and, toU_not]

@[step]
theorem sha256_majority_spec (a b c : U32) :
    checksum.sha256_majority a b c ⦃ r => toU r = majF (toU a) (toU b) (toU c) ⦄ := by
  simp only [checksum.sha256_majority, majF, lift, bind_ok, WP.spec_ok, toU_xor, toU_and]

theorem sha256_K_eq : checksum.SHA256_ROUND_CONSTANTS.val.map toU = specConstants.toList := by
  unfold checksum.SHA256_ROUND_CONSTANTS specConstants; rfl

@[step]
theorem sha256_round_constant_spec (i : Usize) (h : i.val < 64) :
    checksum.sha256_round_constant i ⦃ r => toU r = specConstants[i.val]! ⦄ := by
  unfold checksum.sha256_round_constant
  have hl : checksum.SHA256_ROUND_CONSTANTS.val.length = 64 := by simp
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    Array.to_slice]
  have hi : i.val < checksum.SHA256_ROUND_CONSTANTS.val.length := by omega
  rw [Slice.from_val, List.getElem?_eq_getElem hi]
  simp only [WP.spec_ok]
  have := congrArg (fun l => l[i.val]!) sha256_K_eq
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.getD_some] at this
  rw [this]
  simp [getElem!_def]

theorem readBE_take4_lt (l : Bytes) : readBE (l.take 4) < 2 ^ 32 := by
  have := readBE_lt (l.take 4)
  have h2 : (l.take 4).length ≤ 4 := by simp
  calc readBE (l.take 4) < 256 ^ (l.take 4).length := this
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h2
    _ = 2 ^ 32 := by norm_num

@[step]
theorem sha256_word_at_spec (block : Slice U8) (off : Usize) :
    checksum.sha256_word_at block off ⦃ r => toU r = (readBE (((oct block).drop off.val).take 4)).toUInt32 ⦄ := by
  unfold checksum.sha256_word_at
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hlt := readBE_take4_lt ((oct block).drop off.val)
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h2 : y.bv.toNat = y.val := rfl
  change y.bv.toNat = _
  rw [h2, hy, hx, Nat.mod_eq_of_lt (by simpa [E2E.field] using hlt)]
  simp [E2E.field, Nat.toUInt32]
  omega

def schedW (blk : Bytes) (i : Nat) : UInt32 :=
  if i < 16 then (readBE ((blk.drop (4 * i)).take 4)).toUInt32
  else schedW blk (i - 16) + sig0 (schedW blk (i - 15)) + schedW blk (i - 7) + sig1 (schedW blk (i - 2))
termination_by i
decreasing_by all_goals omega

theorem schedW_lt (blk : Bytes) (i : Nat) (h : i < 16) :
    schedW blk i = (readBE ((blk.drop (4 * i)).take 4)).toUInt32 := by
  rw [schedW]; simp [h]

theorem schedW_ge (blk : Bytes) (i : Nat) :
    schedW blk (i + 16) = schedW blk i + sig0 (schedW blk (i + 1)) + schedW blk (i + 9) +
      sig1 (schedW blk (i + 14)) := by
  rw [schedW]; simp only [show ¬ (i + 16 < 16) by omega, ↓reduceIte]
  congr 2

def roundF (W : Nat → UInt32) (v : _root_.Array UInt32) (i : Nat) : _root_.Array UInt32 :=
  let a := v[0]!
  let b := v[1]!
  let c := v[2]!
  let e := v[4]!
  let ch := (e &&& v[5]!) ^^^ (~~~e &&& v[6]!)
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let x := specRotate e 6 ^^^ specRotate e 11 ^^^ specRotate e 25
  let y := specRotate a 2 ^^^ specRotate a 13 ^^^ specRotate a 22
  let t := v[7]! + x + ch + specConstants[i]! + W i
  #[t + y + maj, a, b, c, v[3]! + t, e, v[5]!, v[6]!]

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (init : β), (∀ i ∈ l, ∀ v, f v i = g v i) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldl_cons]
    rw [h x (by simp) init]
    exact foldl_congr_mem f g xs _ (fun i hi v => h i (by simp [hi]) v)

theorem getElem!_mapRange (W : Nat → UInt32) (n j : Nat) (h : j < n) :
    ((List.map W (List.range n)).toArray)[j]! = W j := by
  simp [h]

theorem sched_first (blk : Bytes) :
    (List.range' 0 16).foldl (fun w i => w.push (readBE ((blk.drop (4 * i)).take 4)).toUInt32) #[] =
      ((List.range 16).map (schedW blk)).toArray := by
  have : ∀ k ≤ 16, (List.range' 0 k).foldl (fun w i => w.push (readBE ((blk.drop (4 * i)).take 4)).toUInt32) #[] =
      ((List.range k).map (schedW blk)).toArray := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [List.range'_concat, List.foldl_append, ih (by omega)]
      simp [List.range_succ, schedW_lt blk k (by omega)]
  exact this 16 le_rfl

theorem sched_second (blk : Bytes) :
    (List.range' 16 48).foldl (fun w i =>
        w.push (w[i - 16]! + (specRotate w[i - 15]! 7 ^^^ specRotate w[i - 15]! 18 ^^^ w[i - 15]! >>> 3) +
          w[i - 7]! + (specRotate w[i - 2]! 17 ^^^ specRotate w[i - 2]! 19 ^^^ w[i - 2]! >>> 10)))
      ((List.range 16).map (schedW blk)).toArray = ((List.range 64).map (schedW blk)).toArray := by
  have : ∀ k ≤ 48, (List.range' 16 k).foldl (fun w i =>
        w.push (w[i - 16]! + (specRotate w[i - 15]! 7 ^^^ specRotate w[i - 15]! 18 ^^^ w[i - 15]! >>> 3) +
          w[i - 7]! + (specRotate w[i - 2]! 17 ^^^ specRotate w[i - 2]! 19 ^^^ w[i - 2]! >>> 10)))
      ((List.range 16).map (schedW blk)).toArray = ((List.range (16 + k)).map (schedW blk)).toArray := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [List.range'_concat, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [getElem!_mapRange _ _ _ (by omega), getElem!_mapRange _ _ _ (by omega),
        getElem!_mapRange _ _ _ (by omega), getElem!_mapRange _ _ _ (by omega)]
      have hw := schedW_ge blk k
      simp only [Nat.one_mul, show 16 + k - 16 = k by omega, show 16 + k - 15 = k + 1 by omega,
        show 16 + k - 7 = k + 9 by omega, show 16 + k - 2 = k + 14 by omega]
      rw [show 16 + (k + 1) = (16 + k) + 1 by omega, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_toArray, Array.push_eq_append]
      congr 2
      rw [show 16 + k = k + 16 by omega, hw]
      rfl
  simpa using this 48 (by omega)

theorem specCompress_eq (h : _root_.Array UInt32) (blk : Bytes) :
    specCompress h blk = h.zipWith (· + ·) ((List.range' 0 64).foldl (roundF (schedW blk)) h) := by
  unfold specCompress
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure]
  simp only [show (16 - 0 + 1 - 1) / 1 = 16 by rfl, show (64 - 16 + 1 - 1) / 1 = 48 by rfl,
    show (64 - 0 + 1 - 1) / 1 = 64 by rfl, sched_first, sched_second]
  show _root_.Array.zipWith _ h _ = _
  refine congrArg (_root_.Array.zipWith _ h) ?_
  apply foldl_congr_mem
  intro i hi v
  simp only [List.mem_range'] at hi
  rw [getElem!_mapRange _ _ _ (by omega)]
  simp only [roundF]

def st8 (a b c d e f g h : U32) : _root_.Array UInt32 := #[toU a, toU b, toU c, toU d, toU e, toU f, toU g, toU h]

theorem roundF_st8 (W : Nat → UInt32) (a b c d e f g h : U32) (i : Nat) :
    roundF W (st8 a b c d e f g h) i =
      #[toU h + bigSig1 (toU e) + chF (toU e) (toU f) (toU g) + specConstants[i]! + W i + bigSig0 (toU a) +
          majF (toU a) (toU b) (toU c),
        toU a, toU b, toU c,
        toU d + (toU h + bigSig1 (toU e) + chF (toU e) (toU f) (toU g) + specConstants[i]! + W i),
        toU e, toU f, toU g] := by
  simp [roundF, st8, bigSig1, bigSig0, chF, majF]

theorem sha256_compress_loop_unfold
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : U32) (i : Usize) :
    checksum.sha256_compress_loop w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h i =
      (do
        let r ← checksum.sha256_compress_loop.body w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h i
        match r with
        | ControlFlow.cont y => checksum.sha256_compress_loop y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [checksum.sha256_compress_loop, loop.eq_1]
  congr 1; funext r; rcases r with _ | _ <;> rfl

theorem sha256_compress_loop_spec (W : Nat → UInt32) (H : _root_.Array UInt32)
    (hW : ∀ n, W (n + 16) = W n + sig0 (W (n + 1)) + W (n + 9) + sig1 (W (n + 14))) :
    ∀ (k : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : U32) (i : Usize),
      64 - i.val = k → i.val ≤ 64 →
      toU w0 = W (i.val + 0) → toU w1 = W (i.val + 1) → toU w2 = W (i.val + 2) → toU w3 = W (i.val + 3) →
      toU w4 = W (i.val + 4) → toU w5 = W (i.val + 5) → toU w6 = W (i.val + 6) → toU w7 = W (i.val + 7) →
      toU w8 = W (i.val + 8) → toU w9 = W (i.val + 9) → toU w10 = W (i.val + 10) → toU w11 = W (i.val + 11) →
      toU w12 = W (i.val + 12) → toU w13 = W (i.val + 13) → toU w14 = W (i.val + 14) → toU w15 = W (i.val + 15) →
      st8 a b c d e f g h = (List.range' 0 i.val).foldl (roundF W) H →
      checksum.sha256_compress_loop w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h i ⦃ r =>
        st8 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 =
          (List.range' 0 64).foldl (roundF W) H ⦄
  | 0, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h, i,
      hk, hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst => by
    rw [sha256_compress_loop_unfold]
    have hi64 : i.val = 64 := by omega
    have : ¬ i < 64#usize := by scalar_tac
    simp only [checksum.sha256_compress_loop.body, this, ↓reduceIte, bind_ok, WP.spec_ok]
    rw [hst, hi64]
  | k + 1, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h, i,
      hk, hi, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hst => by
    rw [sha256_compress_loop_unfold]
    have hlt : i < 64#usize := by scalar_tac
    simp only [checksum.sha256_compress_loop.body, hlt, ↓reduceIte]
    step with sha256_big_sigma1_spec as ⟨x1, hx1⟩
    simp only [lift, bind_ok]
    step with sha256_choose_spec as ⟨x2, hx2⟩
    step with sha256_round_constant_spec as ⟨x3, hx3⟩
    step with sha256_big_sigma0_spec as ⟨x4, hx4⟩
    step with sha256_majority_spec as ⟨x5, hx5⟩
    step with sha256_small_sigma0_spec as ⟨x6, hx6⟩
    step with sha256_small_sigma1_spec as ⟨x7, hx7⟩
    have hn := usize_succ i 64 (by scalar_tac) (by have := usize_max_ge; omega)
    have hnw : toU (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add w0 x6) w9) x7) =
        W (i.val + 1 + 15) := by
      rw [show i.val + 1 + 15 = i.val + 16 by omega, hW]
      simp only [toU_add, hx6, hx7, h0, h1, h9, h14, Nat.add_zero]
    have hst' : st8
        (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add (core.num.U32.wrapping_add h x1) x2) x3) w0) x4) x5)
        a b c
        (core.num.U32.wrapping_add d (core.num.U32.wrapping_add (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add (core.num.U32.wrapping_add h x1) x2) x3) w0))
        e f g = (List.range' 0 (i.val + 1)).foldl (roundF W) H := by
      rw [List.range'_concat, List.foldl_append, ← hst]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul, roundF_st8]
      simp only [st8, toU_add, hx1, hx2, hx3, hx4, hx5, h0, Nat.add_zero]
    exact sha256_compress_loop_spec W H hW k w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add w0 x6) w9) x7)
      (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add (core.num.U32.wrapping_add h x1) x2) x3) w0) x4) x5)
      a b c
      (core.num.U32.wrapping_add d (core.num.U32.wrapping_add (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add (core.num.U32.wrapping_add h x1) x2) x3) w0))
      e f g (core.num.Usize.saturating_add i 1#usize) (by omega) (by omega)
      (by rw [h1, hn]) (by rw [h2, hn]) (by rw [h3, hn]) (by rw [h4, hn])
      (by rw [h5, hn]) (by rw [h6, hn]) (by rw [h7, hn]) (by rw [h8, hn])
      (by rw [h9, hn]) (by rw [h10, hn]) (by rw [h11, hn]) (by rw [h12, hn])
      (by rw [h13, hn]) (by rw [h14, hn]) (by rw [h15, hn])
      (by rw [hn]; exact hnw) (by rw [hn]; exact hst')

@[step]
theorem sha256_compress_spec (hs : Array U32 8#usize) (block : Slice U8) :
    checksum.sha256_compress hs block ⦃ r =>
      (r.val.map toU).toArray = specCompress (hs.val.map toU).toArray (oct block) ⦄ := by
  unfold checksum.sha256_compress
  have heta := list_eta8 hs.val (by simp)
  have hW := schedW_ge (oct block)
  step with sha256_word_at_spec as ⟨w0, hw0⟩
  step with sha256_word_at_spec as ⟨w1, hw1⟩
  step with sha256_word_at_spec as ⟨w2, hw2⟩
  step with sha256_word_at_spec as ⟨w3, hw3⟩
  step with sha256_word_at_spec as ⟨w4, hw4⟩
  step with sha256_word_at_spec as ⟨w5, hw5⟩
  step with sha256_word_at_spec as ⟨w6, hw6⟩
  step with sha256_word_at_spec as ⟨w7, hw7⟩
  step with sha256_word_at_spec as ⟨w8, hw8⟩
  step with sha256_word_at_spec as ⟨w9, hw9⟩
  step with sha256_word_at_spec as ⟨w10, hw10⟩
  step with sha256_word_at_spec as ⟨w11, hw11⟩
  step with sha256_word_at_spec as ⟨w12, hw12⟩
  step with sha256_word_at_spec as ⟨w13, hw13⟩
  step with sha256_word_at_spec as ⟨w14, hw14⟩
  step with sha256_word_at_spec as ⟨w15, hw15⟩
  step*
  have hH : st8 h0 h1 h2 h3 h4 h5 h6 h7 =
      (List.range' 0 (0#usize).val).foldl (roundF (schedW (oct block))) (hs.val.map toU).toArray := by
    rw [show (0#usize).val = 0 from rfl, List.range'_zero, List.foldl_nil]
    rw [heta]; subst_vars; rfl
  step with sha256_compress_loop_spec (schedW (oct block)) (hs.val.map toU).toArray hW 64
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 h0 h1 h2 h3 h4 h5 h6 h7 0#usize (by rfl) (by simp)
    (by rw [hw0, show (0#usize).val + 0 = 0 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw1, show (0#usize).val + 1 = 1 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw2, show (0#usize).val + 2 = 2 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw3, show (0#usize).val + 3 = 3 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw4, show (0#usize).val + 4 = 4 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw5, show (0#usize).val + 5 = 5 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw6, show (0#usize).val + 6 = 6 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw7, show (0#usize).val + 7 = 7 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw8, show (0#usize).val + 8 = 8 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw9, show (0#usize).val + 9 = 9 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw10, show (0#usize).val + 10 = 10 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw11, show (0#usize).val + 11 = 11 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw12, show (0#usize).val + 12 = 12 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw13, show (0#usize).val + 13 = 13 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw14, show (0#usize).val + 14 = 14 from rfl, schedW_lt _ _ (by omega)])
    (by rw [hw15, show (0#usize).val + 15 = 15 from rfl, schedW_lt _ _ (by omega)])
    hH as ⟨a1, b1, c1, d1, e1, f1, g1, h1', hres⟩
  step*
  rw [specCompress_eq, ← hres, heta]
  subst_vars
  simp [st8, Array.make]

theorem schedW_take64 (blk : Bytes) : ∀ i, schedW (blk.take 64) i = schedW blk i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < 16
    · rw [schedW_lt _ _ hi, schedW_lt _ _ hi]
      congr 2; rw [List.drop_take, List.take_take]; congr 1; omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 16 := ⟨i - 16, by omega⟩
      rw [schedW_ge, schedW_ge, ih m (by omega), ih (m + 1) (by omega), ih (m + 9) (by omega), ih (m + 14) (by omega)]

theorem specCompress_take64 (h : _root_.Array UInt32) (blk : Bytes) :
    specCompress h (blk.take 64) = specCompress h blk := by
  rw [specCompress_eq, specCompress_eq]
  have : schedW (blk.take 64) = schedW blk := funext (schedW_take64 blk)
  rw [this]

def hsA (hs : Array U32 8#usize) : _root_.Array UInt32 := (hs.val.map toU).toArray

@[step]
theorem sha256_compress_at_spec (hs : Array U32 8#usize) (bs : Slice U8) (off : Usize) (h : off.val ≤ bs.val.length) :
    checksum.sha256_compress_at hs bs off ⦃ r => hsA r = specCompress (hsA hs) ((oct bs).drop off.val) ⦄ := by
  unfold checksum.sha256_compress_at
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have : off.val ≤ bs.length := h
  simp only [this, ↓reduceIte, bind_ok]
  apply WP.spec_mono (sha256_compress_spec hs (bs.drop off))
  intro r hr
  simp only [hsA, hr]; congr 1; simp [oct, Slice.drop, List.map_drop]

theorem H0_eq : hsA checksum.SHA256_INITIAL_WORDS = specInitial := by
  unfold hsA checksum.SHA256_INITIAL_WORDS specInitial; rfl

def blockStep (m : Bytes) (h : _root_.Array UInt32) (i : Nat) : _root_.Array UInt32 :=
  specCompress h ((m.drop (64 * i)).take 64)

theorem sha256_loop_spec (bs : Slice U8) (full : Usize) (hfull : full.val = bs.val.length / 64) :
    ∀ (k : Nat) (hs : Array U32 8#usize) (i : Usize), full.val - i.val = k → i.val ≤ full.val →
      checksum.sha256_loop bs full hs i ⦃ r =>
        hsA r = (List.range' i.val k).foldl (blockStep (oct bs)) (hsA hs) ⦄
  | 0, hs, i, hk, hi => by
    rw [checksum.sha256_loop, loop.eq_1]
    have : ¬ i < full := by scalar_tac
    simp [checksum.sha256_loop.body, this]
  | k + 1, hs, i, hk, hi => by
    rw [checksum.sha256_loop, loop.eq_1]
    have hlt : i < full := by scalar_tac
    simp only [checksum.sha256_loop.body, hlt, ↓reduceIte]
    have h64 : 64 * i.val + 64 ≤ bs.val.length := by omega
    have h6 : (6#i32).val < (System.Platform.numBits : Int) := by
      cases System.Platform.numBits_eq <;> simp [*]
    step as ⟨o, ho, _⟩
    have hov : o.val = 64 * i.val := by
      have := slice_len_le_max bs
      rw [ho, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; ring
    step with sha256_compress_at_spec hs bs o (by omega) as ⟨hs1, hhs1⟩
    simp only [lift, bind_ok]
    have hn := usize_succ i full.val (by omega) (by have := slice_len_le_max bs; scalar_tac)
    have ih := sha256_loop_spec bs full hfull k hs1 (core.num.Usize.saturating_add i 1#usize) (by omega) (by omega)
    rw [hn] at ih
    rw [checksum.sha256_loop] at ih
    simp only [checksum.sha256_loop.body, lift, bind_ok] at ih
    apply WP.spec_mono ih
    intro r hr
    rw [hr, List.range'_succ, List.foldl_cons, hhs1, hov, blockStep, specCompress_take64]

def padOct (t : Bytes) (bits : Nat) (j : Nat) : Octet :=
  if j < t.length then t[j]!
  else if j = t.length then 128
  else
    let e := if t.length < 56 then 64 else 128
    if j ≥ e ∨ j < e - 8 then 0 else (writeBE 8 bits)[j - (e - 8)]!

@[step]
theorem sha256_pad_byte_spec (tail : Slice U8) (bits : U64) (j : Usize) :
    checksum.sha256_pad_byte tail bits j ⦃ r => r.bv = padOct (oct tail) bits.val j.val ⦄ := by
  unfold checksum.sha256_pad_byte
  have hl : (oct tail).length = tail.val.length := by simp [oct]
  dsimp only
  split
  · rename_i h
    have h' : j.val < tail.val.length := by simpa using h
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem h', bind_ok, WP.spec_ok]
    simp [padOct, h', oct]
  · rename_i h
    split
    · rename_i h2
      have : j.val = tail.val.length := by rw [UScalar.eq_equiv] at h2; simpa using h2
      simp [padOct, hl, this]
    · rename_i h2
      have h2' : j.val ≠ tail.val.length := fun e => h2 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
      have hge : ¬ j.val < tail.val.length := by simpa using h
      have hE : ∀ (c : Prop) [Decidable c], (if c then (ok 64#usize : Result Usize) else ok 128#usize) =
          ok (if c then 64#usize else 128#usize) := by intro c _; split <;> rfl
      rw [hE, bind_ok]
      have hev : (if tail.len < 56#usize then 64#usize else 128#usize).val =
          (if tail.val.length < 56 then 64 else 128) := by
        by_cases c : tail.val.length < 56
        · have : tail.len < 56#usize := by scalar_tac
          simp [this, c]
        · have : ¬ tail.len < 56#usize := by scalar_tac
          simp [this, c]
      have hE8 : 8 ≤ (if tail.val.length < 56 then 64 else 128) := by split <;> omega
      have hspec : padOct (oct tail) bits.val j.val =
          (if j.val ≥ (if tail.val.length < 56 then 64 else 128) ∨
              j.val < (if tail.val.length < 56 then 64 else 128) - 8 then 0
           else (writeBE 8 bits.val)[j.val - ((if tail.val.length < 56 then 64 else 128) - 8)]!) := by
        simp only [padOct, hl, hge, h2', ↓reduceIte]
      rw [hspec]
      generalize hEv : (if tail.len < 56#usize then 64#usize else 128#usize) = E at hev
      generalize hE' : (if tail.val.length < 56 then 64 else 128) = E' at hev hE8
      simp only [lift, bind_ok]
      have hsub : (core.num.Usize.saturating_sub E 8#usize).val = E.val - 8 := by
        change (UScalar.saturating_sub _ _).val = _; rw [sat_sub_val]; simp
      split
      · rename_i h3
        have : j.val ≥ E' := by rw [← hev]; scalar_tac
        simp only [WP.spec_ok, show (j.val ≥ E' ∨ j.val < E' - 8) from Or.inl this, ↓reduceIte]
        rfl
      · rename_i h3
        have h3' : j.val < E' := by rw [← hev]; scalar_tac
        split
        · rename_i h4
          have : j.val < E' - 8 := by
            have : j.val < (core.num.Usize.saturating_sub E 8#usize).val := h4
            rw [hsub, hev] at this; exact this
          simp only [WP.spec_ok, show (j.val ≥ E' ∨ j.val < E' - 8) from Or.inr this, ↓reduceIte]
          rfl
        · rename_i h4
          have h4' : ¬ j.val < E' - 8 := by
            have : ¬ j.val < (core.num.Usize.saturating_sub E 8#usize).val := h4
            rw [hsub, hev] at this; exact this
          step with encode_u64_big_endian_spec as ⟨len, hlen⟩
          simp only [bind_ok, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
          have hidx : (core.num.Usize.saturating_sub j (core.num.Usize.saturating_sub E 8#usize)).val =
              j.val - (E' - 8) := by
            change (UScalar.saturating_sub _ _).val = _; rw [sat_sub_val, hsub, hev]
          have hin : j.val - (E' - 8) < 8 := by omega
          have hlen8 : (Array.to_slice len).val.length = 8 := by simp [Array.to_slice]
          rw [hidx, List.getElem?_eq_getElem (by rw [hlen8]; exact hin)]
          have hc : ¬ (j.val ≥ E' ∨ j.val < E' - 8) := by omega
          simp only [WP.spec_ok, hc, ↓reduceIte]
          have := get_bv_of len _ hlen (j.val - (E' - 8)) (by simpa [Array.to_slice] using hin)
          simp only [Array.to_slice, Slice.from_val]
          rw [this, getElem!_pos]

theorem sha256_pad_blocks_loop_spec (tail : Slice U8) (bits : U64) :
    ∀ (k : Nat) (padded : Array U8 128#usize) (pos : Usize), 128 - pos.val = k → pos.val ≤ 128 →
      (∀ m, m < pos.val → (octA padded)[m]! = padOct (oct tail) bits.val m) →
      checksum.sha256_pad_blocks_loop tail bits padded pos
        ⦃ r => octA r = (List.range 128).map (padOct (oct tail) bits.val) ⦄
  | 0, padded, pos, hk, hle, hinv => by
    rw [checksum.sha256_pad_blocks_loop, loop.eq_1]
    have hp : pos.val = 128 := by omega
    have hlt : ¬ pos < 128#usize := by scalar_tac
    simp only [checksum.sha256_pad_blocks_loop.body, hlt, ↓reduceIte, bind_ok, WP.spec_ok]
    apply List.ext_getElem
    · simp [octA]
    · intro m hm1 hm2
      rw [List.getElem_map, List.getElem_range]
      have h128 : m < 128 := by simp [octA] at hm1; exact hm1
      have := hinv m (by omega)
      rwa [getElem!_pos (octA padded) m hm1] at this
  | k + 1, padded, pos, hk, hle, hinv => by
    rw [checksum.sha256_pad_blocks_loop, loop.eq_1]
    have hlt : pos < 128#usize := by scalar_tac
    have hp128 : pos.val < 128 := by omega
    have hget : padded.val[pos.val]? = some (padded.val[pos.val]'(by simp; exact hp128)) :=
      List.getElem?_eq_getElem (show pos.val < padded.val.length by simp; exact hp128)
    have hbody : checksum.sha256_pad_blocks_loop.body tail bits padded pos =
        (do let slot ← checksum.sha256_pad_byte tail bits pos
            ok (ControlFlow.cont (padded.from_slice (padded.to_slice.set_opt pos (some slot)),
              core.num.Usize.saturating_add pos 1#usize))) := by
      unfold checksum.sha256_pad_blocks_loop.body
      simp [hlt, lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
        core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, hget]
    simp only [hbody]
    step with sha256_pad_byte_spec as ⟨slot, hslot⟩
    have hn := usize_succ pos 128 hp128 (by have := usize_max_ge; omega)
    set padded1 := Array.from_slice padded ((Array.to_slice padded).set_opt pos (some slot)) with hp1
    have hlen1 : ((Array.to_slice padded).set_opt pos (some slot)).val.length = 128 := by
      simp [Array.to_slice, Slice.set_opt, list_set_opt_some]
    have hoct1 : octA padded1 = (octA padded).set pos.val slot.bv := by
      rw [hp1, octA_from_slice _ _ hlen1]
      simp [oct, octA, Array.to_slice, Slice.set_opt, list_set_opt_some, List.map_set]
    have hinv1 : ∀ m, m < (core.num.Usize.saturating_add pos 1#usize).val →
        (octA padded1)[m]! = padOct (oct tail) bits.val m := by
      intro m hm
      rw [hn] at hm
      rw [hoct1]
      have hm128 : m < ((octA padded).set pos.val slot.bv).length := by simp [octA]; omega
      rw [getElem!_pos ((octA padded).set pos.val slot.bv) m hm128, List.getElem_set]
      split
      · rename_i heq; subst heq; exact hslot
      · rename_i hne
        have hltm : m < pos.val := by omega
        have := hinv m hltm
        rwa [getElem!_pos (octA padded) m (by simp [octA]; omega)] at this
    have ih := sha256_pad_blocks_loop_spec tail bits k padded1
      (core.num.Usize.saturating_add pos 1#usize) (by omega) (by omega) hinv1
    rw [checksum.sha256_pad_blocks_loop] at ih
    exact ih

@[step]
theorem sha256_pad_blocks_spec (tail : Slice U8) (bits : U64) :
    checksum.sha256_pad_blocks tail bits ⦃ r => octA r = (List.range 128).map (padOct (oct tail) bits.val) ⦄ := by
  unfold checksum.sha256_pad_blocks
  exact sha256_pad_blocks_loop_spec tail bits 128 (Array.repeat 128#usize 0#u8) 0#usize rfl (by simp)
    (fun m hm => by simp at hm)

theorem writeBE8_length (b : Nat) : (writeBE 8 b).length = 8 := by simp [writeBE_8]

theorem pad_eq (t : Bytes) (bits : Nat) (hr : t.length < 64) :
    ((List.range 128).map (padOct t bits)).take (64 * (if t.length < 56 then 1 else 2)) =
      t ++ [128] ++ List.replicate ((119 - t.length % 64) % 64) 0 ++ writeBE 8 bits := by
  have hmod : t.length % 64 = t.length := Nat.mod_eq_of_lt hr
  rw [hmod]
  have hz : 64 * (if t.length < 56 then 1 else 2) = t.length + 1 + (119 - t.length) % 64 + 8 := by
    split <;> omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_map, List.length_range, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate, writeBE8_length]
    split <;> omega
  · intro j h1 h2
    simp only [List.length_take, List.length_map, List.length_range] at h1
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    simp only [padOct]
    have hE : (if t.length < 56 then 64 else 128) = 64 * (if t.length < 56 then 1 else 2) := by
      split <;> rfl
    simp only [List.append_assoc, List.getElem_append, List.length_cons, List.length_nil,
      List.length_replicate, List.getElem_cons, List.getElem_replicate, hE]
    by_cases hj : j < t.length
    · simp only [hj, ↓reduceIte, ↓reduceDIte, getElem!_pos]
    · by_cases hj2 : j = t.length
      · subst hj2; simp
      · simp only [hj, hj2, ↓reduceIte, ↓reduceDIte]
        by_cases hj3 : j < t.length + 1 + (119 - t.length) % 64
        · have : ¬ (j ≥ 64 * (if t.length < 56 then 1 else 2)) := by omega
          have h4 : j < 64 * (if t.length < 56 then 1 else 2) - 8 := by omega
          simp only [this, h4, or_true, ↓reduceIte]
          have a1 : ¬ j - t.length < 0 + 1 := by omega
          have a2 : j - t.length - (0 + 1) < (119 - t.length) % 64 := by omega
          simp only [a1, a2, ↓reduceDIte]
        · have this : ¬ (j ≥ 64 * (if t.length < 56 then 1 else 2) ∨ j < 64 * (if t.length < 56 then 1 else 2) - 8) := by omega
          have a1 : ¬ j - t.length < 0 + 1 := by omega
          have a2 : ¬ j - t.length - (0 + 1) < (119 - t.length) % 64 := by omega
          simp only [this, a1, a2, ↓reduceIte, ↓reduceDIte]
          rw [getElem!_pos _ _ (by rw [writeBE8_length]; omega)]
          congr 1; omega

def specFinal (H : _root_.Array UInt32) (t : Bytes) (b : Nat) : _root_.Array UInt32 :=
  let padded := (List.range 128).map (padOct t b)
  let h1 := specCompress H padded
  if 56 ≤ t.length then specCompress h1 (padded.drop 64) else h1

def digestOf (h : _root_.Array UInt32) : Bytes := h.toList.flatMap (fun x => writeBE 4 x.toNat)

private theorem sha256_pack_words_spec (final_state : Array U32 8#usize) :
    (do
      let w0 ← Array.index_usize final_state 0#usize
      let w1 ← Array.index_usize final_state 1#usize
      let w2 ← Array.index_usize final_state 2#usize
      let w3 ← Array.index_usize final_state 3#usize
      let w4 ← Array.index_usize final_state 4#usize
      let w5 ← Array.index_usize final_state 5#usize
      let w6 ← Array.index_usize final_state 6#usize
      let w7 ← Array.index_usize final_state 7#usize
      let a ← checksum.encode_u32_big_endian w0
      let a0 ← Array.index_usize a 0#usize
      let a1 ← Array.index_usize a 1#usize
      let a2 ← Array.index_usize a 2#usize
      let a3 ← Array.index_usize a 3#usize
      let a4 ← checksum.encode_u32_big_endian w1
      let b0 ← Array.index_usize a4 0#usize
      let b1 ← Array.index_usize a4 1#usize
      let b2 ← Array.index_usize a4 2#usize
      let b3 ← Array.index_usize a4 3#usize
      let a5 ← checksum.encode_u32_big_endian w2
      let c0 ← Array.index_usize a5 0#usize
      let c1 ← Array.index_usize a5 1#usize
      let c2 ← Array.index_usize a5 2#usize
      let c3 ← Array.index_usize a5 3#usize
      let a6 ← checksum.encode_u32_big_endian w3
      let d0 ← Array.index_usize a6 0#usize
      let d1 ← Array.index_usize a6 1#usize
      let d2 ← Array.index_usize a6 2#usize
      let d3 ← Array.index_usize a6 3#usize
      let a7 ← checksum.encode_u32_big_endian w4
      let e0 ← Array.index_usize a7 0#usize
      let e1 ← Array.index_usize a7 1#usize
      let e2 ← Array.index_usize a7 2#usize
      let e3 ← Array.index_usize a7 3#usize
      let a8 ← checksum.encode_u32_big_endian w5
      let f0 ← Array.index_usize a8 0#usize
      let f1 ← Array.index_usize a8 1#usize
      let f2 ← Array.index_usize a8 2#usize
      let f3 ← Array.index_usize a8 3#usize
      let a9 ← checksum.encode_u32_big_endian w6
      let g0 ← Array.index_usize a9 0#usize
      let g1 ← Array.index_usize a9 1#usize
      let g2 ← Array.index_usize a9 2#usize
      let g3 ← Array.index_usize a9 3#usize
      let a10 ← checksum.encode_u32_big_endian w7
      let h0 ← Array.index_usize a10 0#usize
      let h1 ← Array.index_usize a10 1#usize
      let h2 ← Array.index_usize a10 2#usize
      let h3 ← Array.index_usize a10 3#usize
      ok
        (Array.make 32#usize [
          a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1,
          e2, e3, f0, f1, f2, f3, g0, g1, g2, g3, h0, h1, h2, h3
          ]) : Result (Array U8 32#usize))
      ⦃ r => octA r = digestOf (hsA final_state) ⦄ := by
  step*
  have heta := list_eta8 final_state.val (by simp)
  simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil, digestOf, hsA]
  subst_vars
  simp only [get_bv_of a _ a_post, get_bv_of a4 _ a4_post, get_bv_of a5 _ a5_post, get_bv_of a6 _ a6_post,
    get_bv_of a7 _ a7_post, get_bv_of a8 _ a8_post, get_bv_of a9 _ a9_post, get_bv_of a10 _ a10_post]
  conv_rhs => rw [heta]
  simp [writeBE_4]

@[step]
theorem sha256_finish_spec (hs : Array U32 8#usize) (tail : Slice U8) (bits : U64) :
    checksum.sha256_finish hs tail bits ⦃ r => octA r = digestOf (specFinal (hsA hs) (oct tail) bits.val) ⦄ := by
  unfold checksum.sha256_finish
  step with sha256_pad_blocks_spec as ⟨last, hlast⟩
  simp only [lift, bind_ok]
  step with sha256_compress_at_spec hs (Array.to_slice last) 0#usize (by simp [Array.to_slice]) as ⟨hs1, hhs1⟩
  rw [oct_to_slice, hlast] at hhs1
  simp only [List.drop_zero] at hhs1
  have htl : (oct tail).length = tail.val.length := by simp [oct]
  have hbranch : (if tail.len ≥ 56#usize then
      checksum.sha256_compress_at hs1 (Array.to_slice last) 64#usize
    else ok hs1) ⦃ fs => hsA fs = specFinal (hsA hs) (oct tail) bits.val ⦄ := by
    by_cases c : tail.len ≥ 56#usize
    · have c' : 56 ≤ tail.val.length := by scalar_tac
      simp only [c, ↓reduceIte]
      step with sha256_compress_at_spec hs1 (Array.to_slice last) 64#usize (by simp [Array.to_slice]) as ⟨hs2, hhs2⟩
      rw [oct_to_slice, hlast, hhs1] at hhs2
      simp only [specFinal, htl, c', ↓reduceIte, hhs2]
    · have c' : ¬ 56 ≤ tail.val.length := by scalar_tac
      simp only [c, ↓reduceIte, WP.spec_ok, specFinal, htl, c', hhs1]
  step with hbranch as ⟨fs, hfs⟩
  rw [← hfs]
  exact sha256_pack_words_spec fs

theorem specSha256_decomp (m : Bytes) :
    specSha256 m = digestOf (specFinal ((List.range' 0 (m.length / 64)).foldl (blockStep m) specInitial)
      (m.drop (64 * (m.length / 64))) ((8 * m.length) % 2 ^ 64)) := by
  set n := m.length with hn
  set full := n / 64 with hfull
  set t := m.drop (64 * full) with ht
  have htl : t.length = n % 64 := by simp [ht, hn, hfull]; omega
  have htl64 : t.length < 64 := by rw [htl]; omega
  have hm : m = m.take (64 * full) ++ t := by rw [ht, List.take_append_drop]
  have hw : writeBE 8 (8 * n) = writeBE 8 ((8 * n) % 2 ^ 64) := by
    rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num, writeBE_mod]
  have hpad := pad_eq t ((8 * n) % 2 ^ 64) htl64
  rw [htl, Nat.mod_mod, ← hw] at hpad
  set padded := (List.range 128).map (padOct t ((8 * n) % 2 ^ 64)) with hpd
  set c := if t.length < 56 then 1 else 2 with hc
  have hc' : (if n % 64 < 56 then 1 else 2) = c := by rw [hc, htl]
  rw [hc'] at hpad
  have hlen128 : padded.length = 128 := by simp [hpd]
  have hbytes : m ++ [128] ++ List.replicate ((119 - n % 64) % 64) 0 ++ writeBE 8 (8 * n) =
      m.take (64 * full) ++ padded.take (64 * c) := by
    rw [hpad]; conv_lhs => rw [hm]
    simp only [List.append_assoc]
  have hlen : (m.take (64 * full) ++ padded.take (64 * c)).length / 64 = full + c := by
    have : (m.take (64 * full)).length = 64 * full := by simp [hn, hfull]; omega
    simp only [List.length_append, this, List.length_take, hlen128]
    have hc2 : c ≤ 2 := by rw [hc]; split <;> omega
    rw [Nat.min_eq_left (by omega)]; omega
  unfold specSha256
  simp only [← hn]
  have hr : List.range' 0 (full + c) = List.range' 0 full ++ List.range' full c := by
    simpa using (List.range'_append (s := 0) (m := full) (n := c) (step := 1)).symm
  rw [hbytes, hlen, List.range_eq_range', hr, List.foldl_append]
  have hmt : (m.take (64 * full)).length = 64 * full := by simp [hn, hfull]; omega
  rw [foldl_congr_mem _ (blockStep m) (List.range' 0 full) specInitial (by
    intro i hi v
    simp only [List.mem_range'] at hi
    simp only [blockStep]; congr 1
    rw [List.drop_append, List.drop_take, List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega)]
  generalize (List.range' 0 full).foldl (blockStep m) specInitial = H
  have hdrop : List.drop (64 * full) (m.take (64 * full) ++ padded.take (64 * c)) = padded.take (64 * c) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hmt]), hmt, Nat.sub_self, List.drop_zero, List.nil_append]
  by_cases h56 : t.length < 56
  · have hc1 : c = 1 := by rw [hc]; simp [h56]
    rw [hc1] at hdrop ⊢
    simp only [List.range'_one, List.foldl_cons, List.foldl_nil, hdrop,
      specCompress_take64, digestOf, specFinal, show ¬ (56 ≤ t.length) by omega, ↓reduceIte, ← hpd]
    rw [Nat.mul_one, specCompress_take64]
  · have hc2 : c = 2 := by rw [hc]; simp [h56]
    rw [hc2] at hdrop ⊢
    have h2 : List.range' full 2 = [full, full + 1] := rfl
    rw [h2]; simp only [List.foldl_cons, List.foldl_nil]
    rw [show 64 * (full + 1) = 64 * full + 64 by ring, ← List.drop_drop, hdrop]
    simp only [List.take_take, specCompress_take64, digestOf, specFinal,
      show 56 ≤ t.length by omega, ↓reduceIte, ← hpd]
    rw [show 64 * 2 = 128 from rfl, show min 64 128 = 64 from rfl, specCompress_take64,
      List.take_of_length_le (by rw [hlen128])]

@[step]
theorem sha256_spec (bs : Slice U8) :
    checksum.sha256 bs ⦃ r =>
      if bs.val.length < 2 ^ 61 then ∃ d, r = some d ∧ octA d = E2E.sha256 (oct bs)
      else r = none ⦄ := by
  unfold checksum.sha256
  have hl : (oct bs).length = bs.val.length := by simp [oct]
  have hmax := slice_len_le_max bs
  have h6 : (6#i32).val < (System.Platform.numBits : Int) := by
    cases System.Platform.numBits_eq <;> simp [*]
  step as ⟨total64, htotal64⟩
  have hcm := U64.checked_mul_bv_spec total64 8#u64
  simp only [lift, bind_ok]
  cases hmul : U64.checked_mul total64 8#u64 with
  | none =>
    rw [hmul] at hcm
    have hge : ¬ bs.val.length < 2 ^ 61 := by
      have h64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      have h8 : (8#u64).val = 8 := rfl
      have hlen : bs.len.val = bs.val.length := by simp
      rw [h64, htotal64, hlen, h8] at hcm
      omega
    simp only [WP.spec_ok, hge, ↓reduceIte]
  | some bits =>
    rw [hmul] at hcm
    obtain ⟨hbound, hbits, _⟩ := hcm
    have hlt61 : bs.val.length < 2 ^ 61 := by
      have h64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      have h8 : (8#u64).val = 8 := rfl
      have hlen : bs.len.val = bs.val.length := by simp
      rw [h64, htotal64, hlen, h8] at hbound
      omega
    simp only [hlt61, ↓reduceIte]
    step as ⟨full, hfull, _⟩
    have hfv : full.val = bs.val.length / 64 := by
      rw [hfull, Nat.shiftRight_eq_div_pow]; simp
    step with sha256_loop_spec bs full hfv (full.val - 0) checksum.SHA256_INITIAL_WORDS 0#usize (by rfl) (by simp) as ⟨hs, hhs⟩
    rw [H0_eq] at hhs
    step as ⟨i1, hi1, _⟩
    have hi1v : i1.val = 64 * full.val := by
      rw [hi1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; ring
    have hle : i1.val ≤ bs.length := by simp; omega
    simp only [core.slice.Slice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get, hle, ↓reduceIte, bind_ok]
    step with sha256_finish_spec hs (bs.drop i1) bits as ⟨d, hd⟩
    refine ⟨d, rfl, ?_⟩
    rw [hd, specSha256_eq, specSha256_decomp, hhs, oct_drop, hi1v, hl, hfv]
    congr 2
    have h8 : (8#u64).val = 8 := rfl
    have hlen : bs.len.val = bs.val.length := by simp
    rw [hbits, htotal64, hlen, h8]
    have : 8 * bs.val.length < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mul_comm]

end UpWireE2eCore
