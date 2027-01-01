-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Sha256

/-!
# Canonical Data-ID derivation (`UPProtocol.Wires.E2E`)

Refines `CanonicalEndpoint`, `EncodedEndpoint`, `DataId`, and `DataIdTuple` (including
typed constructors `for_{publish,request,response,notification}`, `derive_{publish,request,response,notification}`,
and fail-closed wire-tag helpers) against `E2E.derivationTag`, `E2E.resourceDomain`,
`E2E.uriBytes`, `E2E.canonicalTuple`, `E2E.idPrefix`, and `readBE ((E2E.sha256 bs).take 4)`.

Each constructor returns `Ok` exactly when the spec returns `some`, with the same bytes. Each
`Err` names a cause that holds of the input (`EndpointCause`, `DomainCause`, `BuildCause`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E

namespace UpWireE2eCore

def absTupleKind : data_id.TupleKind → UMessageType
  | .Publish => .publish
  | .Request => .request
  | .Response => .response
  | .Notification => .notification

/-- Map an arbitrary `u8` wire message-kind tag to `UPProtocol.UMessageType` (fail-closed to `.unspecified`). -/
def absWireTag (tag : U8) : UMessageType :=
  match tag.val with
  | 1 => .publish
  | 2 => .request
  | 3 => .response
  | 4 => .notification
  | _ => .unspecified

@[step]
theorem tuple_kind_wire_tag_spec (k : data_id.TupleKind) :
    data_id.TupleKind.impl.wire_tag k ⦃ t =>
      t.bv = (match absTupleKind k with
        | .publish => 1 | .request => 2 | .response => 3 | .notification => 4 | .unspecified => 0 : Octet) ⦄ := by
  cases k <;> simp [data_id.TupleKind.impl.wire_tag, absTupleKind]

@[step]
theorem tuple_kind_from_wire_tag_spec (tag : U8) :
    data_id.TupleKind.impl.from_wire_tag tag ⦃ r =>
      match r with
      | some k => absTupleKind k = absWireTag tag
      | none => absWireTag tag = .unspecified ⦄ := by
  unfold data_id.TupleKind.impl.from_wire_tag
  split
  · simp [absTupleKind, absWireTag]; rfl
  · simp [absTupleKind, absWireTag]; rfl
  · simp [absTupleKind, absWireTag]; rfl
  · simp [absTupleKind, absWireTag]; rfl
  · rename_i h1 h2 h3 h4
    have h1' : tag.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr e)
    have h2' : tag.val ≠ 2 := fun e => h2 ((UScalar.eq_equiv _ _).mpr e)
    have h3' : tag.val ≠ 3 := fun e => h3 ((UScalar.eq_equiv _ _).mpr e)
    have h4' : tag.val ≠ 4 := fun e => h4 ((UScalar.eq_equiv _ _).mpr e)
    simp only [WP.spec_ok, absWireTag]

@[step]
theorem is_topic_resource_spec (n : U16) :
    data_id.DataIdTuple.impl.is_topic_resource n ⦃ b => b = decide (0x8000 ≤ n.val ∧ n.val < 0xffff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_topic_resource; split <;> simp_all

@[step]
theorem is_method_resource_spec (n : U16) :
    data_id.DataIdTuple.impl.is_method_resource n ⦃ b => b = decide (1 ≤ n.val ∧ n.val ≤ 0x7fff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_method_resource; split <;> simp_all

/-- Concrete topic and method ranges of `E2E.resourceDomain`. -/
def TopicRes (n : Nat) : Prop := 0x8000 ≤ n ∧ n < 0xffff
def MethodRes (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 0x7fff

/-- What each domain error says about the message kind and its resources. -/
def DomainCause (k : UMessageType) (src route : Nat) (sink : Option Nat) : data_id.DataIdError → Prop
  | .UnknownKind => k = .unspecified
  | .MissingSink => sink = none ∧ (k = .request ∨ k = .notification)
  | .UnexpectedSink => sink ≠ none ∧ (k = .publish ∨ k = .response)
  | .SourceResource =>
      ((k = .publish ∨ k = .notification) ∧ ¬ TopicRes src) ∨ (k = .response ∧ ¬ MethodRes src) ∨
        (k = .request ∧ src ≠ 0)
  | .RouteResource =>
      ((k = .publish ∨ k = .notification) ∧ ¬ TopicRes route) ∨
        ((k = .request ∨ k = .response) ∧ ¬ MethodRes route)
  | .SinkResource => ∃ d, sink = some d ∧ ((k = .notification ∧ d ≠ 0) ∨ (k = .request ∧ ¬ MethodRes d))
  | _ => False

theorem check_topic_route_spec (r : data_id.RouteResources) :
    data_id.check_topic_route r ⦃ o =>
      match o with
      | .Ok () => TopicRes r.source.val ∧ TopicRes r.route.val
      | .Err e => (e = .SourceResource ∧ ¬ TopicRes r.source.val) ∨ (e = .RouteResource ∧ ¬ TopicRes r.route.val) ⦄ := by
  unfold data_id.check_topic_route
  step as ⟨b, hb⟩
  split
  · step as ⟨b1, hb1⟩
    split <;> simp_all [TopicRes]
  · simp_all [TopicRes]

theorem check_kind_resources_spec (kind : data_id.TupleKind) (r : data_id.RouteResources)
    (sinkC : Option Canonical) (hs : sinkC.map Canonical.resource = r.sink.map UScalar.val) :
    data_id.check_kind_resources kind r ⦃ o =>
      match o with
      | .Ok () => resourceDomain (absTupleKind kind) r.source.val r.route.val sinkC = true
      | .Err e => resourceDomain (absTupleKind kind) r.source.val r.route.val sinkC = false ∧
          DomainCause (absTupleKind kind) r.source.val r.route.val (r.sink.map UScalar.val) e ⦄ := by
  unfold data_id.check_kind_resources
  obtain ⟨s, rt, sk⟩ := r
  dsimp only at hs ⊢
  rcases sk with _ | d <;> rcases sinkC with _ | dc <;> simp at hs
  · cases kind
    · simp only
      apply WP.spec_mono (check_topic_route_spec _)
      intro o ho
      rcases o with _ | e
      · simp_all [absTupleKind, resourceDomain, TopicRes]
      · rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          simp_all [absTupleKind, resourceDomain, TopicRes, DomainCause]
    · simp [absTupleKind, resourceDomain, DomainCause]
    · simp only
      step as ⟨b, hb⟩
      split
      · step as ⟨b1, hb1⟩
        split <;> simp_all [absTupleKind, resourceDomain, MethodRes, DomainCause]
      · simp_all [absTupleKind, resourceDomain, MethodRes, DomainCause]
    · simp [absTupleKind, resourceDomain, DomainCause]
  · cases kind
    · simp [absTupleKind, resourceDomain, DomainCause]
    · simp only
      split
      · rename_i h0
        rw [bne_true_val] at h0
        have h0' : s.val ≠ 0 := by simpa using h0
        simp [absTupleKind, resourceDomain, DomainCause, h0']
      · rename_i h0
        rw [bne_true_val, not_not] at h0
        have h0' : s.val = 0 := by simpa using h0
        step as ⟨b, hb⟩
        split
        · step as ⟨b1, hb1⟩
          split <;> simp_all [absTupleKind, resourceDomain, MethodRes, DomainCause]
        · simp_all [absTupleKind, resourceDomain, MethodRes, DomainCause]
    · simp [absTupleKind, resourceDomain, DomainCause]
    · simp only
      step with check_topic_route_spec as ⟨o, ho⟩
      rcases o with _ | e
      · simp only at ho ⊢
        obtain ⟨h1, h2⟩ := ho
        unfold TopicRes at h1 h2
        split
        · rename_i hd
          have hd' : d.val = 0 := by simp [hd]
          simp [absTupleKind, resourceDomain, h1, h2, hs, hd']
        · rename_i hd
          have hd' : d.val ≠ 0 := fun e => hd ((UScalar.eq_equiv _ _).mpr (by simpa using e))
          simp [absTupleKind, resourceDomain, h1, h2, hs, hd', DomainCause]
      · rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          simp_all [absTupleKind, resourceDomain, TopicRes, DomainCause]

theorem check_wire_resources_spec (tag : U8) (r : data_id.RouteResources)
    (sinkC : Option Canonical) (hs : sinkC.map Canonical.resource = r.sink.map UScalar.val) :
    data_id.DataIdTuple.impl.check_wire_resources tag r ⦃ o =>
      match o with
      | .Ok () => resourceDomain (absWireTag tag) r.source.val r.route.val sinkC = true
      | .Err e => resourceDomain (absWireTag tag) r.source.val r.route.val sinkC = false ∧
          DomainCause (absWireTag tag) r.source.val r.route.val (r.sink.map UScalar.val) e ⦄ := by
  unfold data_id.DataIdTuple.impl.check_wire_resources
  step with tuple_kind_from_wire_tag_spec tag as ⟨o, ho⟩
  rcases o with _ | k
  · simp only at ho; simp [ho, resourceDomain, DomainCause]
  · simp only at ho ⊢
    rw [← ho]
    exact check_kind_resources_spec k r sinkC hs

theorem is_all_ascii_loop_spec (bs : Slice U8) :
    ∀ (k : Nat) (i : Usize), bs.val.length - i.val = k →
      data_id.is_all_ascii_loop i bs ⦃ b => b = ((oct bs).drop i.val).all (fun x => decide (x.toNat < 128)) ⦄
  | 0, i, hk => by
    have hi : bs.val.length ≤ i.val := by omega
    rw [data_id.is_all_ascii_loop, loop.eq_1]
    simp [data_id.is_all_ascii_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct bs).length ≤ i.val by simpa [oct] using hi)]
  | k + 1, i, hk => by
    have hi : i.val < bs.val.length := by omega
    rw [data_id.is_all_ascii_loop, loop.eq_1]
    simp only [data_id.is_all_ascii_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    have hdrop : (oct bs).drop i.val = (bs.val[i.val]).bv :: (oct bs).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [oct] using hi)]; simp [oct]
    split
    · rename_i h
      have : ¬ (bs.val[i.val]).val < 128 := by scalar_tac
      simp [hdrop, this]
    · rename_i h
      have h' : (bs.val[i.val]).val < 128 := by scalar_tac
      have hn := usize_succ i bs.val.length hi (slice_len_le_max bs)
      have recStep := is_all_ascii_loop_spec bs k (core.num.Usize.saturating_add i 1#usize) (by omega)
      rw [hn] at recStep
      simp only [data_id.is_all_ascii_loop, data_id.is_all_ascii_loop.body, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        lift, bind_ok] at recStep
      simp only [lift, bind_ok]
      apply WP.spec_mono recStep
      intro y hy
      rw [hy, hdrop]; simp [h']

@[step]
theorem is_all_ascii_spec (bs : Slice U8) :
    data_id.is_all_ascii bs ⦃ b => b = (oct bs).all (fun x => decide (x.toNat < 128)) ⦄ := by
  simpa using is_all_ascii_loop_spec bs _ 0#usize rfl

/-! ### Canonical authority byte grammar (`UPProtocol.Wires.E2E.authority s = some s`) -/

def isLowerAsciiByte (b : Octet) : Bool := decide (97 ≤ b.toNat ∧ b.toNat ≤ 122)

def isAsciiDigitByte (b : Octet) : Bool := decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)

def isLowerHexByte (b : Octet) : Bool :=
  isAsciiDigitByte b || decide (97 ≤ b.toNat ∧ b.toNat ≤ 102)

def isHostOctet (b : Octet) : Bool :=
  isLowerAsciiByte b || isAsciiDigitByte b ||
    decide (b.toNat = 45 ∨ b.toNat = 46 ∨ b.toNat = 95 ∨ b.toNat = 126)

def isIpvFutureTailOctet (b : Octet) : Bool :=
  isHostOctet b ||
    decide (b.toNat = 33 ∨ b.toNat = 36 ∨ b.toNat = 38 ∨ b.toNat = 39 ∨
      b.toNat = 40 ∨ b.toNat = 41 ∨ b.toNat = 42 ∨ b.toNat = 43 ∨
      b.toNat = 44 ∨ b.toNat = 59 ∨ b.toNat = 61 ∨ b.toNat = 58)

def ipv6LoopSpec : Nat → Bytes → Bool
  | _, [] => true
  | gp, b :: bs =>
    if gp = 4 then decide (b.toNat = 58) && ipv6LoopSpec 0 bs
    else isLowerHexByte b && ipv6LoopSpec (gp + 1) bs

def CanonicalIpv6Bytes (inside : Bytes) : Bool :=
  decide (inside.length = 39) && ipv6LoopSpec 0 inside

def ipvFutureStepSpec (phase : Nat) (b : Octet) : Nat :=
  match phase with
  | 0 => if isLowerHexByte b then 1 else 4
  | 1 => if b.toNat = 46 then 2 else if isLowerHexByte b then 1 else 4
  | 2 | 3 => if isIpvFutureTailOctet b then 3 else 4
  | _ => 4

def CanonicalIpvFutureBytes (inside : Bytes) : Bool :=
  match inside with
  | b :: rest => decide (b.toNat = 118) && decide (rest.foldl ipvFutureStepSpec 0 = 3)
  | [] => false

/-- Exact canonical authority grammar on raw octets (`UPProtocol.Wires.E2E.authority s = some s`):
empty local authority, lowercase unreserved host, canonical expanded lowercase IPv6 literal,
or canonical lowercase IPvFuture literal. -/
def CanonicalAuthorityBytes (bs : Bytes) : Prop :=
  (if 2 ≤ bs.length ∧ bs[0]? = some 91#8 ∧ bs[bs.length - 1]? = some 93#8 then
     let inside := (bs.drop 1).take (bs.length - 2)
     CanonicalIpv6Bytes inside || CanonicalIpvFutureBytes inside
   else bs.all isHostOctet) = true

instance (bs : Bytes) : Decidable (CanonicalAuthorityBytes bs) := by
  unfold CanonicalAuthorityBytes; infer_instance

@[step]
theorem is_lower_ascii_spec (x : U8) :
    data_id.is_lower_ascii x ⦃ b => b = isLowerAsciiByte x.bv ⦄ := by
  unfold data_id.is_lower_ascii isLowerAsciiByte
  split <;> simp only [WP.spec_ok, UScalar.bv_toNat]
  · rename_i h
    apply decide_eq_decide.mpr
    constructor <;> intro h1 <;> scalar_tac
  · rename_i h
    symm; rw [decide_eq_false_iff_not]; scalar_tac

@[step]
theorem is_ascii_digit_spec (x : U8) :
    data_id.is_ascii_digit x ⦃ b => b = isAsciiDigitByte x.bv ⦄ := by
  unfold data_id.is_ascii_digit isAsciiDigitByte
  split <;> simp only [WP.spec_ok, UScalar.bv_toNat]
  · rename_i h
    apply decide_eq_decide.mpr
    constructor <;> intro h1 <;> scalar_tac
  · rename_i h
    symm; rw [decide_eq_false_iff_not]; scalar_tac

@[step]
theorem is_lower_hex_spec (x : U8) :
    data_id.is_lower_hex x ⦃ b => b = isLowerHexByte x.bv ⦄ := by
  unfold data_id.is_lower_hex isLowerHexByte
  step as ⟨d, hd⟩
  cases hd' : isAsciiDigitByte x.bv
  · rw [hd'] at hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    split <;> simp only [WP.spec_ok, UScalar.bv_toNat]
    · rename_i h
      apply decide_eq_decide.mpr
      constructor <;> intro h1 <;> scalar_tac
    · rename_i h
      symm; rw [decide_eq_false_iff_not]; scalar_tac
  · rw [hd'] at hd
    simp [hd]

@[step]
theorem is_host_char_spec (x : U8) :
    data_id.is_host_char x ⦃ b => b = isHostOctet x.bv ⦄ := by
  unfold data_id.is_host_char isHostOctet
  step as ⟨b0, hb0⟩
  cases h0 : isLowerAsciiByte x.bv
  · rw [h0] at hb0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    step as ⟨b1, hb1⟩
    cases h1 : isAsciiDigitByte x.bv
    · rw [h1] at hb1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      split <;> simp only [WP.spec_ok, UScalar.bv_toNat]
      · decide
      · decide
      · decide
      · decide
      · rename_i c45 c46 c95 c126
        symm; rw [decide_eq_false_iff_not]
        rintro (e | e | e | e)
        · exact c45 ((UScalar.eq_equiv _ _).mpr e)
        · exact c46 ((UScalar.eq_equiv _ _).mpr e)
        · exact c95 ((UScalar.eq_equiv _ _).mpr e)
        · exact c126 ((UScalar.eq_equiv _ _).mpr e)
    · rw [h1] at hb1; simp [hb1]
  · rw [h0] at hb0; simp [hb0]

@[step]
theorem is_ipv_future_tail_char_spec (x : U8) :
    data_id.is_ipv_future_tail_char x ⦃ b => b = isIpvFutureTailOctet x.bv ⦄ := by
  unfold data_id.is_ipv_future_tail_char isIpvFutureTailOctet
  step as ⟨b0, hb0⟩
  cases h0 : isHostOctet x.bv
  · rw [h0] at hb0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    split <;> simp only [WP.spec_ok, UScalar.bv_toNat]
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · rename_i c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      symm; rw [decide_eq_false_iff_not]
      rintro (e | e | e | e | e | e | e | e | e | e | e | e)
      · exact c1 ((UScalar.eq_equiv _ _).mpr e)
      · exact c2 ((UScalar.eq_equiv _ _).mpr e)
      · exact c3 ((UScalar.eq_equiv _ _).mpr e)
      · exact c4 ((UScalar.eq_equiv _ _).mpr e)
      · exact c5 ((UScalar.eq_equiv _ _).mpr e)
      · exact c6 ((UScalar.eq_equiv _ _).mpr e)
      · exact c7 ((UScalar.eq_equiv _ _).mpr e)
      · exact c8 ((UScalar.eq_equiv _ _).mpr e)
      · exact c9 ((UScalar.eq_equiv _ _).mpr e)
      · exact c10 ((UScalar.eq_equiv _ _).mpr e)
      · exact c11 ((UScalar.eq_equiv _ _).mpr e)
      · exact c12 ((UScalar.eq_equiv _ _).mpr e)
  · rw [h0] at hb0; simp [hb0]

@[step]
theorem slice_byte_spec (bs : Slice U8) (idx : Usize) :
    data_id.slice_byte bs idx ⦃ o => o = bs.val[idx.val]? ⦄ := by
  unfold data_id.slice_byte
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases bs.val[idx.val]? <;> simp

private theorem is_canonical_ipv6_loop_unfold (inside : Slice U8) (idx gp : Usize) :
    data_id.is_canonical_ipv6_loop idx inside gp = (do
      let cf ← data_id.is_canonical_ipv6_loop.body inside idx gp
      match cf with
      | ControlFlow.cont (i', g') => data_id.is_canonical_ipv6_loop i' inside g'
      | ControlFlow.done r => ok r) := by
  rw [data_id.is_canonical_ipv6_loop, loop.eq_1]
  congr 1; funext z; rcases z with ⟨i', g'⟩ | r <;> rfl

theorem is_canonical_ipv6_loop_spec (inside : Slice U8) :
    ∀ (k : Nat) (idx gp : Usize), inside.val.length - idx.val = k → gp.val ≤ 4 →
      data_id.is_canonical_ipv6_loop idx inside gp ⦃ b => b = ipv6LoopSpec gp.val ((oct inside).drop idx.val) ⦄
  | 0, idx, gp, hk, _ => by
    have hi : inside.val.length ≤ idx.val := by omega
    rw [is_canonical_ipv6_loop_unfold]
    simp [data_id.is_canonical_ipv6_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct inside).length ≤ idx.val by simpa [oct] using hi), ipv6LoopSpec]
  | k + 1, idx, gp, hk, hgp => by
    have hi : idx.val < inside.val.length := by omega
    have hdrop : (oct inside).drop idx.val = (inside.val[idx.val]).bv :: (oct inside).drop (idx.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [oct] using hi)]; simp [oct]
    rw [is_canonical_ipv6_loop_unfold, hdrop, ipv6LoopSpec]
    simp only [data_id.is_canonical_ipv6_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    have hn := usize_succ idx inside.val.length hi (slice_len_le_max inside)
    by_cases h4 : gp = 4#usize
    · simp only [h4, ↓reduceIte]
      by_cases hcol : (inside.val[idx.val] != 58#u8) = true
      · have hne : (inside.val[idx.val]).val ≠ 58 := (bne_true_val _ _).mp hcol
        simp [hcol, UScalar.bv_toNat, hne]
      · have heq : (inside.val[idx.val]).val = 58 := by
          have := (bne_true_val (inside.val[idx.val]) 58#u8).not.mp hcol
          exact Classical.not_not.mp this
        simp only [hcol, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, UScalar.bv_toNat, heq,
          decide_true, Bool.true_and]
        have recStep := is_canonical_ipv6_loop_spec inside k
          (core.num.Usize.saturating_add idx 1#usize) 0#usize (by omega) (by decide)
        rw [hn] at recStep
        exact recStep
    · have h4' : gp.val ≠ 4 := fun e => h4 ((UScalar.eq_equiv _ _).mpr e)
      simp only [h4, h4', ↓reduceIte]
      step as ⟨hb, hbv⟩
      cases hhex : isLowerHexByte (inside.val[idx.val]).bv
      · rw [hhex] at hbv
        simp [hbv]
      · rw [hhex] at hbv
        simp only [hbv, ↓reduceIte, lift, bind_ok, Bool.true_and]
        have hgp_succ : (core.num.Usize.saturating_add gp 1#usize).val = gp.val + 1 :=
          usize_succ gp 4 (by omega) (by have := usize_max_ge; omega)
        have recStep := is_canonical_ipv6_loop_spec inside k
          (core.num.Usize.saturating_add idx 1#usize)
          (core.num.Usize.saturating_add gp 1#usize) (by omega) (by omega)
        rw [hn, hgp_succ] at recStep
        exact recStep

@[step]
theorem is_canonical_ipv6_spec (inside : Slice U8) :
    data_id.is_canonical_ipv6 inside ⦃ b => b = CanonicalIpv6Bytes (oct inside) ⦄ := by
  unfold data_id.is_canonical_ipv6 CanonicalIpv6Bytes
  simp only [oct_len]
  split
  · rename_i hne
    have hne' : inside.val.length ≠ 39 := by
      have := (bne_true_val inside.len 39#usize).mp hne
      simpa using this
    simp [hne']
  · rename_i hne
    have heq : inside.val.length = 39 := by
      have := (bne_true_val inside.len 39#usize).not.mp hne
      simpa using Classical.not_not.mp this
    simp only [heq, decide_true, Bool.true_and]
    simpa using is_canonical_ipv6_loop_spec inside inside.val.length 0#usize 0#usize (by simp) (by decide)

@[step]
theorem step_ipv_future_phase_spec (phase octet : U8) :
    data_id.step_ipv_future_phase phase octet ⦃ p => p.val = ipvFutureStepSpec phase.val octet.bv ⦄ := by
  unfold data_id.step_ipv_future_phase ipvFutureStepSpec
  split
  · have hv : (UScalar.mk (ty := UScalarTy.U8) 0#8).val = 0 := rfl
    rw [hv]; step as ⟨b, hb⟩; cases h : isLowerHexByte octet.bv <;> simp [hb, h]
  · have hv : (UScalar.mk (ty := UScalarTy.U8) 1#8).val = 1 := rfl
    rw [hv]
    split
    · rename_i hdot
      have hdot' : octet.bv.toNat = 46 := by simp [hdot]
      simp [hdot']
    · rename_i hdot
      have hdot' : octet.val ≠ 46 := fun e => hdot ((UScalar.eq_equiv _ _).mpr e)
      step as ⟨b, hb⟩
      cases h : isLowerHexByte octet.bv <;> simp [hdot', hb, h]
  · have hv : (UScalar.mk (ty := UScalarTy.U8) 2#8).val = 2 := rfl
    rw [hv]; step as ⟨b, hb⟩; cases h : isIpvFutureTailOctet octet.bv <;> simp [hb, h]
  · have hv : (UScalar.mk (ty := UScalarTy.U8) 3#8).val = 3 := rfl
    rw [hv]; step as ⟨b, hb⟩; cases h : isIpvFutureTailOctet octet.bv <;> simp [hb, h]
  · rename_i c0 c1 c2 c3
    simp only [WP.spec_ok]
    match hp : phase.val with
    | 0 => exact absurd ((UScalar.eq_equiv phase (UScalar.mk (ty := UScalarTy.U8) 0#8)).mpr hp) c0
    | 1 => exact absurd ((UScalar.eq_equiv phase (UScalar.mk (ty := UScalarTy.U8) 1#8)).mpr hp) c1
    | 2 => exact absurd ((UScalar.eq_equiv phase (UScalar.mk (ty := UScalarTy.U8) 2#8)).mpr hp) c2
    | 3 => exact absurd ((UScalar.eq_equiv phase (UScalar.mk (ty := UScalarTy.U8) 3#8)).mpr hp) c3
    | _ + 4 => rfl

private theorem is_canonical_ipv_future_loop_unfold (inside : Slice U8) (idx : Usize) (phase : U8) :
    data_id.is_canonical_ipv_future_loop idx inside phase = (do
      let cf ← data_id.is_canonical_ipv_future_loop.body inside idx phase
      match cf with
      | ControlFlow.cont (i', p') => data_id.is_canonical_ipv_future_loop i' inside p'
      | ControlFlow.done r => ok r) := by
  rw [data_id.is_canonical_ipv_future_loop, loop.eq_1]
  congr 1; funext z; rcases z with ⟨i', p'⟩ | r <;> rfl

theorem is_canonical_ipv_future_loop_spec (inside : Slice U8) :
    ∀ (k : Nat) (idx : Usize) (phase : U8), inside.val.length - idx.val = k →
      data_id.is_canonical_ipv_future_loop idx inside phase ⦃ p =>
        p.val = ((oct inside).drop idx.val).foldl ipvFutureStepSpec phase.val ⦄
  | 0, idx, phase, hk => by
    have hi : inside.val.length ≤ idx.val := by omega
    rw [is_canonical_ipv_future_loop_unfold]
    simp [data_id.is_canonical_ipv_future_loop.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct inside).length ≤ idx.val by simpa [oct] using hi)]
  | k + 1, idx, phase, hk => by
    have hi : idx.val < inside.val.length := by omega
    have hdrop : (oct inside).drop idx.val = (inside.val[idx.val]).bv :: (oct inside).drop (idx.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [oct] using hi)]; simp [oct]
    rw [is_canonical_ipv_future_loop_unfold, hdrop, List.foldl_cons]
    simp only [data_id.is_canonical_ipv_future_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    step as ⟨p1, hp1⟩
    simp only [lift, bind_ok]
    have hn := usize_succ idx inside.val.length hi (slice_len_le_max inside)
    have recStep := is_canonical_ipv_future_loop_spec inside k
      (core.num.Usize.saturating_add idx 1#usize) p1 (by omega)
    rw [hn, hp1] at recStep
    exact recStep

@[step]
theorem is_canonical_ipv_future_spec (inside : Slice U8) :
    data_id.is_canonical_ipv_future inside ⦃ b => b = CanonicalIpvFutureBytes (oct inside) ⦄ := by
  unfold data_id.is_canonical_ipv_future CanonicalIpvFutureBytes
  step as ⟨o, ho⟩
  rcases hlist : inside.val with _ | ⟨hd, tl⟩
  · simp [ho, hlist, oct]
  · have ho' : o = some hd := by simpa [hlist] using ho
    rw [ho']
    simp only [oct, hlist, List.map_cons]
    split
    · have h118 : (UScalar.mk (ty := UScalarTy.U8) 118#8).bv.toNat = 118 := rfl
      simp only [h118, decide_true, Bool.true_and]
      have hloop := is_canonical_ipv_future_loop_spec inside (inside.val.length - 1) 1#usize 0#u8 rfl
      simp only [oct, hlist, List.map_cons] at hloop
      have hdrop1 : List.drop (1#usize).val (UScalar.bv (UScalar.mk (ty := UScalarTy.U8) 118#8) :: List.map UScalar.bv tl) =
          List.map UScalar.bv tl := rfl
      rw [hdrop1] at hloop
      step with hloop as ⟨p, hp⟩
      simp only [UScalar.eq_equiv, hp]
      rfl
    · rename_i hne
      have hv' : hd.bv.toNat ≠ 118 := fun e => hne ((UScalar.eq_equiv hd (UScalar.mk 118#8)).mpr e)
      simp only [WP.spec_ok, decide_eq_false_iff_not.mpr hv', Bool.false_and]

private theorem is_canonical_authority_loop0_unfold (bs : Slice U8) (i : Usize) :
    data_id.is_canonical_authority_loop0 i bs = (do
      let cf ← data_id.is_canonical_authority_loop0.body bs i
      match cf with
      | ControlFlow.cont i' => data_id.is_canonical_authority_loop0 i' bs
      | ControlFlow.done r => ok r) := by
  rw [data_id.is_canonical_authority_loop0, loop.eq_1]
  congr 1; funext z; rcases z with i' | r <;> rfl

theorem is_canonical_authority_loop0_spec (bs : Slice U8) :
    ∀ (k : Nat) (i : Usize), bs.val.length - i.val = k →
      data_id.is_canonical_authority_loop0 i bs ⦃ b => b = ((oct bs).drop i.val).all isHostOctet ⦄
  | 0, i, hk => by
    have hi : bs.val.length ≤ i.val := by omega
    rw [is_canonical_authority_loop0_unfold]
    simp [data_id.is_canonical_authority_loop0.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct bs).length ≤ i.val by simpa [oct] using hi)]
  | k + 1, i, hk => by
    have hi : i.val < bs.val.length := by omega
    have hdrop : (oct bs).drop i.val = (bs.val[i.val]).bv :: (oct bs).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [oct] using hi)]; simp [oct]
    rw [is_canonical_authority_loop0_unfold, hdrop, List.all_cons]
    simp only [data_id.is_canonical_authority_loop0.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    step as ⟨hb, hbv⟩
    cases hok : isHostOctet (bs.val[i.val]).bv
    · rw [hok] at hbv; simp [hbv]
    · rw [hok] at hbv
      simp only [hbv, ↓reduceIte, lift, bind_ok, Bool.true_and]
      have hn := usize_succ i bs.val.length hi (slice_len_le_max bs)
      have recStep := is_canonical_authority_loop0_spec bs k (core.num.Usize.saturating_add i 1#usize) (by omega)
      rw [hn] at recStep
      exact recStep

private theorem is_canonical_authority_loop1_unfold (bs : Slice U8) (i : Usize) :
    data_id.is_canonical_authority_loop1 i bs = (do
      let cf ← data_id.is_canonical_authority_loop1.body bs i
      match cf with
      | ControlFlow.cont i' => data_id.is_canonical_authority_loop1 i' bs
      | ControlFlow.done r => ok r) := by
  rw [data_id.is_canonical_authority_loop1, loop.eq_1]
  congr 1; funext z; rcases z with i' | r <;> rfl

theorem is_canonical_authority_loop1_spec (bs : Slice U8) :
    ∀ (k : Nat) (i : Usize), bs.val.length - i.val = k →
      data_id.is_canonical_authority_loop1 i bs ⦃ b => b = ((oct bs).drop i.val).all isHostOctet ⦄
  | 0, i, hk => by
    have hi : bs.val.length ≤ i.val := by omega
    rw [is_canonical_authority_loop1_unfold]
    simp [data_id.is_canonical_authority_loop1.body, core.slice.Slice.get, List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct bs).length ≤ i.val by simpa [oct] using hi)]
  | k + 1, i, hk => by
    have hi : i.val < bs.val.length := by omega
    have hdrop : (oct bs).drop i.val = (bs.val[i.val]).bv :: (oct bs).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [oct] using hi)]; simp [oct]
    rw [is_canonical_authority_loop1_unfold, hdrop, List.all_cons]
    simp only [data_id.is_canonical_authority_loop1.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    step as ⟨hb, hbv⟩
    cases hok : isHostOctet (bs.val[i.val]).bv
    · rw [hok] at hbv; simp [hbv]
    · rw [hok] at hbv
      simp only [hbv, ↓reduceIte, lift, bind_ok, Bool.true_and]
      have hn := usize_succ i bs.val.length hi (slice_len_le_max bs)
      have recStep := is_canonical_authority_loop1_spec bs k (core.num.Usize.saturating_add i 1#usize) (by omega)
      rw [hn] at recStep
      exact recStep

@[step]
theorem is_canonical_authority_spec (bs : Slice U8) :
    data_id.is_canonical_authority bs ⦃ b => b = decide (CanonicalAuthorityBytes (oct bs)) ⦄ := by
  unfold data_id.is_canonical_authority CanonicalAuthorityBytes
  have hlen : (oct bs).length = bs.val.length := oct_len bs
  by_cases hge : bs.len ≥ 2#usize
  · have hge' : 2 ≤ bs.val.length := by scalar_tac
    simp only [hge, ↓reduceIte, lift, bind_ok]
    have hlast : (core.num.Usize.saturating_sub bs.len 1#usize).val = bs.val.length - 1 := by
      change (UScalar.saturating_sub bs.len 1#usize).val = _
      rw [sat_sub_val]; simp
    step as ⟨o0, ho0⟩
    step as ⟨o1, ho1⟩
    rw [hlast] at ho1
    have h0some : o0 = some (bs.val[0]'(by omega)) := by
      rw [ho0, List.getElem?_eq_getElem (by omega)]
    have h1some : o1 = some (bs.val[bs.val.length - 1]'(by omega)) := by
      rw [ho1, List.getElem?_eq_getElem (by omega)]
    have hoct0 : (oct bs)[0]? = some (bs.val[0]'(by omega)).bv := by
      simp only [oct, List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < bs.val.length), Option.map_some]
    have hoct1 : (oct bs)[bs.val.length - 1]? = some (bs.val[bs.val.length - 1]'(by omega)).bv := by
      simp only [oct, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : bs.val.length - 1 < bs.val.length), Option.map_some]
    rw [h0some, h1some]
    simp only
    have hnot_br : ¬ (bs.val[0]'(by omega) = UScalar.mk (ty := UScalarTy.U8) 91#8 ∧
        bs.val[bs.val.length - 1]'(by omega) = UScalar.mk (ty := UScalarTy.U8) 93#8) →
        ¬ (2 ≤ (oct bs).length ∧ (oct bs)[0]? = some 91#8 ∧
          (oct bs)[(oct bs).length - 1]? = some 93#8) := by
      intro hbr
      rw [hlen, hoct0, hoct1]
      rintro ⟨_, e0, e1⟩
      simp only [Option.some.injEq] at e0 e1
      exact hbr ⟨(UScalar.eq_equiv _ _).mpr (congrArg BitVec.toNat e0),
        (UScalar.eq_equiv _ _).mpr (congrArg BitVec.toNat e1)⟩
    split
    · rename_i hb0
      split
      · rename_i hb1
        have hcond : 2 ≤ (oct bs).length ∧ (oct bs)[0]? = some 91#8 ∧
            (oct bs)[(oct bs).length - 1]? = some 93#8 := by
          rw [hlen, hoct0, hoct1, hb0, hb1]; exact ⟨hge', rfl, rfl⟩
        simp only [bind_ok, ↓reduceIte, hcond, and_self, core.slice.Slice.get,
          core.slice.index.SliceIndexRangeUsizeSlice.get]
        have hrange : (1#usize : Usize) ≤ core.num.Usize.saturating_sub bs.len 1#usize ∧
            (core.num.Usize.saturating_sub bs.len 1#usize).val ≤ bs.length := by
          constructor
          · change (1 : Nat) ≤ (core.num.Usize.saturating_sub bs.len 1#usize).val; omega
          · change (core.num.Usize.saturating_sub bs.len 1#usize).val ≤ bs.val.length; omega
        simp only [hrange, and_self, ↓reduceIte, bind_ok]
        have hsub : oct (Slice.from (bs.val.slice 1 (core.num.Usize.saturating_sub bs.len 1#usize).val)
            (by have := bs.property; simp only [List.slice, List.length_take, List.length_drop]; omega)) =
            ((oct bs).drop 1).take ((oct bs).length - 2) := by
          simp only [oct, Slice.from_val, List.slice, List.map_take, List.map_drop, hlast, List.length_map]
          rw [show bs.val.length - 1 - 1 = bs.val.length - 2 by omega]
        step as ⟨b6, hb6⟩
        rw [hsub] at hb6
        cases hc6 : CanonicalIpv6Bytes (((oct bs).drop 1).take ((oct bs).length - 2))
        · rw [hc6] at hb6
          simp only [hb6, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          step as ⟨bf, hbf⟩
          rw [hsub] at hbf
          simp [hbf]
        · rw [hc6] at hb6
          simp [hb6]
      · rename_i h1ne
        have hcond := hnot_br (fun h => h1ne h.2)
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hcond, Bool.decide_eq_true]
        simpa using is_canonical_authority_loop0_spec bs bs.val.length 0#usize (by simp)
    · rename_i h0ne
      have hcond := hnot_br (fun h => h0ne h.1)
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hcond, Bool.decide_eq_true]
      simpa using is_canonical_authority_loop0_spec bs bs.val.length 0#usize (by simp)
  · have hlt : ¬ (2 ≤ (oct bs).length ∧ (oct bs)[0]? = some 91#8 ∧
        (oct bs)[(oct bs).length - 1]? = some 93#8) := by
      rw [hlen]; rintro ⟨h2, _⟩; exact hge (by scalar_tac)
    simp only [hge, ↓reduceIte, hlt, Bool.decide_eq_true]
    simpa using is_canonical_authority_loop1_spec bs bs.val.length 0#usize (by simp)

/-- Relation between a Rust `CanonicalEndpoint` and `UPProtocol.Wires.E2E.Canonical`.
Applies to every input whose authority octets are valid UTF-8. `encode_bytes_spec` needs no such
premise, so other inputs are covered there: they are refused as non-ASCII. -/
def CanonOf (c : data_id.CanonicalEndpoint) (u : Canonical) : Prop :=
  u.authority.toUTF8.data.toList.map UInt8.toBitVec = oct c.authority ∧
    u.typeId = c.type_id.val ∧ u.instanceId = c.instance_id.val ∧
    u.major = c.major_version.val ∧ u.resource = c.resource_id.val

def OptCanonOf : Option data_id.CanonicalEndpoint → Option Canonical → Prop
  | none, none => (0 : Nat) = 0
  | some c, some u => CanonOf c u
  | _, _ => False

/-- Abstract an `EncodedEndpoint` to its wire `Bytes`. -/
def absEncoded (x : data_id.EncodedEndpoint) : Bytes :=
  x.authority_octet_len.bv :: (oct x.authority_slice ++ octA x.encoded_fields)

/-- Abstract a `DataIdTuple` to its canonical derivation `Bytes`. -/
def absTuple (t : data_id.DataIdTuple) : Bytes :=
  derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint ++ octA t.route_wire_octets ++
    (match t.sink_endpoint with
     | none => [0]
     | some u => 1 :: absEncoded u)

/-- Encoded-endpoint representation invariant enforced by `CanonicalEndpoint::encode_bytes`. -/
def EncodedWF (x : data_id.EncodedEndpoint) : Prop :=
  x.authority_slice.val.length ≤ 128 ∧ x.authority_octet_len.val = x.authority_slice.val.length

/-- Well-formedness invariant on a `DataIdTuple` (enforced across the Rust module boundary by
private fields and validated constructors). -/
def TupleWF (t : data_id.DataIdTuple) : Prop :=
  EncodedWF t.source_endpoint ∧ ∀ u, t.sink_endpoint = some u → EncodedWF u

@[step]
theorem encoded_endpoint_authority_len_spec (x : data_id.EncodedEndpoint) :
    data_id.EncodedEndpoint.impl.authority_len x ⦃ n => n = x.authority_octet_len ⦄ := by
  simp [data_id.EncodedEndpoint.impl.authority_len]

@[step]
theorem encoded_endpoint_authority_bytes_spec (x : data_id.EncodedEndpoint) :
    data_id.EncodedEndpoint.impl.authority_bytes x ⦃ s => s = x.authority_slice ⦄ := by
  simp [data_id.EncodedEndpoint.impl.authority_bytes]

@[step]
theorem encoded_endpoint_field_octets_spec (x : data_id.EncodedEndpoint) :
    data_id.EncodedEndpoint.impl.field_octets x ⦃ f => f = x.encoded_fields ⦄ := by
  simp [data_id.EncodedEndpoint.impl.field_octets]

@[step]
theorem data_id_tuple_kind_tag_spec (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.kind_tag t ⦃ k => k = t.kind_wire_tag ⦄ := by
  simp [data_id.DataIdTuple.impl.kind_tag]

@[step]
theorem data_id_tuple_sender_spec (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.sender t ⦃ s => s = t.source_endpoint ⦄ := by
  simp [data_id.DataIdTuple.impl.sender]

@[step]
theorem data_id_tuple_route_octets_spec (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.route_octets t ⦃ r => r = t.route_wire_octets ⦄ := by
  simp [data_id.DataIdTuple.impl.route_octets]

@[step]
theorem data_id_tuple_sink_spec (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.sink t ⦃ s => s = t.sink_endpoint ⦄ := by
  simp [data_id.DataIdTuple.impl.sink]

/-- What each endpoint error says about the endpoint. -/
def EndpointCause (c : data_id.CanonicalEndpoint) : data_id.EndpointError → Prop
  | .AuthorityTooLong => 128 < c.authority.val.length
  | .AuthorityNotAscii => (oct c.authority).all (fun b => decide (b.toNat < 128)) = false
  | .InvalidAuthority => ¬ CanonicalAuthorityBytes (oct c.authority)
  | .ReservedType => c.type_id.val = 0xffff
  | .ReservedInstance => c.instance_id.val = 0 ∨ c.instance_id.val = 0xffff
  | .ReservedMajorVersion => c.major_version.val = 0xff
  | .ReservedResource => c.resource_id.val = 0xffff

/-- The rule of `E2E.uriBytes` plus canonical authority syntax, stated on the raw octets. -/
def EndpointOK (c : data_id.CanonicalEndpoint) : Prop :=
  (oct c.authority).length ≤ 128 ∧ (oct c.authority).all (fun b => decide (b.toNat < 128)) ∧
    CanonicalAuthorityBytes (oct c.authority) ∧
    c.type_id.val < 0xffff ∧ 1 ≤ c.instance_id.val ∧ c.instance_id.val < 0xffff ∧
    c.major_version.val < 0xff ∧ c.resource_id.val < 0xffff

/-- The bytes of `E2E.uriBytes`, stated on the raw octets. -/
def endpointBytes (c : data_id.CanonicalEndpoint) : Bytes :=
  writeBE 1 (oct c.authority).length ++ oct c.authority ++ writeBE 2 c.type_id.val ++
    writeBE 2 c.instance_id.val ++ writeBE 1 c.major_version.val ++ writeBE 2 c.resource_id.val

theorem endpointCause_not_ok {c : data_id.CanonicalEndpoint} {e : data_id.EndpointError}
    (h : EndpointCause c e) : ¬ EndpointOK c := by
  rintro ⟨h1, h2, hauth, h3, h4, h5, h6, h7⟩
  rw [oct_len] at h1
  cases e <;> simp only [EndpointCause] at h <;> first | omega | simp_all

instance (c : data_id.CanonicalEndpoint) : Decidable (EndpointOK c) := by
  unfold EndpointOK; infer_instance

theorem uriBytes_of_ok (c : data_id.CanonicalEndpoint) (u : Canonical) (h : CanonOf c u)
    (hok : EndpointOK c) : uriBytes u = some (endpointBytes c) := by
  obtain ⟨ha, ht, hi, hm, hr⟩ := h
  obtain ⟨h1, h2, _, h3, h4, h5, h6, h7⟩ := hok
  unfold uriBytes endpointBytes
  simp only [ha, ht, hi, hm, hr]
  rw [ite_eq_left ⟨h1, h2, h3, h4, h5, h6, h7⟩]

theorem uriBytes_none_of_cause (c : data_id.CanonicalEndpoint) (u : Canonical) (h : CanonOf c u)
    {e : data_id.EndpointError} (hc : EndpointCause c e)
    (hauth : CanonicalAuthorityBytes (oct c.authority)) : uriBytes u = none := by
  obtain ⟨ha, ht, hi, hm, hr⟩ := h
  unfold uriBytes
  simp only [ha, ht, hi, hm, hr]
  rw [ite_eq_right]
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact endpointCause_not_ok hc ⟨h1, h2, hauth, h3, h4, h5, h6, h7⟩

/-- Unconditional: `Ok` iff every rule holds (including canonical authority grammar), with the
canonical bytes, and `Err` names a rule that fails. No premise on the authority octets is needed. -/
theorem encode_bytes_spec (c : data_id.CanonicalEndpoint) :
    data_id.CanonicalEndpoint.impl.encode_bytes c ⦃ r =>
      match r with
      | .Ok x => EndpointOK c ∧ absEncoded x = endpointBytes c ∧ EncodedWF x
      | .Err e => EndpointCause c e ⦄ := by
  unfold data_id.CanonicalEndpoint.impl.encode_bytes
  have hmax : data_id.MAX_AUTHORITY_OCTETS.val = 128 := by simp [data_id.MAX_AUTHORITY_OCTETS]
  have hv : ∀ {ty : UScalarTy} (x y : UScalar ty), x ≠ y → x.val ≠ y.val :=
    fun x y h e => h ((UScalar.eq_equiv x y).mpr e)
  simp only
  split
  · simp only [WP.spec_ok, EndpointCause]; scalar_tac
  rename_i c1
  have c1' : c.authority.val.length ≤ 128 := by scalar_tac
  step with is_all_ascii_spec as ⟨b, hb⟩
  split
  swap
  · rename_i h; simp only [WP.spec_ok, EndpointCause]; rw [← hb]; simpa using h
  rename_i h2
  rw [h2] at hb
  step with is_canonical_authority_spec as ⟨b1, hb1⟩
  split
  swap
  · rename_i h; simp only [WP.spec_ok, EndpointCause]; rw [hb1] at h; exact of_decide_eq_false (by simpa using h)
  rename_i hauth_b
  rw [hauth_b] at hb1
  have hauth : CanonicalAuthorityBytes (oct c.authority) := of_decide_eq_true hb1.symm
  split
  · rename_i h; simp [EndpointCause, h]
  rename_i h3
  have h3 := hv _ _ h3
  split
  · rename_i h; simp [EndpointCause, h]
  rename_i h4
  have h4 := hv _ _ h4
  split
  · rename_i h; simp [EndpointCause, h]
  rename_i h5
  have h5 := hv _ _ h5
  split
  · rename_i h; simp [EndpointCause, h]
  rename_i h6
  have h6 := hv _ _ h6
  split
  · rename_i h; simp [EndpointCause, h]
  rename_i h7
  have h7 := hv _ _ h7
  simp at h3 h4 h5 h6 h7
  have b3 := c.type_id.hBounds
  have b5 := c.instance_id.hBounds
  have b6 := c.major_version.hBounds
  have b7 := c.resource_id.hBounds
  simp at b3 b5 b6 b7
  step*
  have hlen_c : c.authority.len.val = c.authority.val.length := by simp
  have hlen_u8 : i4.val = c.authority.val.length := by
    rw [i4_post, i3_post, hlen_c]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨by rw [oct_len]; exact c1', hb.symm, hauth, by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
  · simp only [absEncoded, endpointBytes, octA, Array.make, Array.from_val, List.map_cons, List.map_nil]
    subst_vars
    simp only [get_bv_of a _ a_post, get_bv_of a1 _ a1_post, get_bv_of a2 _ a2_post]
    have hbv : i4.bv = BitVec.ofNat 8 (oct c.authority).length := by
      apply BitVec.eq_of_toNat_eq
      rw [UScalar.bv_toNat, hlen_u8, oct_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [writeBE_1, writeBE_2, hbv]
  · exact ⟨c1', hlen_u8⟩

theorem rd_route_lt (k : UMessageType) (s r : Nat) (sink : Option Canonical)
    (h : resourceDomain k s r sink = true) : r < 0xffff := by
  cases k <;> rcases sink with _ | _ <;> simp [resourceDomain] at h <;> omega

/-- What each constructor error says about its inputs. -/
def BuildCause (k : UMessageType) (src : data_id.CanonicalEndpoint) (route : Nat)
    (sink : Option data_id.CanonicalEndpoint) (e : data_id.DataIdError) : Prop :=
  match e with
  | .Source x => EndpointCause src x
  | .Sink x => ∃ c, sink = some c ∧ EndpointCause c x
  | e => DomainCause k src.resource_id.val route (sink.map fun c => c.resource_id.val) e

theorem domainCause_build {k : UMessageType} {src : data_id.CanonicalEndpoint} {route : Nat}
    {sink : Option data_id.CanonicalEndpoint} {e : data_id.DataIdError}
    (h : DomainCause k src.resource_id.val route (sink.map fun c => c.resource_id.val) e) :
    BuildCause k src route sink e := by
  cases e <;> first | exact h | exact h.elim

/-- Both source and optional sink authorities satisfy the canonical authority grammar. -/
def AuthValid (src : data_id.CanonicalEndpoint) (sink : Option data_id.CanonicalEndpoint) : Prop :=
  CanonicalAuthorityBytes (oct src.authority) ∧
    ∀ sk, sink = some sk → CanonicalAuthorityBytes (oct sk.authority)

theorem data_id_tuple_build_inner_spec (kind : data_id.TupleKind) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.build_inner kind src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple (absTupleKind kind) srcU route.val sinkU = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src sink
      | .Err e => BuildCause (absTupleKind kind) src route.val sink e ∧
          (AuthValid src sink → canonicalTuple (absTupleKind kind) srcU route.val sinkU = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.build_inner
  have hsr : srcU.resource = src.resource_id.val := hs.2.2.2.2
  rcases sink with _ | c
  · have hsk : sinkU = none := by rcases sinkU with _ | _ <;> simp_all [OptCanonOf]
    subst hsk
    simp only [bind_ok, Std.uncurry]
    step with check_kind_resources_spec kind { source := src.resource_id, route := route, sink := none } none rfl as ⟨r, hr⟩
    rcases r with _ | e
    · simp only [← hsr] at hr
      simp only
      step with encode_bytes_spec src as ⟨o, ho⟩
      rcases o with ub | e
      · obtain ⟨h1, h2, h3⟩ := ho
        have hsu := uriBytes_of_ok src srcU hs h1
        rw [← h2] at hsu
        simp only
        step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
        step with encode_u16_big_endian_spec as ⟨a, ha⟩
        refine ⟨?_, ⟨h3, by simp⟩, h1.2.2.1, by simp⟩
        simp only [canonicalTuple, hr, guard, ↓reduceIte, hsu]
        simp [absTuple, octA, ha, htg, absTupleKind]
        cases kind <;> simp [Function.comp_def, mk8]
      · simp only [WP.spec_ok]
        exact ⟨ho, fun ⟨hauth, _⟩ => by simp [canonicalTuple, hr, uriBytes_none_of_cause src srcU hs ho hauth]⟩
    · obtain ⟨h1, h2⟩ := hr
      simp only [← hsr] at h1
      simp only [WP.spec_ok]
      exact ⟨domainCause_build h2, fun _ => by simp [canonicalTuple, h1]⟩
  · rcases sinkU with _ | u
    · simp [OptCanonOf] at hk
    have hcu : CanonOf c u := hk
    simp only [bind_ok, Std.uncurry]
    step with check_kind_resources_spec kind { source := src.resource_id, route := route, sink := some c.resource_id }
      (some u) (by simp [hcu.2.2.2.2]) as ⟨r, hr⟩
    rcases r with _ | e
    · simp only [← hsr] at hr
      simp only
      step with encode_bytes_spec src as ⟨o, ho⟩
      rcases o with ub | e
      · obtain ⟨h1, h2, h3⟩ := ho
        have hsu := uriBytes_of_ok src srcU hs h1
        rw [← h2] at hsu
        simp only
        step with encode_bytes_spec c as ⟨o2, ho2⟩
        rcases o2 with ub2 | e
        · obtain ⟨k1, k2, k3⟩ := ho2
          have hku := uriBytes_of_ok c u hcu k1
          rw [← k2] at hku
          simp only
          step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
          step with encode_u16_big_endian_spec as ⟨a, ha⟩
          refine ⟨?_, ⟨h3, by simpa using k3⟩, h1.2.2.1, fun sk hsk => by cases hsk; exact k1.2.2.1⟩
          simp only [canonicalTuple, hr, guard, ↓reduceIte, hsu, hku]
          simp [absTuple, octA, ha, htg, absTupleKind]
          cases kind <;> simp [Function.comp_def, mk8]
        · simp only [WP.spec_ok]
          exact ⟨⟨c, rfl, ho2⟩, fun ⟨_, hcauth⟩ => by
            simp [canonicalTuple, hr, hsu, uriBytes_none_of_cause c u hcu ho2 (hcauth c rfl)]⟩
      · simp only [WP.spec_ok]
        exact ⟨ho, fun ⟨hauth, _⟩ => by simp [canonicalTuple, hr, uriBytes_none_of_cause src srcU hs ho hauth]⟩
    · obtain ⟨h1, h2⟩ := hr
      simp only [← hsr] at h1
      simp only [WP.spec_ok]
      exact ⟨domainCause_build h2, fun _ => by simp [canonicalTuple, h1]⟩

theorem data_id_tuple_for_publish_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_publish src route ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .publish srcU route.val none = some (absTuple t) ∧ TupleWF t ∧ AuthValid src none
      | .Err e => BuildCause .publish src route.val none e ∧
          (AuthValid src none → canonicalTuple .publish srcU route.val none = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_publish
  exact data_id_tuple_build_inner_spec .Publish src route none srcU none hs rfl

theorem data_id_tuple_for_request_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_request src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .request srcU route.val (some sinkU) = some (absTuple t) ∧ TupleWF t ∧ AuthValid src (some sink)
      | .Err e => BuildCause .request src route.val (some sink) e ∧
          (AuthValid src (some sink) → canonicalTuple .request srcU route.val (some sinkU) = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_request
  exact data_id_tuple_build_inner_spec .Request src route (some sink) srcU (some sinkU) hs hk

theorem data_id_tuple_for_response_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_response src route ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .response srcU route.val none = some (absTuple t) ∧ TupleWF t ∧ AuthValid src none
      | .Err e => BuildCause .response src route.val none e ∧
          (AuthValid src none → canonicalTuple .response srcU route.val none = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_response
  exact data_id_tuple_build_inner_spec .Response src route none srcU none hs rfl

theorem data_id_tuple_for_notification_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_notification src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .notification srcU route.val (some sinkU) = some (absTuple t) ∧ TupleWF t ∧ AuthValid src (some sink)
      | .Err e => BuildCause .notification src route.val (some sink) e ∧
          (AuthValid src (some sink) → canonicalTuple .notification srcU route.val (some sinkU) = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_notification
  exact data_id_tuple_build_inner_spec .Notification src route (some sink) srcU (some sinkU) hs hk

theorem data_id_tuple_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.from_wire_tag tag src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple (absWireTag tag) srcU route.val sinkU = some (absTuple t) ∧ TupleWF t ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink → canonicalTuple (absWireTag tag) srcU route.val sinkU = none) ⦄ := by
  unfold data_id.DataIdTuple.impl.from_wire_tag
  step with tuple_kind_from_wire_tag_spec tag as ⟨o, ho⟩
  rcases o with _ | k
  · simp only at ho; simp [ho, canonicalTuple, resourceDomain, BuildCause, DomainCause]
  · simp only at ho ⊢
    rw [← ho]
    exact data_id_tuple_build_inner_spec k src route sink srcU sinkU hs hk

theorem write_encoded_endpoint_spec (buf : Slice U8) (p0 : Usize) (u : data_id.EncodedEndpoint)
    (W : Bytes) (k : Nat) (hb : oct buf = W ++ List.replicate k 0) (hp : p0.val = W.length)
    (hk : u.authority_slice.val.length + 8 ≤ k) (hW : W.length + k ≤ 292) :
    data_id.write_encoded_endpoint buf p0 u ⦃ at' buf' =>
      at'.val = W.length + 8 + u.authority_slice.val.length ∧
      oct buf' = (W ++ absEncoded u) ++ List.replicate (k - (u.authority_slice.val.length + 8)) 0 ⦄ := by
  unfold data_id.write_encoded_endpoint
  simp only [lift, bind_ok]
  have hk1 : (Array.to_slice (Array.make 1#usize [u.authority_octet_len])).val.length = 1 := by
    simp [Array.to_slice, Array.make]
  step with write_append buf (Array.to_slice (Array.make 1#usize [u.authority_octet_len])) p0 W k hb hp (by omega) as ⟨b1, hb1⟩
  rw [oct_singleton, hk1] at hb1
  have h1 : (core.num.Usize.saturating_add p0 1#usize).val = W.length + 1 := by
    rw [usize_succ p0 (W.length + 1) (by omega) (by have := usize_max_ge; omega), hp]
  step with write_append b1 u.authority_slice (core.num.Usize.saturating_add p0 1#usize)
    (W ++ [u.authority_octet_len.bv]) (k - 1) hb1 (by simp [h1]) (by omega) as ⟨b2, hb2⟩
  have h2 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len).val =
      W.length + 1 + u.authority_slice.val.length := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val_of_le]
    · simp [h1]
    · simp [h1, UScalar.max_USize_eq]; have := usize_max_ge; omega
  step with write_append b2 (Array.to_slice u.encoded_fields)
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len)
    (W ++ [u.authority_octet_len.bv] ++ oct u.authority_slice) (k - 1 - u.authority_slice.val.length) hb2
    (by simp [h2]; omega) (by simp [Array.to_slice]; omega) as ⟨b3, hb3⟩
  have h3 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len) 7#usize).val =
      W.length + 8 + u.authority_slice.val.length := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val_of_le]
    · simp [h2]; omega
    · simp [h2, UScalar.max_USize_eq]; have := usize_max_ge; omega
  refine ⟨h3, ?_⟩
  rw [hb3, oct_to_slice]
  have hf : (Array.to_slice u.encoded_fields).val.length = 7 := by simp [Array.to_slice]
  rw [hf]
  simp only [absEncoded, List.append_assoc, List.cons_append, List.nil_append]
  rw [show k - 1 - u.authority_slice.val.length - 7 = k - (u.authority_slice.val.length + 8) by omega]

theorem derivation_tag_eq : octA data_id.DERIVATION_TAG = derivationTag := by
  unfold data_id.DERIVATION_TAG derivationTag; rfl

theorem absEncoded_length (u : data_id.EncodedEndpoint) :
    (absEncoded u).length = u.authority_slice.val.length + 8 := by
  simp [absEncoded, oct]

theorem tail_eq (W : Bytes) (x : Octet) (_hW : W.length ≤ 291) :
    W ++ [x] ++ List.replicate (292 - W.length - 1) 0 =
      (W ++ [x]) ++ List.replicate (292 - (W ++ [x]).length) 0 := by
  rw [List.length_append, List.length_singleton, Nat.sub_sub]

/-- `write_tuple` over the zero-filled 292-byte buffer that `materialize` passes in. -/
theorem data_id_tuple_write_tuple_spec (t : data_id.DataIdTuple) (hw : TupleWF t) :
    data_id.DataIdTuple.impl.write_tuple t (Array.repeat 292#usize 0#u8) ⦃ len buf =>
      len.val = (absTuple t).length ∧
      octA buf = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  obtain ⟨⟨hs, _⟩, hk⟩ := hw
  unfold data_id.DataIdTuple.impl.write_tuple
  have hcap : data_id.MAX_TUPLE_OCTETS = 292#usize := by simp [data_id.MAX_TUPLE_OCTETS]
  have hz : octA (Array.repeat 292#usize 0#u8) = [] ++ List.replicate 292 0 := by
    simp only [octA, Array.repeat_val, List.map_replicate, List.nil_append]; rfl
  step as ⟨s0, back0, hs0, hb0⟩
  have hs0' : oct s0 = [] ++ List.replicate 292 0 := by rw [← hz]; simp only [oct, octA, hs0]
  step as ⟨sd, hsd⟩
  rw [hsd]
  step with write_append s0 (Array.to_slice data_id.DERIVATION_TAG) 0#usize [] 292 hs0' rfl
    (by simp [Array.to_slice]) as ⟨s2, hs2⟩
  rw [oct_to_slice, derivation_tag_eq] at hs2
  have hd16 : (Array.to_slice data_id.DERIVATION_TAG).val.length = 16 := by simp [Array.to_slice]
  rw [hd16] at hs2
  simp only [List.nil_append, show (292 : Nat) - 16 = 276 from rfl] at hs2
  have hl2 : derivationTag.length = 16 := by simp [derivationTag]
  have hb1 : octA (back0 s2) = derivationTag ++ List.replicate 276 0 := by
    rw [hb0, octA_from_slice _ _ (len_of_oct (Array.repeat 292#usize 0#u8) s2 _ _ hs2 (by simp [hl2])), hs2]
  step as ⟨s3, back1, hs3, hb1'⟩
  step as ⟨st, hst⟩
  rw [hst]
  have hs3' : oct s3 = derivationTag ++ List.replicate 276 0 := by rw [← hb1]; simp only [oct, octA, hs3]
  have ht1 : (Array.to_slice (Array.make 1#usize [t.kind_wire_tag])).val.length = 1 := by simp [Array.to_slice, Array.make]
  step with write_append s3 (Array.to_slice (Array.make 1#usize [t.kind_wire_tag])) 16#usize derivationTag 276 hs3'
    (by simp [hl2]) (by rw [ht1]; omega) as ⟨s5, hs5⟩
  rw [oct_singleton, ht1] at hs5
  have hb2 : octA (back1 s5) = (derivationTag ++ [t.kind_wire_tag.bv]) ++ List.replicate 275 0 := by
    rw [hb1', octA_from_slice _ _ (len_of_oct (back0 s2) s5 _ _ hs5 (by simp [hl2])), hs5]
  step as ⟨s6, back2, hs6, hb2'⟩
  have hs6' : oct s6 = (derivationTag ++ [t.kind_wire_tag.bv]) ++ List.replicate 275 0 := by
    rw [← hb2]; simp only [oct, octA, hs6]
  step with write_encoded_endpoint_spec s6 17#usize t.source_endpoint (derivationTag ++ [t.kind_wire_tag.bv]) 275 hs6'
    (by simp [hl2]) (by omega) (by simp [hl2]) as ⟨p1, s7, hp1, hs7⟩
  set W2 := derivationTag ++ [t.kind_wire_tag.bv] ++ absEncoded t.source_endpoint with hW2
  have hW2l : W2.length = 25 + t.source_endpoint.authority_slice.val.length := by simp [hW2, hl2, absEncoded_length]; omega
  have hb3 : octA (back2 s7) = W2 ++ List.replicate (275 - (t.source_endpoint.authority_slice.val.length + 8)) 0 := by
    rw [hb2', octA_from_slice _ _ (len_of_oct (back1 s5) s7 _ _ hs7 (by simp; omega)), hs7]
  step as ⟨s8, back3, hs8, hb3'⟩
  have hs8' : oct s8 = W2 ++ List.replicate (275 - (t.source_endpoint.authority_slice.val.length + 8)) 0 := by
    rw [← hb3]; simp only [oct, octA, hs8]
  step as ⟨s9, hs9⟩
  have hr2 : s9.val.length = 2 := by rw [hs9]; simp [Array.to_slice]
  step with write_append s8 s9 p1 W2 (275 - (t.source_endpoint.authority_slice.val.length + 8)) hs8'
    (by rw [hp1, hW2l]; simp [hl2]) (by rw [hr2]; omega) as ⟨s10, hs10⟩
  rw [hr2] at hs10
  have hs9o : oct s9 = octA t.route_wire_octets := by rw [hs9, oct_to_slice]
  rw [hs9o] at hs10
  rw [show (lift (core.num.Usize.saturating_add p1 2#usize) : Result Usize) =
    ok (core.num.Usize.saturating_add p1 2#usize) from rfl, bind_ok]
  have hat1 : (core.num.Usize.saturating_add p1 2#usize).val = W2.length + 2 := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val_of_le]
    · simp [hp1, hW2l, hl2]
    · simp [hp1, hl2, UScalar.max_USize_eq]; have := usize_max_ge; omega
  set W3 := W2 ++ octA t.route_wire_octets with hW3
  have hW3l : W3.length = W2.length + 2 := by simp [hW3, octA]
  have hb4 : octA (back3 s10) = W3 ++ List.replicate (275 - (t.source_endpoint.authority_slice.val.length + 8) - 2) 0 := by
    rw [hb3', octA_from_slice _ _ (len_of_oct (back2 s7) s10 _ _ hs10 (by simp; omega)), hs10]
  have hsr : 275 - (t.source_endpoint.authority_slice.val.length + 8) - 2 = 292 - W3.length := by rw [hW3l, hW2l]; omega
  rw [hsr] at hb4
  rcases hsk : t.sink_endpoint with _ | u
  · simp only
    step as ⟨s11, back4, hs11, hb4'⟩
    have hs11' : oct s11 = W3 ++ List.replicate (292 - W3.length) 0 := by rw [← hb4]; simp only [oct, octA, hs11]
    step as ⟨s12, hs12⟩
    have h12 : s12.val.length = 1 := by rw [hs12]; simp [Array.to_slice, Array.make]
    step with write_append s11 s12 (core.num.Usize.saturating_add p1 2#usize) W3 (292 - W3.length) hs11'
      (by rw [hat1, hW3l]) (by rw [h12, hW3l, hW2l]; omega) as ⟨s13, hs13⟩
    rw [hs12, oct_singleton] at hs13
    have h12' : (Array.to_slice (Array.make 1#usize [0#u8])).val.length = 1 := by simp [Array.to_slice, Array.make]
    rw [h12'] at hs13
    rw [show (lift (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize) : Result Usize) =
      ok (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize) from rfl, bind_ok]
    have hat2 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize).val =
        W3.length + 1 := by
      change (UScalar.saturating_add _ _).val = _
      rw [sat_add_val_of_le]
      · simp [hat1, hW3l]
      · simp [hat1, UScalar.max_USize_eq]; have := usize_max_ge; omega
    have habs : absTuple t = W3 ++ [0] := by simp [absTuple, hsk, hW3, hW2, List.append_assoc]
    simp only [WP.spec_ok]
    refine ⟨by rw [hat2, habs]; simp, ?_⟩
    have hW3n : W3.length ≤ 291 := by rw [hW3l, hW2l]; omega
    rw [hb4', octA_from_slice _ _ (len_of_oct (back3 s10) s13 _ _ hs13
      (by simp [hl2, absEncoded_length, octA]; omega)), hs13, habs]
    rw [tail_eq _ _ (by rw [← hW2, ← hW3]; exact hW3n)]; rfl
  · have ⟨hu, _⟩ := hk u hsk
    simp only
    step as ⟨s11, back4, hs11, hb4'⟩
    have hs11' : oct s11 = W3 ++ List.replicate (292 - W3.length) 0 := by rw [← hb4]; simp only [oct, octA, hs11]
    step as ⟨s12, hs12⟩
    have h12 : s12.val.length = 1 := by rw [hs12]; simp [Array.to_slice, Array.make]
    step with write_append s11 s12 (core.num.Usize.saturating_add p1 2#usize) W3 (292 - W3.length) hs11'
      (by rw [hat1, hW3l]) (by rw [h12, hW3l, hW2l]; omega) as ⟨s13, hs13⟩
    rw [hs12, oct_singleton] at hs13
    have h12' : (Array.to_slice (Array.make 1#usize [1#u8])).val.length = 1 := by simp [Array.to_slice, Array.make]
    rw [h12'] at hs13
    have hW3l' : W3.length = 27 + t.source_endpoint.authority_slice.val.length := by rw [hW3l, hW2l]; omega
    have hb5 : octA (back4 s13) = (W3 ++ [(1 : Octet)]) ++ List.replicate (292 - W3.length - 1) 0 := by
      rw [hb4', octA_from_slice _ _ (len_of_oct (back3 s10) s13 _ _ hs13
        (by simp [hl2, absEncoded_length, octA]; omega)), hs13]
      rw [← hW2, ← hW3]; rfl
    step as ⟨s14, back5, hs14, hb5'⟩
    have hs14' : oct s14 = (W3 ++ [(1 : Octet)]) ++ List.replicate (292 - W3.length - 1) 0 := by
      rw [← hb5]; simp only [oct, octA, hs14]
    have hi : (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize).val =
        (W3 ++ [(1 : Octet)]).length := by
      change (UScalar.saturating_add _ _).val = _
      rw [sat_add_val_of_le]
      · simp [hat1, hW3l', hW2l]; omega
      · simp [hat1, UScalar.max_USize_eq]; have := usize_max_ge; omega
    rw [show (lift (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize) : Result Usize) =
      ok (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize) from rfl, bind_ok]
    step with write_encoded_endpoint_spec s14 _ u (W3 ++ [(1 : Octet)]) (292 - W3.length - 1) hs14' hi (by omega)
      (by simp; omega) as ⟨p2, s15, hp2, hs15⟩
    have habs : absTuple t = (W3 ++ [(1 : Octet)]) ++ absEncoded u := by
      simp [absTuple, hsk, hW3, hW2, List.append_assoc]
    refine ⟨by rw [hp2, habs]; simp [absEncoded_length]; omega, ?_⟩
    rw [hb5', octA_from_slice _ _ (len_of_oct (back4 s13) s15 _ _ hs15
      (by simp [absEncoded_length]; omega)), hs15, habs]
    have e : 292 - W3.length - 1 - (u.authority_slice.val.length + 8) =
        292 - ((W3 ++ [(1 : Octet)]) ++ absEncoded u).length := by
      simp only [List.length_append, List.length_singleton, absEncoded_length]; omega
    rw [e]

/-- The active bytes of a materialized tuple. -/
def absTupleBytes (b : data_id.DataIdTupleBytes) : Bytes := (octA b.octets).take b.active_len.val

theorem data_id_tuple_materialize_spec (t : data_id.DataIdTuple) (hw : TupleWF t) :
    data_id.DataIdTuple.impl.materialize t ⦃ b =>
      absTupleBytes b = absTuple t ∧ b.active_len.val ≤ 292 ∧
      octA b.octets = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  unfold data_id.DataIdTuple.impl.materialize
  simp only
  step with data_id_tuple_write_tuple_spec t hw as ⟨len, buf, hl, hb⟩
  have h292 : (absTuple t).length ≤ 292 := by
    have h := congrArg List.length hb
    simp [octA] at h; omega
  refine ⟨?_, by rw [hl]; exact h292, hb⟩
  simp only [absTupleBytes, hb, hl, List.take_left' rfl]

@[step]
theorem data_id_tuple_bytes_as_bytes_spec (b : data_id.DataIdTupleBytes) :
    data_id.DataIdTupleBytes.impl.as_bytes b ⦃ s => b.active_len.val ≤ 292 → oct s = absTupleBytes b ⦄ := by
  unfold data_id.DataIdTupleBytes.impl.as_bytes
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split
  · rename_i hle
    simp only [bind_ok, WP.spec_ok]
    intro _
    rw [oct_take _ _ hle, oct_to_slice]; rfl
  · rename_i hle
    simp only [bind_ok, WP.spec_ok]
    intro h; exact absurd (by simpa [Array.to_slice] using h) hle

private theorem patch_take_le : ∀ (s : Bytes) (p0 : Nat) (src : Bytes) (k : Nat), k ≤ p0 →
    (patch s p0 src).take k = s.take k
  | _, _, [], _, _ => rfl
  | s, p0, x :: xs, k, hk => by
    rw [patch, patch_take_le _ (p0 + 1) xs k (by omega), List.take_set_of_le hk]

private theorem sat_add_ge_left (a b : Usize) : a.val ≤ (core.num.Usize.saturating_add a b).val := by
  change a.val ≤ (UScalar.saturating_add a b).val
  rw [sat_add_val, UScalar.max_USize_eq]
  have := a.hBounds
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at this ⊢
  omega

/-- Length, prefix preservation, and cursor monotonicity of `write_encoded_endpoint` for any inputs. -/
@[step]
theorem write_encoded_endpoint_total (buf : Slice U8) (p0 : Usize) (u : data_id.EncodedEndpoint) :
    data_id.write_encoded_endpoint buf p0 u ⦃ at' buf' =>
      (oct buf').length = (oct buf).length ∧
      (oct buf').take p0.val = (oct buf).take p0.val ∧
      p0.val ≤ at'.val ⦄ := by
  unfold data_id.write_encoded_endpoint
  simp only [lift, bind_ok]
  step with write_slice_spec as ⟨b1, hb1⟩
  have h1 : p0.val ≤ (core.num.Usize.saturating_add p0 1#usize).val := sat_add_ge_left p0 1#usize
  step with write_slice_spec as ⟨b2, hb2⟩
  have h2 : (core.num.Usize.saturating_add p0 1#usize).val ≤
      (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len).val :=
    sat_add_ge_left _ _
  step with write_slice_spec as ⟨b3, hb3⟩
  have h3 := sat_add_ge_left (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize)
    u.authority_slice.len) 7#usize
  refine ⟨by rw [hb3, hb2, hb1, patch_length, patch_length, patch_length], ?_, by omega⟩
  rw [hb3, patch_take_le _ _ _ _ (by omega), hb2, patch_take_le _ _ _ _ (by omega), hb1,
    patch_take_le _ _ _ _ le_rfl]

/-- Total safety and header-prefix preservation of `write_tuple` for any tuple and buffer:
always writes the 16-byte `derivationTag` and 1-byte `kind_wire_tag` at offsets `0..17` and
returns `len ≥ 17` without panicking. -/
theorem data_id_tuple_write_tuple_total (t : data_id.DataIdTuple) (buf : Array U8 292#usize) :
    data_id.DataIdTuple.impl.write_tuple t buf ⦃ len buf' =>
      17 ≤ len.val ∧ (octA buf').take 17 = derivationTag ++ [t.kind_wire_tag.bv] ⦄ := by
  unfold data_id.DataIdTuple.impl.write_tuple
  simp only [lift, bind_ok, Array.to_slice_mut]
  have hdtag : oct (Array.to_slice data_id.DERIVATION_TAG) = derivationTag := by
    rw [oct_to_slice, derivation_tag_eq]
  have hdlen : derivationTag.length = 16 := by decide
  step with write_slice_spec as ⟨s1, hs1⟩
  have hs1_len : s1.val.length = (292#usize).val := by
    have := congrArg List.length hs1
    rw [oct_len, patch_length, oct_len] at this
    simpa [Array.to_slice] using this
  have hs1_pfx : (oct s1).take 16 = derivationTag := by
    rw [hs1, hdtag, patch_eq _ _ _ (by rw [hdlen, oct_len]; simp [Array.to_slice])]
    simp [derivationTag]
  step with write_slice_spec as ⟨s2, hs2⟩
  have hs2_len : s2.val.length = (292#usize).val := by
    have := congrArg List.length hs2
    rw [oct_len, patch_length, oct_len] at this
    simpa [Array.to_slice, Array.from_slice_val buf s1 hs1_len, hs1_len] using this
  have hs2_pfx : (oct s2).take 17 = derivationTag ++ [t.kind_wire_tag.bv] := by
    have hpre : oct (Array.to_slice (buf.from_slice s1)) = oct s1 := by
      rw [oct_to_slice, octA_from_slice buf s1 hs1_len]
    rw [hs2, hpre, oct_singleton, patch_eq _ _ _ (by simp [hs1_len])]
    have h17 : ((oct s1).take 16 ++ [t.kind_wire_tag.bv]).length = 17 := by
      rw [List.length_append, hs1_pfx, hdlen]; rfl
    rw [List.take_append_of_le_length (by omega), hs1_pfx, List.take_of_length_le (by simp [hdlen])]
  step with write_encoded_endpoint_total as ⟨p1, s3, hs3_len, hs3_pfx, hp1⟩
  have hs3_val_len : s3.val.length = (292#usize).val := by
    rw [oct_len, oct_len] at hs3_len
    simpa [Array.to_slice, Array.from_slice_val (buf.from_slice s1) s2 hs2_len, hs2_len] using hs3_len
  have hs3_p17 : (oct s3).take 17 = derivationTag ++ [t.kind_wire_tag.bv] := by
    have hpre : oct (Array.to_slice ((buf.from_slice s1).from_slice s2)) = oct s2 := by
      rw [oct_to_slice, octA_from_slice (buf.from_slice s1) s2 hs2_len]
    simpa [hpre, hs2_pfx] using hs3_pfx
  step with write_slice_spec as ⟨s4, hs4⟩
  have hs4_len : s4.val.length = (292#usize).val := by
    have := congrArg List.length hs4
    rw [oct_len, patch_length, oct_len] at this
    simpa [Array.to_slice, Array.from_slice_val ((buf.from_slice s1).from_slice s2) s3 hs3_val_len, hs3_val_len] using this
  have hs4_p17 : (oct s4).take 17 = derivationTag ++ [t.kind_wire_tag.bv] := by
    have hpre : oct (Array.to_slice (((buf.from_slice s1).from_slice s2).from_slice s3)) = oct s3 := by
      rw [oct_to_slice, octA_from_slice ((buf.from_slice s1).from_slice s2) s3 hs3_val_len]
    rw [hs4, hpre, patch_take_le _ _ _ 17 (by simpa using hp1), hs3_p17]
  have hp2 : 17 ≤ (core.num.Usize.saturating_add p1 2#usize).val :=
    le_trans (by simpa using hp1) (sat_add_ge_left p1 2#usize)
  cases t.sink_endpoint with
  | none =>
    step with write_slice_spec as ⟨s5, hs5⟩
    have hs5_len : s5.val.length = (292#usize).val := by
      have := congrArg List.length hs5
      rw [oct_len, patch_length, oct_len] at this
      simpa [Array.to_slice, Array.from_slice_val (((buf.from_slice s1).from_slice s2).from_slice s3) s4 hs4_len, hs4_len] using this
    have hp3 : 17 ≤ (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize).val :=
      le_trans hp2 (sat_add_ge_left _ 1#usize)
    refine ⟨hp3, ?_⟩
    rw [octA_from_slice _ s5 hs5_len, hs5]
    have hpre : oct (Array.to_slice ((((buf.from_slice s1).from_slice s2).from_slice s3).from_slice s4)) = oct s4 := by
      rw [oct_to_slice, octA_from_slice _ s4 hs4_len]
    rw [hpre, patch_take_le _ _ _ 17 hp2, hs4_p17]
  | some _ =>
    step with write_slice_spec as ⟨s5, hs5⟩
    have hs5_len : s5.val.length = (292#usize).val := by
      have := congrArg List.length hs5
      rw [oct_len, patch_length, oct_len] at this
      simpa [Array.to_slice, Array.from_slice_val (((buf.from_slice s1).from_slice s2).from_slice s3) s4 hs4_len, hs4_len] using this
    have hs5_p17 : (oct s5).take 17 = derivationTag ++ [t.kind_wire_tag.bv] := by
      have hpre : oct (Array.to_slice ((((buf.from_slice s1).from_slice s2).from_slice s3).from_slice s4)) = oct s4 := by
        rw [oct_to_slice, octA_from_slice _ s4 hs4_len]
      rw [hs5, hpre, patch_take_le _ _ _ 17 hp2, hs4_p17]
    have hp3 : 17 ≤ (core.num.Usize.saturating_add (core.num.Usize.saturating_add p1 2#usize) 1#usize).val :=
      le_trans hp2 (sat_add_ge_left _ 1#usize)
    step with write_encoded_endpoint_total as ⟨p4, s6, hs6_len, hs6_pfx, hp4⟩
    have hs6_val_len : s6.val.length = (292#usize).val := by
      rw [oct_len, oct_len] at hs6_len
      simpa [Array.to_slice, Array.from_slice_val ((((buf.from_slice s1).from_slice s2).from_slice s3).from_slice s4) s5 hs5_len, hs5_len] using hs6_len
    refine ⟨le_trans hp3 hp4, ?_⟩
    rw [octA_from_slice _ s6 hs6_val_len]
    have hpre : oct (Array.to_slice (((((buf.from_slice s1).from_slice s2).from_slice s3).from_slice s4).from_slice s5)) = oct s5 := by
      rw [oct_to_slice, octA_from_slice _ s5 hs5_len]
    have htake := congrArg (List.take 17) hs6_pfx
    rw [List.take_take, List.take_take, Nat.min_eq_left hp3, hpre, hs5_p17] at htake
    exact htake

/-- Total safety of `materialize` for any `DataIdTuple`. -/
theorem data_id_tuple_materialize_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.materialize t ⦃ b =>
      TupleWF t → absTupleBytes b = absTuple t ∧ b.active_len.val ≤ 292 ∧
      octA b.octets = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  by_cases hw : TupleWF t
  · exact WP.spec_mono (data_id_tuple_materialize_spec t hw) (fun _ hr _ => hr)
  · unfold data_id.DataIdTuple.impl.materialize
    simp only
    step with data_id_tuple_write_tuple_total t (Array.repeat 292#usize 0#u8) as ⟨_, _, _, _⟩
    intro h; exact absurd h hw

@[step]
theorem data_id_new_spec (raw : U32) :
    data_id.DataId.impl.new raw ⦃ d => d.raw = raw ⦄ := by
  simp [data_id.DataId.impl.new]

theorem idPrefix_eq (d : Bytes) (h : d.length = 32) :
    E2E.idPrefix (BitVec.ofNat 256 (readBE d)) = readBE (d.take 4) := by
  have hd : d = d.take 4 ++ d.drop 4 := (List.take_append_drop 4 d).symm
  have hlt := readBE_lt d
  have hlt2 := readBE_lt (d.drop 4)
  have hl2 : (d.drop 4).length = 28 := by simp [h]
  have happ : ∀ (a b : Bytes), readBE (a ++ b) = readBE a * 256 ^ b.length + readBE b := by
    intro a b
    induction b using List.reverseRecOn with
    | nil => simp [readBE, readLE]
    | append_singleton l x ih =>
      rw [← List.append_assoc, readBE_append_single, ih, readBE_append_single]
      simp [pow_succ]; ring
  simp only [E2E.idPrefix, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [h] at hlt
  rw [Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega), Nat.shiftRight_eq_div_pow]
  conv_lhs => rw [hd, happ, hl2]
  rw [Nat.add_div_of_dvd_right (by exact Dvd.intro_left _ rfl)]
  rw [hl2] at hlt2
  simp only [show (2 : Nat) ^ 224 = 256 ^ 28 by norm_num]
  rw [Nat.mul_div_cancel _ (by positivity), Nat.div_eq_of_lt hlt2, Nat.add_zero]

@[step]
theorem data_id_from_digest_spec (digest : Array U8 32#usize) :
    data_id.DataId.impl.from_digest digest ⦃ d =>
      d.raw.val = readBE ((octA digest).take 4) ∧
      d.raw.val = E2E.idPrefix (BitVec.ofNat 256 (readBE (octA digest))) ⦄ := by
  unfold data_id.DataId.impl.from_digest
  simp only [lift, bind_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hlt := readBE_take4_lt (octA digest)
  rw [oct_to_slice] at hx
  simp only [E2E.field, List.drop_zero] at hx
  have hval : y.val = readBE ((octA digest).take 4) := by
    rw [hy, hx, Nat.mod_eq_of_lt hlt]
  refine ⟨hval, ?_⟩
  rw [hval, idPrefix_eq (octA digest) (by simp)]

@[step]
theorem data_id_to_big_endian_spec (d : data_id.DataId) :
    data_id.DataId.impl.to_big_endian d ⦃ r => octA r = writeBE 4 d.raw.val ⦄ := by
  unfold data_id.DataId.impl.to_big_endian
  step as ⟨a, ha⟩
  rw [octA, ha, map_bv_mk8]

theorem data_id_tuple_derive_id_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.derive_id t ⦃ r =>
      TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4) ⦄ := by
  unfold data_id.DataIdTuple.impl.derive_id
  step with data_id_tuple_materialize_total t as ⟨b, hb⟩
  step as ⟨s, hs⟩
  step with sha256_spec as ⟨o, ho⟩
  rcases o with _ | d
  · simp only
    step as ⟨r, _⟩
    rename_i hw
    obtain ⟨h1, h2, _⟩ := hb hw
    have hs_len : s.val.length < 2 ^ 61 := by
      have hoct := congrArg List.length (hs h2)
      rw [oct_len] at hoct
      simp only [absTupleBytes, List.length_take, octA_length] at hoct
      omega
    simp only [hs_len, ↓reduceIte] at ho
    obtain ⟨_, hcontra, _⟩ := ho
    cases hcontra
  · simp only
    step with data_id_from_digest_spec as ⟨r, hr, _⟩
    rename_i hw
    obtain ⟨h1, h2, _⟩ := hb hw
    have hs_len : s.val.length < 2 ^ 61 := by
      have hoct := congrArg List.length (hs h2)
      rw [oct_len] at hoct
      simp only [absTupleBytes, List.length_take, octA_length] at hoct
      omega
    simp only [hs_len, ↓reduceIte] at ho
    obtain ⟨d', hd', hd_eq⟩ := ho
    cases hd'
    rw [hr, hd_eq, hs h2, h1]

private theorem derive_of_tuple_spec (m : Result (core.result.Result data_id.DataIdTuple data_id.DataIdError))
    (spec : Option Bytes) (authOk : Prop) (cause : data_id.DataIdError → Prop)
    (hm : m ⦃ r => match r with
      | .Ok t => spec = some (absTuple t) ∧ TupleWF t ∧ authOk
      | .Err e => cause e ∧ (authOk → spec = none) ⦄) :
    (do let r ← m
        match r with
        | .Ok t => let di ← data_id.DataIdTuple.impl.derive_id t; ok (.Ok di)
        | .Err e => ok (.Err e) : Result (core.result.Result data_id.DataId data_id.DataIdError))
      ⦃ r => match r with
        | .Ok d => spec.map (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ authOk
        | .Err e => cause e ∧ (authOk → spec = none) ⦄ := by
  step with hm as ⟨r, hr⟩
  rcases r with t | e
  · obtain ⟨h1, h2, h3⟩ := hr
    simp only
    step with data_id_tuple_derive_id_total t as ⟨d, hd⟩
    simp [h1, hd h2, h3]
  · simpa using hr

theorem data_id_derive_publish_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_publish src route ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .publish srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .publish src route.val none e ∧
          (AuthValid src none → canonicalTuple .publish srcU route.val none = none) ⦄ :=
  derive_of_tuple_spec _ _ _ _ (data_id_tuple_for_publish_spec src route srcU hs)

theorem data_id_derive_request_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_request src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .request srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .request src route.val (some sink) e ∧
          (AuthValid src (some sink) → canonicalTuple .request srcU route.val (some sinkU) = none) ⦄ :=
  derive_of_tuple_spec _ _ _ _ (data_id_tuple_for_request_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_response_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_response src route ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .response srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .response src route.val none e ∧
          (AuthValid src none → canonicalTuple .response srcU route.val none = none) ⦄ :=
  derive_of_tuple_spec _ _ _ _ (data_id_tuple_for_response_spec src route srcU hs)

theorem data_id_derive_notification_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_notification src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .notification srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .notification src route.val (some sink) e ∧
          (AuthValid src (some sink) → canonicalTuple .notification srcU route.val (some sinkU) = none) ⦄ :=
  derive_of_tuple_spec _ _ _ _ (data_id_tuple_for_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataId.impl.derive_from_wire_tag tag src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple (absWireTag tag) srcU route.val sinkU).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink → canonicalTuple (absWireTag tag) srcU route.val sinkU = none) ⦄ :=
  derive_of_tuple_spec _ _ _ _ (data_id_tuple_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

end UpWireE2eCore
