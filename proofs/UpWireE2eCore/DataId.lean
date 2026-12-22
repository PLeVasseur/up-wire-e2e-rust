-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Sha256

/-!
# Canonical Data-ID derivation (`UPProtocol.Wires.E2E`)

Refines `CanonicalEndpoint`, `EncodedEndpoint`, `DataId`, and `DataIdTuple` (including
typed constructors `for_{publish,request,response,notification}`, `derive_{publish,request,response,notification}`,
and fail-closed wire-tag helpers) against `E2E.derivationTag`, `E2E.resourceDomain`,
`E2E.uriBytes`, `E2E.canonicalTuple`, `E2E.idPrefix`, and `readBE ((E2E.sha256 bs).take 4)`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E

namespace UpWireE2eCore
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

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
theorem is_topic_resource_spec (n : U64) :
    data_id.DataIdTuple.impl.is_topic_resource n ⦃ b => b = decide (0x8000 ≤ n.val ∧ n.val < 0xffff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_topic_resource; split <;> simp_all <;> scalar_tac

@[step]
theorem is_method_resource_spec (n : U64) :
    data_id.DataIdTuple.impl.is_method_resource n ⦃ b => b = decide (1 ≤ n.val ∧ n.val ≤ 0x7fff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_method_resource; split <;> simp_all <;> scalar_tac

@[step]
theorem is_valid_resource_domain_inner_spec (kind : data_id.TupleKind) (src route : U64) (sink : Option U64)
    (sinkC : Option Canonical) (hs : sinkC.map Canonical.resource = sink.map UScalar.val) :
    data_id.DataIdTuple.impl.is_valid_resource_domain_inner kind src route sink
      ⦃ b => b = resourceDomain (absTupleKind kind) src.val route.val sinkC ⦄ := by
  unfold data_id.DataIdTuple.impl.is_valid_resource_domain_inner
  cases kind <;> rcases sink with _ | d <;> rcases sinkC with _ | dc <;> simp at hs <;>
    simp [absTupleKind, resourceDomain] <;>
    (repeat (first | (step as ⟨b0, hb0⟩) | split)) <;> simp_all [UScalar.eq_equiv] <;> omega

@[step]
theorem is_valid_wire_resource_domain_spec (tag : U8) (src route : U64) (sink : Option U64)
    (sinkC : Option Canonical) (hs : sinkC.map Canonical.resource = sink.map UScalar.val) :
    data_id.DataIdTuple.impl.is_valid_wire_resource_domain tag src route sink
      ⦃ b => b = resourceDomain (absWireTag tag) src.val route.val sinkC ⦄ := by
  unfold data_id.DataIdTuple.impl.is_valid_wire_resource_domain
  step with tuple_kind_from_wire_tag_spec tag as ⟨o, ho⟩
  rcases o with _ | k
  · simp [ho, resourceDomain]
  · simp only
    step with is_valid_resource_domain_inner_spec k src route sink sinkC hs as ⟨b, hb⟩
    rw [hb, ho]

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
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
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
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        lift, bind_ok] at recStep
      simp only [lift, bind_ok]
      apply WP.spec_mono recStep
      intro y hy
      rw [hy, hdrop]; simp [h']

@[step]
theorem is_all_ascii_spec (bs : Slice U8) :
    data_id.is_all_ascii bs ⦃ b => b = (oct bs).all (fun x => decide (x.toNat < 128)) ⦄ := by
  simpa using is_all_ascii_loop_spec bs _ 0#usize rfl

/-- Relation between a Rust `CanonicalEndpoint` and `UPProtocol.Wires.E2E.Canonical`.
Applies to every input whose authority octets are valid UTF-8; non-UTF-8/non-ASCII inputs are
rejected unconditionally by `encode_bytes_rejects_non_ascii`. -/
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

/-- Byte-level rejection of any non-ASCII authority (including invalid UTF-8 bytes such as `0x80`
that have no Lean `String` representation under `CanonOf`). -/
theorem encode_bytes_rejects_non_ascii (c : data_id.CanonicalEndpoint)
    (hbad : (oct c.authority).all (fun b => decide (b.toNat < 128)) = false) :
    data_id.CanonicalEndpoint.impl.encode_bytes c ⦃ r => r = none ⦄ := by
  unfold data_id.CanonicalEndpoint.impl.encode_bytes
  by_cases c1 : c.authority.len ≤ 128#usize
  · simp only [c1, ↓reduceIte]
    step with is_all_ascii_spec as ⟨b, hb⟩
    rw [hbad] at hb
    simp [hb]
  · simp [c1]

/-- Byte-level rejection of any authority exceeding 128 octets (without needing `CanonOf`). -/
theorem encode_bytes_rejects_overlong (c : data_id.CanonicalEndpoint)
    (hbad : 128 < c.authority.val.length) :
    data_id.CanonicalEndpoint.impl.encode_bytes c ⦃ r => r = none ⦄ := by
  unfold data_id.CanonicalEndpoint.impl.encode_bytes
  have h1 : ¬ c.authority.len ≤ 128#usize := by scalar_tac
  simp [h1]

theorem encode_bytes_spec (c : data_id.CanonicalEndpoint) (u : Canonical) (h : CanonOf c u) :
    data_id.CanonicalEndpoint.impl.encode_bytes c ⦃ r => r.map absEncoded = uriBytes u ⦄ := by
  obtain ⟨ha, ht, hi, hm, hr⟩ := h
  have hspec : uriBytes u = if (oct c.authority).length ≤ 128 ∧
      (oct c.authority).all (fun b => decide (b.toNat < 128)) ∧ c.type_id.val < 0xffff ∧
      1 ≤ c.instance_id.val ∧ c.instance_id.val < 0xffff ∧ c.major_version.val < 0xff ∧
      c.resource_id.val < 0xffff then
      some (writeBE 1 (oct c.authority).length ++ oct c.authority ++ writeBE 2 c.type_id.val ++
        writeBE 2 c.instance_id.val ++ writeBE 1 c.major_version.val ++ writeBE 2 c.resource_id.val) else none := by
    simp only [uriBytes, ha, ht, hi, hm, hr]
  rw [hspec]
  have hl : (oct c.authority).length = c.authority.val.length := by simp [oct]
  unfold data_id.CanonicalEndpoint.impl.encode_bytes
  by_cases c1 : c.authority.len ≤ 128#usize
  · have c1' : (oct c.authority).length ≤ 128 := by rw [hl]; scalar_tac
    simp only [c1, ↓reduceIte]
    step with is_all_ascii_spec as ⟨b, hb⟩
    by_cases c2 : b = true
    · rw [c2] at hb
      simp only [c2, ↓reduceIte]
      by_cases c3 : c.type_id < 65535#u64
      · simp only [c3, ↓reduceIte]
        by_cases c4 : 1#u64 ≤ c.instance_id
        · simp only [c4, ↓reduceIte]
          by_cases c5 : c.instance_id < 65535#u64
          · simp only [c5, ↓reduceIte]
            by_cases c6 : c.major_version < 255#u64
            · simp only [c6, ↓reduceIte]
              by_cases c7 : c.resource_id < 65535#u64
              · simp only [c7, ↓reduceIte]
                have hall : (oct c.authority).length ≤ 128 ∧
                    (oct c.authority).all (fun b => decide (b.toNat < 128)) ∧ c.type_id.val < 0xffff ∧
                    1 ≤ c.instance_id.val ∧ c.instance_id.val < 0xffff ∧ c.major_version.val < 0xff ∧
                    c.resource_id.val < 0xffff := ⟨c1', hb.symm, by scalar_tac, by scalar_tac, by scalar_tac,
                      by scalar_tac, by scalar_tac⟩
                simp only [hall, and_self, ↓reduceIte]
                have v3 : c.type_id.val < 65535 := hall.2.2.1
                have v5 : c.instance_id.val < 65535 := hall.2.2.2.2.1
                have v7 : c.resource_id.val < 65535 := hall.2.2.2.2.2.2
                step*
                have h16 : ∀ x : U64, x.val < 65535 → (UScalar.cast UScalarTy.U16 x).val = x.val := by
                  intro x hx; rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
                simp only [Option.map_some, absEncoded, octA, Array.make, Array.from_val, List.map_cons, List.map_nil]
                subst_vars
                rw [h16 _ v3] at a_post
                rw [h16 _ v5] at a1_post
                rw [h16 _ v7] at a2_post
                simp only [get_bv_of a _ a_post, get_bv_of a1 _ a1_post, get_bv_of a2 _ a2_post]
                simp [writeBE_1, writeBE_2, hl, cast_u8_mk]
              · have h' : ¬ c.resource_id.val < 0xffff := by scalar_tac
                simp [h']
            · have h' : ¬ c.major_version.val < 0xff := by scalar_tac
              simp [h']
          · have h' : ¬ c.instance_id.val < 0xffff := by scalar_tac
            simp [h']
        · have h' : ¬ 1 ≤ c.instance_id.val := by scalar_tac
          simp [h']
      · have h' : ¬ c.type_id.val < 0xffff := by scalar_tac
        simp [h']
    · have c2' : b = false := by simpa using c2
      rw [c2'] at hb
      simp only [c2, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.map_none]
      have : ¬ ((oct c.authority).all (fun b => decide (b.toNat < 128)) = true) := by rw [← hb]; simp
      simp [this]
  · have : ¬ (oct c.authority).length ≤ 128 := by rw [hl]; scalar_tac
    simp only [c1, ↓reduceIte, WP.spec_ok, Option.map_none]
    simp [this]; intros; simp [oct] at this; omega

theorem encode_bytes_wf (c : data_id.CanonicalEndpoint) :
    data_id.CanonicalEndpoint.impl.encode_bytes c ⦃ r => ∀ x, r = some x → EncodedWF x ⦄ := by
  unfold data_id.CanonicalEndpoint.impl.encode_bytes
  by_cases c1 : c.authority.len ≤ 128#usize
  · have hle : c.authority.val.length ≤ 128 := by scalar_tac
    simp only [c1, ↓reduceIte]
    step with is_all_ascii_spec as ⟨_, _⟩
    split
    · split
      · split
        · split
          · split
            · split
              · step*
                intro x hx; cases hx
                refine ⟨hle, ?_⟩
                dsimp only
                scalar_tac
              · simp
            · simp
          · simp
        · simp
      · simp
    · simp
  · simp [c1]

theorem rd_route_lt (k : UMessageType) (s r : Nat) (sink : Option Canonical)
    (h : resourceDomain k s r sink = true) : r < 0xffff := by
  cases k <;> rcases sink with _ | _ <;> simp [resourceDomain] at h <;> omega

theorem data_id_tuple_build_inner_spec (kind : data_id.TupleKind) (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.build_inner kind src route sink ⦃ r =>
      r.map absTuple = canonicalTuple (absTupleKind kind) srcU route.val sinkU ⦄ := by
  unfold data_id.DataIdTuple.impl.build_inner
  have hsr : srcU.resource = src.resource_id.val := hs.2.2.2.2
  rcases sink with _ | c
  · simp only [bind_ok]
    have hsk : sinkU = none := by rcases sinkU with _ | _ <;> simp_all [OptCanonOf]
    subst hsk
    step with is_valid_resource_domain_inner_spec kind src.resource_id route none none rfl as ⟨b, hb⟩
    rw [← hsr] at hb
    by_cases cb : b = true
    · simp only [cb, ↓reduceIte]
      have hrd : resourceDomain (absTupleKind kind) srcU.resource route.val none = true := by rw [← hb]; exact cb
      have hrl := rd_route_lt _ _ _ _ hrd
      step with encode_bytes_spec src srcU hs as ⟨o, ho⟩
      rcases o with _ | ub
      · simp only [Option.map_none] at ho; simp [canonicalTuple, hrd, ← ho]
      · simp only [Option.map_some] at ho
        simp only
        step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
        simp only [lift, bind_ok]
        step with encode_u16_big_endian_spec as ⟨a, ha⟩
        have h16 : (UScalar.cast UScalarTy.U16 route).val = route.val := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
        rw [h16] at ha
        simp only [WP.spec_ok, Option.map_some, canonicalTuple, hrd, guard, ↓reduceIte, ← ho]
        simp [absTuple, octA, ha, htg, absTupleKind]
        cases kind <;> simp [Function.comp_def, mk8]
    · have hrd : resourceDomain (absTupleKind kind) srcU.resource route.val none = false := by
        rw [← hb]; simpa using cb
      simp only [cb, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp [canonicalTuple, hrd]
  · rcases sinkU with _ | u
    · simp [OptCanonOf] at hk
    · have hcu : CanonOf c u := hk
      simp only [bind_ok]
      step with is_valid_resource_domain_inner_spec kind src.resource_id route (some c.resource_id) (some u)
        (by simp [hcu.2.2.2.2]) as ⟨b, hb⟩
      rw [← hsr] at hb
      by_cases cb : b = true
      · simp only [cb, ↓reduceIte]
        have hrd : resourceDomain (absTupleKind kind) srcU.resource route.val (some u) = true := by rw [← hb]; exact cb
        have hrl := rd_route_lt _ _ _ _ hrd
        step with encode_bytes_spec src srcU hs as ⟨o, ho⟩
        rcases o with _ | ub
        · simp only [Option.map_none] at ho; simp [canonicalTuple, hrd, ← ho]
        · simp only [Option.map_some] at ho
          simp only
          step with encode_bytes_spec c u hcu as ⟨o2, ho2⟩
          rcases o2 with _ | ub2
          · simp only [Option.map_none] at ho2; simp [canonicalTuple, hrd, ← ho, ← ho2]
          · simp only [Option.map_some] at ho2
            simp only
            step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
            simp only [lift, bind_ok]
            step with encode_u16_big_endian_spec as ⟨a, ha⟩
            have h16 : (UScalar.cast UScalarTy.U16 route).val = route.val := by
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
            rw [h16] at ha
            simp only [WP.spec_ok, Option.map_some, canonicalTuple, hrd, guard, ↓reduceIte, ← ho, ← ho2]
            simp [absTuple, octA, ha, htg, absTupleKind]
            cases kind <;> simp [Function.comp_def, mk8]
      · have hrd : resourceDomain (absTupleKind kind) srcU.resource route.val (some u) = false := by
          rw [← hb]; simpa using cb
        simp only [cb, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.map_none]
        simp [canonicalTuple, hrd]

theorem data_id_tuple_build_inner_wf (kind : data_id.TupleKind) (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : Option data_id.CanonicalEndpoint) :
    data_id.DataIdTuple.impl.build_inner kind src route sink ⦃ r => ∀ t, r = some t → TupleWF t ⦄ := by
  unfold data_id.DataIdTuple.impl.build_inner
  rcases sink with _ | c
  · simp only [bind_ok]
    step with is_valid_resource_domain_inner_spec kind src.resource_id route none none rfl as ⟨_, _⟩
    split
    · step with encode_bytes_wf src as ⟨o, ho⟩
      rcases o with _ | ub
      · simp
      · simp only; step*; intro tt htt; cases htt; exact ⟨ho ub rfl, by simp⟩
    · simp
  · simp only [bind_ok]
    step with is_valid_resource_domain_inner_spec kind src.resource_id route (some c.resource_id)
      (some ⟨"", 0, 1, 0, c.resource_id.val⟩) (by simp) as ⟨_, _⟩
    split
    · step with encode_bytes_wf src as ⟨o, ho⟩
      rcases o with _ | ub
      · simp
      · simp only
        step with encode_bytes_wf c as ⟨o2, ho2⟩
        rcases o2 with _ | ub2
        · simp
        · simp only; step*; intro tt htt; cases htt
          refine ⟨ho ub rfl, ?_⟩
          intro u2 hu; cases hu; exact ho2 ub2 rfl
    · simp

theorem data_id_tuple_for_publish_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : Canonical) (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_publish src route ⦃ r =>
      r.map absTuple = canonicalTuple .publish srcU route.val none ∧
      (∀ t, r = some t → TupleWF t) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_publish
  exact WP.spec_and (data_id_tuple_build_inner_spec .Publish src route none srcU none hs rfl)
    (data_id_tuple_build_inner_wf .Publish src route none)

theorem data_id_tuple_for_request_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_request src route sink ⦃ r =>
      r.map absTuple = canonicalTuple .request srcU route.val (some sinkU) ∧
      (∀ t, r = some t → TupleWF t) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_request
  exact WP.spec_and (data_id_tuple_build_inner_spec .Request src route (some sink) srcU (some sinkU) hs hk)
    (data_id_tuple_build_inner_wf .Request src route (some sink))

theorem data_id_tuple_for_response_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : Canonical) (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_response src route ⦃ r =>
      r.map absTuple = canonicalTuple .response srcU route.val none ∧
      (∀ t, r = some t → TupleWF t) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_response
  exact WP.spec_and (data_id_tuple_build_inner_spec .Response src route none srcU none hs rfl)
    (data_id_tuple_build_inner_wf .Response src route none)

theorem data_id_tuple_for_notification_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_notification src route sink ⦃ r =>
      r.map absTuple = canonicalTuple .notification srcU route.val (some sinkU) ∧
      (∀ t, r = some t → TupleWF t) ⦄ := by
  unfold data_id.DataIdTuple.impl.for_notification
  exact WP.spec_and (data_id_tuple_build_inner_spec .Notification src route (some sink) srcU (some sinkU) hs hk)
    (data_id_tuple_build_inner_wf .Notification src route (some sink))

theorem data_id_tuple_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.from_wire_tag tag src route sink ⦃ r =>
      r.map absTuple = canonicalTuple (absWireTag tag) srcU route.val sinkU ∧
      (∀ t, r = some t → TupleWF t) ⦄ := by
  unfold data_id.DataIdTuple.impl.from_wire_tag
  step with tuple_kind_from_wire_tag_spec tag as ⟨o, ho⟩
  rcases o with _ | k
  · simp [ho, canonicalTuple, resourceDomain]
  · simp only
    have h := WP.spec_and (data_id_tuple_build_inner_spec k src route sink srcU sinkU hs hk)
      (data_id_tuple_build_inner_wf k src route sink)
    apply WP.spec_mono h
    intro r ⟨hr1, hr2⟩
    rw [ho] at hr1
    exact ⟨hr1, hr2⟩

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
    rw [sat_add_val_of_le] <;> simp [h1, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
  step with write_append b2 (Array.to_slice u.encoded_fields)
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len)
    (W ++ [u.authority_octet_len.bv] ++ oct u.authority_slice) (k - 1 - u.authority_slice.val.length) hb2
    (by simp [h2, oct_len]; omega) (by simp [Array.to_slice]; omega) as ⟨b3, hb3⟩
  have h3 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len) 7#usize).val =
      W.length + 8 + u.authority_slice.val.length := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val_of_le] <;> simp [h2, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
  refine ⟨h3, ?_⟩
  rw [hb3, oct_to_slice]
  have hf : (Array.to_slice u.encoded_fields).val.length = 7 := by simp [Array.to_slice]
  rw [hf]
  simp only [absEncoded, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
  rw [show k - 1 - u.authority_slice.val.length - 7 = k - (u.authority_slice.val.length + 8) by omega]

theorem derivation_tag_eq : octA data_id.DERIVATION_TAG = derivationTag := by
  unfold data_id.DERIVATION_TAG derivationTag; rfl

theorem absEncoded_length (u : data_id.EncodedEndpoint) :
    (absEncoded u).length = u.authority_slice.val.length + 8 := by
  simp [absEncoded, oct]

theorem tail_eq (W : Bytes) (x : Octet) (hW : W.length ≤ 291) :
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
    rw [hb2', octA_from_slice _ _ (len_of_oct (back1 s5) s7 _ _ hs7 (by simp [hl2]; omega)), hs7]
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
    rw [sat_add_val_of_le] <;> simp [hp1, hW2l, hl2, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
  set W3 := W2 ++ octA t.route_wire_octets with hW3
  have hW3l : W3.length = W2.length + 2 := by simp [hW3, octA]
  have hb4 : octA (back3 s10) = W3 ++ List.replicate (275 - (t.source_endpoint.authority_slice.val.length + 8) - 2) 0 := by
    rw [hb3', octA_from_slice _ _ (len_of_oct (back2 s7) s10 _ _ hs10 (by simp [hW2l, hl2]; omega)), hs10]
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
      rw [sat_add_val_of_le] <;> simp [hat1, hW3l, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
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
      rw [sat_add_val_of_le] <;> simp [hat1, hW3l', UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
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

theorem data_id_tuple_materialize_spec (t : data_id.DataIdTuple) (hw : TupleWF t) :
    data_id.DataIdTuple.impl.materialize t ⦃ buf len =>
      len.val = (absTuple t).length ∧
      octA buf = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  unfold data_id.DataIdTuple.impl.materialize
  step with data_id_tuple_write_tuple_spec t hw as ⟨len, buf, hl, hb⟩
  exact ⟨hl, hb⟩

/-- Length preservation of `write_encoded_endpoint` for any inputs (total, panic-free). -/
@[step]
theorem write_encoded_endpoint_total (buf : Slice U8) (p0 : Usize) (u : data_id.EncodedEndpoint) :
    data_id.write_encoded_endpoint buf p0 u ⦃ _ buf' => (oct buf').length = (oct buf).length ⦄ := by
  unfold data_id.write_encoded_endpoint
  simp only [lift, bind_ok]
  step*; simp [*, patch_length]

/-- Total safety of `write_tuple` for any tuple and buffer (panic-free). -/
theorem data_id_tuple_write_tuple_total (t : data_id.DataIdTuple) (buf : Array U8 292#usize) :
    data_id.DataIdTuple.impl.write_tuple t buf ⦃ _ _ => True ⦄ := by
  unfold data_id.DataIdTuple.impl.write_tuple
  simp only [lift, bind_ok, Array.to_slice_mut]
  step with write_slice_spec as ⟨_, _⟩
  step with write_slice_spec as ⟨_, _⟩
  step with write_encoded_endpoint_total as ⟨_, _, _⟩
  step with write_slice_spec as ⟨_, _⟩
  cases t.sink_endpoint with
  | none =>
    step with write_slice_spec as ⟨_, _⟩
  | some _ =>
    step with write_slice_spec as ⟨_, _⟩
    step with write_encoded_endpoint_total as ⟨_, _, _⟩

/-- Total safety of `materialize` for any `DataIdTuple` (terminates with valid array). -/
theorem data_id_tuple_materialize_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.materialize t ⦃ buf len =>
      TupleWF t → len.val = (absTuple t).length ∧
      octA buf = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  by_cases hw : TupleWF t
  · apply WP.spec_mono (data_id_tuple_materialize_spec t hw)
    intro r hr _; exact hr
  · unfold data_id.DataIdTuple.impl.materialize
    step with data_id_tuple_write_tuple_total t (Array.repeat 292#usize 0#u8) as ⟨_, _⟩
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
  have hlt := readBE_take4_lt (octA digest)
  rw [oct_to_slice] at hx
  simp only [E2E.field, List.drop_zero, show (0#usize).val = 0 from rfl] at hx
  have hval : (UScalar.cast UScalarTy.U32 x).val = readBE ((octA digest).take 4) := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [hx] <;> omega
  refine ⟨hval, ?_⟩
  rw [hval, idPrefix_eq (octA digest) (by simp)]

@[step]
theorem data_id_to_big_endian_spec (d : data_id.DataId) :
    data_id.DataId.impl.to_big_endian d ⦃ r => octA r = writeBE 4 d.raw.val ⦄ := by
  unfold data_id.DataId.impl.to_big_endian
  step as ⟨a, ha⟩
  rw [octA, ha, map_bv_mk8]

theorem data_id_tuple_derive_id_spec (t : data_id.DataIdTuple) (hw : TupleWF t) :
    data_id.DataIdTuple.impl.derive_id t ⦃ r => r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4) ⦄ := by
  unfold data_id.DataIdTuple.impl.derive_id
  step with data_id_tuple_materialize_spec t hw as ⟨buf, len, hlen, hbuf⟩
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hle : len.val ≤ (Array.to_slice buf).length := by
    have := congrArg List.length hbuf
    simp [octA] at this; simp [Array.to_slice]; omega
  simp only [hle, ↓reduceIte, bind_ok]
  step with sha256_spec as ⟨d, hd⟩
  step with data_id_from_digest_spec as ⟨r, hr, _⟩
  rw [hr, hd, oct_take _ _ hle, oct_to_slice, hbuf, hlen, List.take_left' rfl]

theorem data_id_tuple_derive_id_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.derive_id t ⦃ r =>
      TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4) ⦄ := by
  by_cases hw : TupleWF t
  · apply WP.spec_mono (data_id_tuple_derive_id_spec t hw)
    intro r hr _; exact hr
  · unfold data_id.DataIdTuple.impl.derive_id
    step with data_id_tuple_materialize_total t as ⟨buf, len, _⟩
    simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    split
    · simp only [bind_ok]
      step with sha256_spec as ⟨d, _⟩
      step with data_id_from_digest_spec as ⟨r, _⟩
      contradiction
    · step with data_id_new_spec as ⟨r, _⟩
      contradiction

private theorem derive_of_tuple_spec (m : Result (Option data_id.DataIdTuple)) (spec : Option Bytes)
    (hm : m ⦃ o => o.map absTuple = spec ∧ (∀ t, o = some t → TupleWF t) ⦄) :
    (do let o ← m
        match o with
        | none => ok none
        | some dit => let di ← data_id.DataIdTuple.impl.derive_id dit; ok (some di))
      ⦃ r => r.map (fun d => d.raw.val) = spec.map (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ := by
  step with hm as ⟨o, ho, hwf⟩
  rcases o with _ | t
  · simp only [Option.map_none] at ho; simp [← ho]
  · simp only [Option.map_some] at ho; simp only
    step with data_id_tuple_derive_id_spec t (hwf t rfl) as ⟨r, hr⟩
    simp [← ho, hr]

theorem data_id_derive_publish_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : Canonical) (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_publish src route ⦃ r =>
      r.map (fun d => d.raw.val) = (canonicalTuple .publish srcU route.val none).map
        (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ :=
  derive_of_tuple_spec _ _ (data_id_tuple_for_publish_spec src route srcU hs)

theorem data_id_derive_request_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_request src route sink ⦃ r =>
      r.map (fun d => d.raw.val) = (canonicalTuple .request srcU route.val (some sinkU)).map
        (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ :=
  derive_of_tuple_spec _ _ (data_id_tuple_for_request_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_response_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (srcU : Canonical) (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_response src route ⦃ r =>
      r.map (fun d => d.raw.val) = (canonicalTuple .response srcU route.val none).map
        (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ :=
  derive_of_tuple_spec _ _ (data_id_tuple_for_response_spec src route srcU hs)

theorem data_id_derive_notification_spec (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_notification src route sink ⦃ r =>
      r.map (fun d => d.raw.val) = (canonicalTuple .notification srcU route.val (some sinkU)).map
        (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ :=
  derive_of_tuple_spec _ _ (data_id_tuple_for_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U64)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataId.impl.derive_from_wire_tag tag src route sink ⦃ r =>
      r.map (fun d => d.raw.val) = (canonicalTuple (absWireTag tag) srcU route.val sinkU).map
        (fun bs => readBE ((E2E.sha256 bs).take 4)) ⦄ :=
  derive_of_tuple_spec _ _ (data_id_tuple_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

end UpWireE2eCore
