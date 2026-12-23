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
theorem is_topic_resource_spec (n : U16) :
    data_id.DataIdTuple.impl.is_topic_resource n ⦃ b => b = decide (0x8000 ≤ n.val ∧ n.val < 0xffff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_topic_resource; split <;> simp_all <;> scalar_tac

@[step]
theorem is_method_resource_spec (n : U16) :
    data_id.DataIdTuple.impl.is_method_resource n ⦃ b => b = decide (1 ≤ n.val ∧ n.val ≤ 0x7fff) ⦄ := by
  unfold data_id.DataIdTuple.impl.is_method_resource; split <;> simp_all <;> scalar_tac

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
  | .ReservedType => c.type_id.val = 0xffff
  | .ReservedInstance => c.instance_id.val = 0 ∨ c.instance_id.val = 0xffff
  | .ReservedMajorVersion => c.major_version.val = 0xff
  | .ReservedResource => c.resource_id.val = 0xffff

/-- The rule of `E2E.uriBytes`, stated on the raw octets. -/
def EndpointOK (c : data_id.CanonicalEndpoint) : Prop :=
  (oct c.authority).length ≤ 128 ∧ (oct c.authority).all (fun b => decide (b.toNat < 128)) ∧
    c.type_id.val < 0xffff ∧ 1 ≤ c.instance_id.val ∧ c.instance_id.val < 0xffff ∧
    c.major_version.val < 0xff ∧ c.resource_id.val < 0xffff

/-- The bytes of `E2E.uriBytes`, stated on the raw octets. -/
def endpointBytes (c : data_id.CanonicalEndpoint) : Bytes :=
  writeBE 1 (oct c.authority).length ++ oct c.authority ++ writeBE 2 c.type_id.val ++
    writeBE 2 c.instance_id.val ++ writeBE 1 c.major_version.val ++ writeBE 2 c.resource_id.val

theorem endpointCause_not_ok {c : data_id.CanonicalEndpoint} {e : data_id.EndpointError}
    (h : EndpointCause c e) : ¬ EndpointOK c := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [oct_len] at h1
  cases e <;> simp only [EndpointCause] at h <;> first | omega | simp_all

instance (c : data_id.CanonicalEndpoint) : Decidable (EndpointOK c) := by
  unfold EndpointOK; infer_instance

theorem uriBytes_eq (c : data_id.CanonicalEndpoint) (u : Canonical) (h : CanonOf c u) :
    uriBytes u = if EndpointOK c then some (endpointBytes c) else none := by
  obtain ⟨ha, ht, hi, hm, hr⟩ := h
  unfold uriBytes
  simp only [ha, ht, hi, hm, hr, endpointBytes]
  exact if_congr Iff.rfl rfl rfl

/-- Unconditional: `Ok` iff every rule holds, with the canonical bytes, and `Err` names a rule
that fails. No premise on the authority octets is needed. -/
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
  refine ⟨⟨by rw [oct_len]; exact c1', hb.symm, by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
  · simp only [absEncoded, endpointBytes, octA, Array.make, Array.from_val, List.map_cons, List.map_nil]
    subst_vars
    simp only [get_bv_of a _ a_post, get_bv_of a1 _ a1_post, get_bv_of a2 _ a2_post]
    simp [writeBE_1, writeBE_2, cast_u8_mk]
  · refine ⟨c1', ?_⟩
    dsimp only
    scalar_tac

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

theorem data_id_tuple_build_inner_spec (kind : data_id.TupleKind) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.build_inner kind src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple (absTupleKind kind) srcU route.val sinkU = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple (absTupleKind kind) srcU route.val sinkU = none ∧
          BuildCause (absTupleKind kind) src route.val sink e ⦄ := by
  unfold data_id.DataIdTuple.impl.build_inner
  have hsr : srcU.resource = src.resource_id.val := hs.2.2.2.2
  have hsu := uriBytes_eq src srcU hs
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
        rw [ite_eq_left h1, ← h2] at hsu
        simp only
        step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
        step with encode_u16_big_endian_spec as ⟨a, ha⟩
        refine ⟨?_, h3, by simp⟩
        simp only [canonicalTuple, hr, guard, ↓reduceIte, hsu]
        simp [absTuple, octA, ha, htg, absTupleKind]
        cases kind <;> simp [Function.comp_def, mk8]
      · rw [ite_eq_right (endpointCause_not_ok ho)] at hsu
        simp only [WP.spec_ok]
        exact ⟨by simp [canonicalTuple, hr, hsu], ho⟩
    · obtain ⟨h1, h2⟩ := hr
      simp only [← hsr] at h1
      simp only [WP.spec_ok]
      exact ⟨by simp [canonicalTuple, h1], domainCause_build h2⟩
  · rcases sinkU with _ | u
    · simp [OptCanonOf] at hk
    have hcu : CanonOf c u := hk
    have hku := uriBytes_eq c u hcu
    simp only [bind_ok, Std.uncurry]
    step with check_kind_resources_spec kind { source := src.resource_id, route := route, sink := some c.resource_id }
      (some u) (by simp [hcu.2.2.2.2]) as ⟨r, hr⟩
    rcases r with _ | e
    · simp only [← hsr] at hr
      simp only
      step with encode_bytes_spec src as ⟨o, ho⟩
      rcases o with ub | e
      · obtain ⟨h1, h2, h3⟩ := ho
        rw [ite_eq_left h1, ← h2] at hsu
        simp only
        step with encode_bytes_spec c as ⟨o2, ho2⟩
        rcases o2 with ub2 | e
        · obtain ⟨k1, k2, k3⟩ := ho2
          rw [ite_eq_left k1, ← k2] at hku
          simp only
          step with tuple_kind_wire_tag_spec as ⟨tg, htg⟩
          step with encode_u16_big_endian_spec as ⟨a, ha⟩
          refine ⟨?_, h3, by simpa using k3⟩
          simp only [canonicalTuple, hr, guard, ↓reduceIte, hsu, hku]
          simp [absTuple, octA, ha, htg, absTupleKind]
          cases kind <;> simp [Function.comp_def, mk8]
        · rw [ite_eq_right (endpointCause_not_ok ho2)] at hku
          simp only [WP.spec_ok]
          exact ⟨by simp [canonicalTuple, hr, hsu, hku], c, rfl, ho2⟩
      · rw [ite_eq_right (endpointCause_not_ok ho)] at hsu
        simp only [WP.spec_ok]
        exact ⟨by simp [canonicalTuple, hr, hsu], ho⟩
    · obtain ⟨h1, h2⟩ := hr
      simp only [← hsr] at h1
      simp only [WP.spec_ok]
      exact ⟨by simp [canonicalTuple, h1], domainCause_build h2⟩

theorem data_id_tuple_for_publish_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_publish src route ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .publish srcU route.val none = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple .publish srcU route.val none = none ∧
          BuildCause .publish src route.val none e ⦄ := by
  unfold data_id.DataIdTuple.impl.for_publish
  exact data_id_tuple_build_inner_spec .Publish src route none srcU none hs rfl

theorem data_id_tuple_for_request_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_request src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .request srcU route.val (some sinkU) = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple .request srcU route.val (some sinkU) = none ∧
          BuildCause .request src route.val (some sink) e ⦄ := by
  unfold data_id.DataIdTuple.impl.for_request
  exact data_id_tuple_build_inner_spec .Request src route (some sink) srcU (some sinkU) hs hk

theorem data_id_tuple_for_response_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataIdTuple.impl.for_response src route ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .response srcU route.val none = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple .response srcU route.val none = none ∧
          BuildCause .response src route.val none e ⦄ := by
  unfold data_id.DataIdTuple.impl.for_response
  exact data_id_tuple_build_inner_spec .Response src route none srcU none hs rfl

theorem data_id_tuple_for_notification_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataIdTuple.impl.for_notification src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple .notification srcU route.val (some sinkU) = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple .notification srcU route.val (some sinkU) = none ∧
          BuildCause .notification src route.val (some sink) e ⦄ := by
  unfold data_id.DataIdTuple.impl.for_notification
  exact data_id_tuple_build_inner_spec .Notification src route (some sink) srcU (some sinkU) hs hk

theorem data_id_tuple_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataIdTuple.impl.from_wire_tag tag src route sink ⦃ r =>
      match r with
      | .Ok t => canonicalTuple (absWireTag tag) srcU route.val sinkU = some (absTuple t) ∧ TupleWF t
      | .Err e => canonicalTuple (absWireTag tag) srcU route.val sinkU = none ∧
          BuildCause (absWireTag tag) src route.val sink e ⦄ := by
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
    rw [sat_add_val_of_le] <;> simp [h1, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
  step with write_append b2 (Array.to_slice u.encoded_fields)
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len)
    (W ++ [u.authority_octet_len.bv] ++ oct u.authority_slice) (k - 1 - u.authority_slice.val.length) hb2
    (by simp [h2]; omega) (by simp [Array.to_slice]; omega) as ⟨b3, hb3⟩
  have h3 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add p0 1#usize) u.authority_slice.len) 7#usize).val =
      W.length + 8 + u.authority_slice.val.length := by
    change (UScalar.saturating_add _ _).val = _
    rw [sat_add_val_of_le] <;> simp [h2, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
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
    rw [sat_add_val_of_le] <;> simp [hp1, hW2l, hl2, UScalar.max_USize_eq] <;> have := usize_max_ge <;> omega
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

/-- Total safety of `materialize` for any `DataIdTuple`. -/
theorem data_id_tuple_materialize_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.materialize t ⦃ b =>
      TupleWF t → absTupleBytes b = absTuple t ∧ b.active_len.val ≤ 292 ∧
      octA b.octets = absTuple t ++ List.replicate (292 - (absTuple t).length) 0 ⦄ := by
  by_cases hw : TupleWF t
  · exact WP.spec_mono (data_id_tuple_materialize_spec t hw) (fun _ hr _ => hr)
  · unfold data_id.DataIdTuple.impl.materialize
    simp only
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
  simp only [E2E.field, List.drop_zero] at hx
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

theorem data_id_tuple_derive_id_total (t : data_id.DataIdTuple) :
    data_id.DataIdTuple.impl.derive_id t ⦃ r =>
      TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4) ⦄ := by
  unfold data_id.DataIdTuple.impl.derive_id
  step with data_id_tuple_materialize_total t as ⟨b, hb⟩
  step as ⟨s, hs⟩
  step with sha256_spec as ⟨d, hd⟩
  step with data_id_from_digest_spec as ⟨r, hr, _⟩
  rename_i hw
  obtain ⟨h1, h2, _⟩ := hb hw
  rw [hr, hd, hs h2, h1]

private theorem derive_of_tuple_spec (m : Result (core.result.Result data_id.DataIdTuple data_id.DataIdError))
    (spec : Option Bytes) (cause : data_id.DataIdError → Prop)
    (hm : m ⦃ r => match r with
      | .Ok t => spec = some (absTuple t) ∧ TupleWF t
      | .Err e => spec = none ∧ cause e ⦄) :
    (do let r ← m
        match r with
        | .Ok t => let di ← data_id.DataIdTuple.impl.derive_id t; ok (.Ok di)
        | .Err e => ok (.Err e) : Result (core.result.Result data_id.DataId data_id.DataIdError))
      ⦃ r => match r with
        | .Ok d => spec.map (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
        | .Err e => spec = none ∧ cause e ⦄ := by
  step with hm as ⟨r, hr⟩
  rcases r with t | e
  · obtain ⟨h1, h2⟩ := hr
    simp only
    step with data_id_tuple_derive_id_total t as ⟨d, hd⟩
    simp [h1, hd h2]
  · simpa using hr

theorem data_id_derive_publish_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_publish src route ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .publish srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
      | .Err e => canonicalTuple .publish srcU route.val none = none ∧
          BuildCause .publish src route.val none e ⦄ :=
  derive_of_tuple_spec _ _ _ (data_id_tuple_for_publish_spec src route srcU hs)

theorem data_id_derive_request_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_request src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .request srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
      | .Err e => canonicalTuple .request srcU route.val (some sinkU) = none ∧
          BuildCause .request src route.val (some sink) e ⦄ :=
  derive_of_tuple_spec _ _ _ (data_id_tuple_for_request_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_response_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : Canonical)
    (hs : CanonOf src srcU) :
    data_id.DataId.impl.derive_response src route ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .response srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
      | .Err e => canonicalTuple .response srcU route.val none = none ∧
          BuildCause .response src route.val none e ⦄ :=
  derive_of_tuple_spec _ _ _ (data_id_tuple_for_response_spec src route srcU hs)

theorem data_id_derive_notification_spec (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    data_id.DataId.impl.derive_notification src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple .notification srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
      | .Err e => canonicalTuple .notification srcU route.val (some sinkU) = none ∧
          BuildCause .notification src route.val (some sink) e ⦄ :=
  derive_of_tuple_spec _ _ _ (data_id_tuple_for_notification_spec src route sink srcU sinkU hs hk)

theorem data_id_derive_from_wire_tag_spec (tag : U8) (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : Option data_id.CanonicalEndpoint) (srcU : Canonical) (sinkU : Option Canonical)
    (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    data_id.DataId.impl.derive_from_wire_tag tag src route sink ⦃ r =>
      match r with
      | .Ok d => (canonicalTuple (absWireTag tag) srcU route.val sinkU).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val
      | .Err e => canonicalTuple (absWireTag tag) srcU route.val sinkU = none ∧
          BuildCause (absWireTag tag) src route.val sink e ⦄ :=
  derive_of_tuple_spec _ _ _ (data_id_tuple_from_wire_tag_spec tag src route sink srcU sinkU hs hk)

end UpWireE2eCore
