import UPProtocol.Spec.Wires.Profile

/-!
# Canonical Data-ID derivation and sender relations

## Main definitions
`deriveID` validates raw tuples. `configureRoute` checks relation and ID uniqueness.

## Main theorems
`membership_first` and `bound_id` separate raw admission from numeric declaration.

## up-spec References
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc (req~wire-e2e-data-id-profile-v1~2)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc (req~wire-e2e-data-id-membership-exact~1,
  req~wire-e2e-data-id-setup-authority-context-checked~2)
-/

namespace UPProtocol.Wires.E2E

/-- Exact domain separator at the start of the canonical Data-ID derivation tuple. -/
def derivationTag : Bytes :=
  [0x55,0x50,0x2d,0x45,0x32,0x45,0x2d,0x44,0x41,0x54,0x41,0x2d,0x49,0x44,0,1]

/-- Five normalized fields for binary serialization after validation. -/
structure Canonical where
  /-- Authority component. -/
  authority : String
  /-- Entity type identifier. -/
  typeId : Nat
  /-- Concrete instance. -/
  instanceId : Nat
  /-- Major version. -/
  major : Nat
  /-- Resource identifier. -/
  resource : Nat
  deriving DecidableEq, Repr

/-- A canonical authority and checked unsigned UUri fields, after validation and locality
substitution in the Language Library. No display URI or protocol-buffer bytes are hashed. -/
def uriBytes (u : Canonical) : Option Bytes :=
  let name := u.authority.toUTF8.data.toList.map UInt8.toBitVec
  if name.length ≤ 128 ∧ name.all (fun b => decide (b.toNat < 128)) ∧
      u.typeId < 0xffff ∧ 1 ≤ u.instanceId ∧ u.instanceId < 0xffff ∧
      u.major < 0xff ∧ u.resource < 0xffff then
    some (writeBE 1 name.length ++ name ++ writeBE 2 u.typeId ++ writeBE 2 u.instanceId ++
      writeBE 1 u.major ++ writeBE 2 u.resource)
  else none

/-- Only applicable fixed sinks participate. Derivation checks resource domains
individually. Deployment tuple coherence is a separate setup check. -/
def resourceDomain (kind : UMessageType) (src route : Nat) (sink : Option Canonical) : Bool :=
  let topic := fun n => decide (0x8000 ≤ n ∧ n < 0xffff)
  let method := fun n => decide (1 ≤ n ∧ n ≤ 0x7fff)
  match kind, sink with
  | .publish, none => topic src && topic route
  | .notification, some dest => topic src && topic route && decide (dest.resource = 0)
  | .request, some dest => decide (src = 0) && method route && method dest.resource
  | .response, none => method src && method route
  | _, _ => false

/-- Versioned input to SHA-256, using canonicalized addresses supplied by the caller. -/
def canonicalTuple (kind : UMessageType) (src : Canonical) (route : Nat)
    (sink : Option Canonical) : Option Bytes := do
  guard (resourceDomain kind src.resource route sink)
  let tag : Octet := match kind with
    | .publish => 1
    | .request => 2
    | .response => 3
    | .notification => 4
    | .unspecified => 0
  let sender ← uriBytes src
  let tail ← match sink with
    | none => some [0]
    | some dest => (uriBytes dest).map (1 :: ·)
  return derivationTag ++ [tag] ++ sender ++ writeBE 2 route ++ tail

/-- Network-order first four bytes of the externally supplied SHA-256 digest. -/
def idPrefix (digest : BitVec 256) : Nat := (digest >>> 224).toNat

private def initial : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
   0x1f83d9ab, 0x5be0cd19]

private def constants : Array UInt32 :=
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

private def rotate (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

private def compress (h : Array UInt32) (block : Bytes) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [:16] do
    w := w.push (readBE ((block.drop (4*i)).take 4)).toUInt32
  for i in [16:64] do
    let a := w[i-15]!
    let b := w[i-2]!
    let s := rotate a 7 ^^^ rotate a 18 ^^^ (a >>> 3)
    let t := rotate b 17 ^^^ rotate b 19 ^^^ (b >>> 10)
    w := w.push (w[i-16]! + s + w[i-7]! + t)
  let mut v := h
  for i in [:64] do
    let a := v[0]!
    let b := v[1]!
    let c := v[2]!
    let e := v[4]!
    let ch := (e &&& v[5]!) ^^^ (~~~e &&& v[6]!)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let x := rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25
    let y := rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22
    let t := v[7]! + x + ch + constants[i]! + w[i]!
    v := #[t + y + maj, a, b, c, v[3]! + t, e, v[5]!, v[6]!]
  return h.zipWith (· + ·) v

/-- SHA-256 over the bounded tuple domain, with big-endian length and digest words. -/
def sha256 (bs : Bytes) : Bytes :=
  let n := bs.length
  let bytes := bs ++ [128] ++ List.replicate ((119 - n % 64) % 64) 0 ++ writeBE 8 (8*n)
  let h := (List.range (bytes.length / 64)).foldl
    (fun h i => compress h ((bytes.drop (64*i)).take 64)) initial
  h.toList.flatMap fun x => writeBE 4 x.toNat

private def hexChar (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

private def dotted (part : String) : Option (List String) := do
  let [a,b,c,d] ← (part.splitOn ".").mapM fun x => do
      let n ← x.toNat?
      guard (toString n = x ∧ n < 256)
      return n
    | none
  let digit := fun n => "0123456789abcdef".toList[n % 16]?.getD '0'
  let hex := fun n => [digit (n / 16),digit n]
  return [String.ofList (hex a ++ hex b), String.ofList (hex c ++ hex d)]

private def groups (s : String) (atEnd : Bool) : Option (List String) := do
  if s.isEmpty then return []
  let parts := s.splitOn ":"
  let mut result := []
  for (x,i) in parts.zipIdx do
    if atEnd && i + 1 == parts.length && x.contains '.' then
      result := result ++ (← dotted x)
    else
      guard (1 ≤ x.length ∧ x.length ≤ 4 ∧ x.toList.all hexChar)
      result := result ++ [String.ofList (List.replicate (4 - x.length) '0') ++ x.toLower]
  return result

private def literal (s : String) : Option String := do
  if s.toLower.startsWith "v" then
    let version := ((s.drop 1).toString.takeWhile (· != '.')).toString
    let tail := (s.drop (version.length + 1)).toString
    guard (!version.isEmpty && version.toList.all hexChar)
    guard (tail.startsWith "." ∧ tail.length > 1)
    guard (tail.toList.all fun c => c.isAlphanum || "-._~!$&'()*+,;=:".contains c)
    return s.toLower
  let parts ← match s.splitOn "::" with
    | [x] => groups x true
    | [x,y] => do
      let left ← groups x false
      let right ← groups y true
      guard (left.length + right.length < 8)
      pure <| left ++ List.replicate (8 - left.length - right.length) "0000" ++ right
    | _ => none
  guard (parts.length = 8)
  return String.intercalate ":" parts

/-- Preserve registered names, expand IPv6, and fold IPvFuture case. Never resolve DNS. -/
def authority (name : String) : Option String := do
  guard (name.length ≤ 128 ∧ name.toList.all (fun c => c.toNat < 128))
  if name.startsWith "[" && name.endsWith "]" then
    return "[" ++ (← literal ((name.drop 1).dropEnd 1).toString) ++ "]"
  guard (name.toList.all fun c => c.isLower || c.isDigit || "-._~".contains c)
  return name

/-- Missing deployment data, explicit none and a possibly invalid name are distinct inputs. -/
inductive Locality where
  /-- Absent declaration. -/
  | missing
  /-- Explicit absence of a substitution. -/
  | explicitNone
  /-- Declared name subject to validation. -/
  | named (name : String)
  deriving DecidableEq, Repr

/-- Canonical locality. Empty is the unique representation of explicit none after validation. -/
def context : Locality → Option String
  | .missing => none
  | .explicitNone => some ""
  | .named s => if s.isEmpty then none else authority s

/-- The local authority configured for a role by deployment, kept separate from the mandatory
locality declaration (`req~wire-e2e-data-id-setup-authority-context-checked~2`). -/
inductive Configured where
  /-- The role is genuinely configured with no local authority name; this maps to `none`. -/
  | unconfigured
  /-- A configured name, subject to validation; an invalid name is never treated as absence. -/
  | name (value : String)
  deriving DecidableEq, Repr

/-- Configuration-side comparison value in the domain of `context`: the empty string is the
distinguished `none`; an empty, invalid or uncanonicalizable configured name is `none` here,
meaning invalid. -/
def Configured.context : Configured → Option String
  | .unconfigured => some ""
  | .name s => if s.isEmpty then none else authority s

/-- Read a legacy locality value as a configuration: absence and explicit none are both an
unconfigured role, a name is a configured name. -/
def Configured.ofLocality : Locality → Configured
  | .missing | .explicitNone => .unconfigured
  | .named s => .name s

/-- Keep raw spelling and signed fields intact until admission and range checks. -/
structure RawSource where
  /-- Authority component. -/
  authority : String
  /-- Entity type identifier. -/
  typeId : Int
  /-- Concrete instance. -/
  instanceId : Int
  /-- Major version. -/
  major : Int
  /-- Resource identifier. -/
  resource : Int
  deriving DecidableEq, Repr

private def normalize (ctx : String) (s : RawSource) : Option Canonical := do
  let name ← authority s.authority
  guard (0 ≤ s.typeId ∧ 1 ≤ s.instanceId ∧ 0 ≤ s.major ∧ 0 ≤ s.resource)
  return ⟨if name.isEmpty then ctx else name, s.typeId.toNat, s.instanceId.toNat,
    s.major.toNat, s.resource.toNat⟩

/-- Route fields are constant for this method, including the applicable fixed sink only. A
response key omits fixed sink (`none`) and service identity, so two services share one response
key when their method (`resource`) and all remaining `RouteKey` fields (`kind`, `sink`, and
`locality`) agree; differing localities yield distinct keys. The key is a projection, never a
receiving-route identity: refusal totals are stored per tied plan (`Rpc.Ledger`), not per
key. -/
structure RouteKey where
  /-- Profile message kind. -/
  kind : UMessageType
  /-- Method or topic number. -/
  resource : Nat
  /-- Applicable fixed destination only. -/
  sink : Option RawSource
  /-- Explicit local completion rule. -/
  locality : Locality
  deriving DecidableEq, Repr

/-- The receive domain allows individually valid differing resource numbers. -/
def tuple (k : RouteKey) (s : RawSource) : Option Bytes := do
  let ctx ← context k.locality
  let src ← normalize ctx s
  let sink ← k.sink.mapM (normalize ctx)
  canonicalTuple k.kind src k.resource sink

/-- Derive the numerical ID from these exact canonical bytes. -/
def deriveID (k : RouteKey) (s : RawSource) : Option Nat :=
  (tuple k s).map fun bs => readBE ((sha256 bs).take 4)

/-- One sending role and the locality declared by that role for these exact route fields. -/
structure Relation where
  /-- Sending role label. -/
  role : String
  /-- Uncompleted sender metadata. -/
  sender : RawSource
  /-- Role-specific declaration. -/
  key : RouteKey
  /-- Independently configured authority at this sender. -/
  configured : Configured
  deriving DecidableEq, Repr

/-- An empty source or applicable fixed sink requires exact pre-substitution membership. -/
def required (k : RouteKey) (s : RawSource) : Bool :=
  s.authority.isEmpty || k.sink.any (fun dest => dest.authority.isEmpty)

/-- Receiver configuration binds an ordered sender set to a single method or topic. -/
structure Plan where
  /-- Receiver declaration. -/
  key : RouteKey
  /-- Relations for this route only. -/
  senders : List Relation
  /-- Configured receiver authority, independent of the route declaration. -/
  configured : Configured
  deriving Repr, DecidableEq

/-- Named failures distinguish malformed declarations, conflicting roles and collisions. -/
inductive Problem where
  /-- No declaration. -/
  | missingLocality
  /-- Invalid locality spelling. -/
  | invalidLocality
  /-- Invalid configured local authority, never read as intentional absence. -/
  | invalidConfiguration
  /-- Configured and declared contexts disagree. -/
  | authorityMismatch
  /-- Canonical locality differs across roles. -/
  | localityConflict
  /-- Route fields disagree. -/
  | routeMismatch
  /-- Wrong route resource. -/
  | incoherentResource
  /-- Invalid derivation input or route key. -/
  | invalidTuple
  /-- Duplicate raw source. -/
  | duplicateSender
  /-- Numerical ID already assigned. -/
  | collision
  deriving DecidableEq, Repr

/-- The failing route and role, with the offending sender and every declared raw sender affected
by the refusal. A shared receiver fault retains every affected declared sender in declaration
order (empty when `p.senders = []`); a single-relation fault retains `[r.sender]`. -/
structure Issue where
  /-- Receiving route. -/
  route : RouteKey
  /-- Receiver or named sending role. -/
  role : String
  /-- First or offending raw sender (`none` for a receiver fault with zero affected senders). -/
  sender : Option RawSource
  /-- Refusal by name. -/
  problem : Problem
  /-- Every declared raw sender affected by this refusal. -/
  affectedSenders : List RawSource := []
  deriving DecidableEq, Repr

/-- Validate route kind, resource range and fixed-sink applicability independently of whether
any sender relations are present. -/
def validRouteKey (k : RouteKey) : Bool :=
  let topic := fun n => decide (0x8000 ≤ n ∧ n < 0xffff)
  let method := fun n => decide (1 ≤ n ∧ n ≤ 0x7fff)
  match context k.locality with
  | none => false
  | some ctx =>
    match k.kind, k.sink with
    | .publish, none => topic k.resource
    | .response, none => method k.resource
    | .notification, some dest =>
      topic k.resource &&
      match normalize ctx dest with
      | some c => (uriBytes c).isSome && decide (c.resource = 0)
      | none => false
    | .request, some dest =>
      method k.resource &&
      match normalize ctx dest with
      | some c => (uriBytes c).isSome && method c.resource && decide (c.resource = k.resource)
      | none => false
    | _, _ => false

/-- Setup authority-context check for one role
(`req~wire-e2e-data-id-setup-authority-context-checked~2`).
Declaration completeness and validity come first; then the configured value is validated; the
two comparison values agree exactly when equal: `none` with explicit `none`, `N` with `N`. -/
def authorityAgreement (c : Configured) (d : Locality) : Except Problem Bool :=
  if d = .missing then .error .missingLocality
  else match context d with
    | none => .error .invalidLocality
    | some declared => match c.context with
      | none => .error .invalidConfiguration
      | some configured => .ok (configured == declared)

/-- Declared raw senders on `p` whose derivation requires empty-authority completion. -/
def emptyAuthoritySenders (p : Plan) : List RawSource :=
  (p.senders.filter (fun rel => required p.key rel.sender)).map Relation.sender

/-- Compare complete canonical authority values on exactly the empty-input relations. -/
def checkRelation (p : Plan) (r : Relation) : Except Issue Nat := do
  let bad := fun why => Issue.mk p.key r.role (some r.sender) why [r.sender]
  let recInvalid :=
    let xs := p.senders.map Relation.sender
    let affected := if r.sender ∈ xs then xs else r.sender :: xs
    Issue.mk p.key "receiver" (some r.sender) .invalidLocality affected
  let receiverAuth := fun why =>
    let xs := emptyAuthoritySenders p
    let affected := if r.sender ∈ xs then xs else r.sender :: xs
    Issue.mk p.key "receiver" (some r.sender) why affected
  if {r.key with locality := p.key.locality} ≠ p.key then throw (bad .routeMismatch)
  if r.key.locality = .missing then throw (bad .missingLocality)
  let some peer := context r.key.locality | throw (bad .invalidLocality)
  let some here := context p.key.locality | throw recInvalid
  if required p.key r.sender then
    match authorityAgreement p.configured p.key.locality with
    | .error why => throw (receiverAuth why)
    | .ok false => throw (receiverAuth .authorityMismatch)
    | .ok true => pure ()
    match authorityAgreement r.configured r.key.locality with
    | .error why => throw (bad why)
    | .ok false => throw (bad .authorityMismatch)
    | .ok true => pure ()
    if peer ≠ here then throw (bad .localityConflict)
  let resource := if p.key.kind == .request then (p.key.sink.map RawSource.resource).getD 0
    else r.sender.resource
  if resource ≠ p.key.resource then throw (bad .incoherentResource)
  let some id := deriveID r.key r.sender | throw (bad .invalidTuple)
  return id

/-- Accumulate names and numerical IDs in declaration order, refusing the first conflict. -/
def collectIDs (p : Plan) (seen : List RawSource) (ids : List Nat) :
    List Relation → Except Issue (List Nat)
  | [] => .ok ids.reverse
  | r :: rs => do
    let bad := fun why => Issue.mk p.key r.role (some r.sender) why [r.sender]
    let n ← checkRelation p r
    if r.sender ∈ seen then throw (bad .duplicateSender)
    if n ∈ ids then throw (bad .collision)
    collectIDs p (r.sender :: seen) (n :: ids) rs

/-- Validate receiver locality, route key (kind, range, fixed-sink applicability), and
receiver authority agreement whenever the applicable fixed sink has an empty authority, BEFORE
iterating sender relations, so empty sender lists cannot skip receiver checks and shared
receiver faults retain every affected declared sender. -/
def validate (p : Plan) : Except Issue (List Nat) :=
  let allSenders := p.senders.map Relation.sender
  let receiver := fun why =>
    Issue.mk p.key "receiver" (p.senders.head?.map Relation.sender) why allSenders
  if p.key.locality = .missing then .error (receiver .missingLocality)
  else if (context p.key.locality).isNone then .error (receiver .invalidLocality)
  else if !validRouteKey p.key then .error (receiver .invalidTuple)
  else if p.key.sink.any (fun dest => dest.authority.isEmpty) then
    match authorityAgreement p.configured p.key.locality with
    | .error why => .error (receiver why)
    | .ok false => .error (receiver .authorityMismatch)
    | .ok true => collectIDs p [] [] p.senders
  else collectIDs p [] [] p.senders

/-- An enabled route binds the validated plan to its exact list of IDs. -/
structure Enabled (p : Plan) where
  /-- Numerical checks never consult other methods. -/
  ids : List Nat
  /-- Preserve validation evidence under use. -/
  valid : validate p = .ok ids

/-- Reject with full context before enabling the table. -/
def enable (p : Plan) : Except Issue (Enabled p) :=
  match h : validate p with
  | .error why => .error why
  | .ok ids => .ok ⟨ids,h⟩

/-- Internal projection for the byte-driven receiver. -/
def configureRoute (p : Plan) : Option (List Nat) :=
  (enable p).toOption.map Enabled.ids

/-- Exact comparison of raw structured source fields before locality completion. -/
def member (p : Plan) (s : RawSource) : Bool :=
  !required p.key s || decide (s ∈ p.senders.map Relation.sender)

/-- Record whether the expected ID was derived or admission stopped earlier. -/
inductive Admission where
  /-- Invalid route configuration. -/
  | setup
  /-- Required raw relation absent. -/
  | undeclaredSource
  /-- Tuple outside the derivation domain. -/
  | invalidMetadata
  /-- Derived and declared numbers. -/
  | bound (numbers : Numbers)
  deriving Repr, DecidableEq

/-- Operate only after envelope, metadata, peer and (for replies) tenure admission. -/
def bindSource (p : Plan) (s : RawSource) : Admission :=
  if !member p s then .undeclaredSource
  else match configureRoute p, deriveID p.key s with
    | none, _ => .setup
    | _, none => .invalidMetadata
    | some ids, some n => .bound ⟨n,ids⟩

/-- Wire refusal for a frame whose source admission bound no numbers, judged only after the
frame was found intact. A Data-ID outside every ID declared for the route's senders is an
undeclared data ID, never an identity mismatch (`req~wire-e2e-undeclared-before-mismatch~1`).
`none` leaves the caller's identity-mismatch refusal in place. -/
def unboundFault (p : Plan) (dataID : Nat) : Option Fault :=
  if (configureRoute p).any (fun ids => dataID ∉ ids) then some .undeclaredID else none

end UPProtocol.Wires.E2E
