import Std
import UPProtocol.Spec.Prelude

/-!
# Profile 1 headers, CRC-64/XZ and checked sequence reservation

## Main definitions
Use `reserve` and `finish` for senders. `verifySerialized` covers all physical payload bytes.

## Main theorems
`single_byte_detected` and `corruption_first` concern integrity, not authentication.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (oft-sid req~wire-e2e-common-profile-v1~1, req~wire-e2e-common-crc-parameters~1,
  req~wire-e2e-common-crc-stored-big-endian~1, req~wire-e2e-common-crc-scope~1,
  req~wire-e2e-common-serialized-coverage~1, req~wire-e2e-common-corrupt-response-tuples~1,
  req~wire-e2e-common-no-truncation~1, req~wire-e2e-common-never-truncated~1,
  req~wire-e2e-common-refusal-by-name~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-length-crc-corrupt~1,
  req~wire-e2e-corrupt-first~1, req~wire-e2e-undeclared-before-mismatch~1).
-/

namespace UPProtocol.Wires

/-- One octet, with exactly eight significant bits. -/
abbrev Octet := BitVec 8

/-- Bytes in physical order, starting at offset zero. -/
abbrev Bytes := List Octet

/-- Fixed-width little-endian digits. Transmitters check range before use. -/
def writeLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => BitVec.ofNat 8 n :: writeLE w (n / 256)

/-- Recover the unsigned value of little-endian digits using unbounded arithmetic. -/
def readLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * readLE bs

/-- Fixed-width big-endian digits. -/
def writeBE (w n : Nat) : Bytes := (writeLE w n).reverse

/-- Interpret a big-endian slice of bytes. -/
def readBE (bs : Bytes) : Nat := readLE bs.reverse

namespace E2E

/-- Reflected CRC bit step. The feedback polynomial has its top bit set. -/
def bitStep (r : BitVec 64) : BitVec 64 :=
  (r >>> 1) ^^^ (if r.getLsbD 0 then 0xc96c5795d7870f42 else 0)

/-- Iterate the reflected recurrence without appending any zero octets. -/
def steps : Nat → BitVec 64 → BitVec 64
  | 0, r => r
  | n + 1, r => steps n (bitStep r)

/-- Mix a byte into the low register bits and advance eight times. -/
def feed (r : BitVec 64) (b : Octet) : BitVec 64 := steps 8 (r ^^^ b.setWidth 64)

/-- CRC-64/XZ with all-ones initialization and final complement. -/
def crc (bs : Bytes) : BitVec 64 :=
  bs.foldl feed 0xffffffffffffffff ^^^ 0xffffffffffffffff

/-- Route-selected interpretation. Publish and Notification share the topic header. -/
inductive Kind where
  /-- Publish or notification. -/
  | topic
  /-- RPC request. -/
  | request
  /-- RPC response. -/
  | response
  deriving DecidableEq, Repr

/-- Header length H includes the eight stored CRC octets. -/
def headerSize : Kind → Nat
  | .topic => 32
  | .request | .response => 48

/-- Decode one BE header field. Only used after length admission for successful reads. -/
def field (frame : Bytes) (offset width : Nat) : Nat :=
  readBE ((frame.drop offset).take width)

/-- Request counter and lexicographically ordered 80-bit incarnation, also echoed on replies. -/
structure Stamp where
  /-- Six-octet sequence number. -/
  counter : Nat
  /-- Concatenated Start and Entropy. -/
  incarnation : Nat
  deriving DecidableEq, Repr

/-- Offsets 14–23 concatenate Start and Entropy in network order. -/
def stamp (f : Bytes) : Stamp := ⟨field f 8 6, field f 14 10⟩

/-- A response binds the request's sender and stamp and matches the outer status. -/
structure Call where
  /-- Originating client Data-ID. -/
  clientID : Nat
  /-- Stamp of the outstanding request. -/
  sent : Stamp
  /-- Effective outer `commstatus` as a lossless signed 32-bit value: absence is `0`, and an
  unrecognized raw value such as `17`, `65536` or a negative number keeps its number. -/
  commstatus : Int
  deriving Repr

/-- RPC client echo check after common header verification. The protected status is compared
with the effective outer status without narrowing either side. -/
def echoes (call : Call) (f : Bytes) : Bool :=
  decide (field f 24 4 = call.clientID ∧ stamp f = call.sent ∧
    (field f 30 2 : Int) = call.commstatus)

/-- The four legal result, status and refusal-kind rows. -/
def responseTuple (result status refusal : Nat) : Bool :=
  match result with
  | 0 => decide (status = 0 ∧ refusal = 0)
  | 1 => decide (1 ≤ status ∧ status ≤ 16 ∧ refusal = 0)
  | 2 | 3 => decide (status = 10 ∧ 1 ≤ refusal ∧ refusal ≤ 7)
  | _ => false

/-- Method fields include all seven reserved bytes. Topics have no method fields. -/
def methodOK (kind : Kind) (f : Bytes) : Bool :=
  match kind with
  | .topic => true
  | .request => decide (field f 24 4 = field f 0 4 ∧ field f 28 1 = 2 ∧ field f 29 11 = 0)
  | .response => decide (field f 28 1 = 3 ∧ field f 33 7 = 0) &&
      responseTuple (field f 29 1) (field f 30 2) (field f 32 1)

/-- A typed topic/request header. Fixed widths prevent truncation of the sending fields. -/
structure Origin where
  /-- Originator Data-ID. -/
  dataID : BitVec 32
  /-- Reserved sequence number. -/
  counter : BitVec 48
  /-- Start in milliseconds. -/
  start : BitVec 48
  /-- Initialization entropy. -/
  entropy : BitVec 32

/-- Common bytes [0,24). Length denotes the entire outer payload. -/
def common (o : Origin) (extent : BitVec 32) : Bytes :=
  writeBE 4 o.dataID.toNat ++ writeBE 4 extent.toNat ++ writeBE 6 o.counter.toNat ++
    writeBE 6 o.start.toNat ++ writeBE 4 o.entropy.toNat

/-- A request adds its own Data ID, type 2, and eleven zero octets. -/
def originHeader (o : Origin) (extent : BitVec 32) (rpc : Bool) : Bytes :=
  common o extent ++
    if rpc then writeBE 4 o.dataID.toNat ++ [2] ++ List.replicate 11 0 else []

/-- Numerical CRC field from the last eight header octets. -/
def stored (kind : Kind) (f : Bytes) : Nat := field f (headerSize kind - 8) 8

/-- Early E2E faults in wire precedence order, after external membership admission. -/
inductive Fault where
  /-- Bad framing, tuple or CRC. -/
  | corrupt
  /-- Numerical ID outside the declaration. -/
  | undeclaredID
  /-- Declared number for the wrong source. -/
  | identityMismatch
  deriving DecidableEq, Repr

/-- The two numerical identity checks after metadata admission. -/
structure Numbers where
  /-- ID derived from admitted metadata. -/
  expected : Nat
  /-- Enabled numerical sender set. -/
  declared : List Nat
  deriving DecidableEq, Repr

/-- Common integrity gate on an already selected stream, including composition constraints. -/
def integrity (k : Kind) (f payload : Bytes) (row : Bool) : Bool :=
  decide (headerSize k ≤ f.length ∧ field f 4 4 = f.length) &&
    methodOK k f && row &&
    decide ((crc (f.take (headerSize k - 8) ++ payload)).toNat = stored k f)

/-- Numerical identity is evaluated only after successful framing and CRC. -/
def classifyID (n : Numbers) (dataID : Nat) : Option Fault :=
  if dataID ∉ n.declared then some .undeclaredID
  else if dataID ≠ n.expected then some .identityMismatch
  else none

/-- The contiguous composition always covers the entire suffix after H. -/
def verifySerialized (k : Kind) (n : Numbers) (f : Bytes) : Option Fault :=
  if integrity k f (f.drop (headerSize k)) true then classifyID n (field f 0 4)
  else some .corrupt

/-- Header field that failed a range or domain check before transmission
(`req~wire-e2e-common-refusal-by-name~1`). -/
inductive HeaderField where
  /-- Server/method Data-ID at offsets `[0, 4)` (`u32`). -/
  | serverDataID
  /-- Echoed client Source ID at offsets `[24, 28)` (`u32`). -/
  | clientSourceID
  /-- Echoed 48-bit request counter at offsets `[8, 14)`. -/
  | counter
  /-- Echoed 80-bit request incarnation at offsets `[14, 24)`. -/
  | incarnation
  /-- Response result octet at offset `29` (`0..3`). -/
  | result
  /-- Response status field at offsets `[30, 32)` (`0..16`, tuple-constrained). -/
  | status
  /-- Response refusal-kind octet at offset `32` (`0` ordinary, `1..7` refusal). -/
  | refusalKind
  deriving Repr, DecidableEq

/-- Named failures before and after counter consumption. -/
inductive SendError where
  /-- Data-ID exceeds u32. -/
  | dataID
  /-- Start exceeds 48 bits. -/
  | start
  /-- Entropy exceeds u32. -/
  | entropy
  /-- No representable counter remains. -/
  | exhausted
  /-- Another encode holds the slot. -/
  | overlap
  /-- Outer length exceeds u32. -/
  | extent
  /-- Inner value cannot be represented. -/
  | unrepresentable
  /-- Exhaustion at a declared writing allocation point. -/
  | allocationFailed
  /-- Inner encoding or setup failed. -/
  | encoding
  /-- No active reservation. -/
  | idle
  /-- Invalid reply fields or shape. -/
  | response
  /-- Named header field failed its width or tuple domain check before transmission. -/
  | fieldOutOfRange (field : HeaderField)
  deriving Repr, DecidableEq

/-- One sequence originator. The one-past maximum is exhaustion, never a wire value. -/
structure Sender where
  /-- Fixed role ID. -/
  dataID : BitVec 32
  /-- One sampled incarnation start. -/
  start : BitVec 48
  /-- One sampled entropy value. -/
  entropy : BitVec 32
  /-- First unused counter or exhaustion sentinel. -/
  next : Nat := 0
  /-- A reservation holds the lock. -/
  busy : Bool := false
  deriving Repr, DecidableEq

/-- Sample wall start and entropy at construction only. Check before narrowing. -/
def newSender (id start entropy : Nat) : Except SendError Sender :=
  if id ≥ 2^32 then .error .dataID
  else if start ≥ 2^48 then .error .start
  else if entropy ≥ 2^32 then .error .entropy
  else .ok ⟨.ofNat 32 id, .ofNat 48 start, .ofNat 32 entropy, 0, false⟩

/-- Linearized reservation consumes one counter, even if encoding later fails. -/
def reserve (s : Sender) : Except SendError Sender :=
  if s.busy then .error .overlap
  else if s.next ≥ 2^48 then .error .exhausted
  else .ok {s with next := s.next + 1, busy := true}

/-- The locked counter and immutable incarnation. -/
def reserved (s : Sender) : Option Origin :=
  if s.busy ∧ 0 < s.next ∧ s.next ≤ 2^48 then
    some ⟨s.dataID, .ofNat 48 (s.next - 1), s.start, s.entropy⟩
  else none

/-- Finish an in-progress contiguous encode. Absence denotes failure after consumption. -/
def finish (s : Sender) (rpc : Bool) (body : Option Bytes) : Sender × Except SendError Bytes :=
  let released := {s with busy := false}
  (released, do
    let some o := reserved s | throw .idle
    let some bytes := body | throw .encoding
    let p := (if rpc then 48 else 32) + bytes.length
    if p ≥ 2^32 then throw .extent
    let front := originHeader o (.ofNat 32 p) rpc
    return front ++ writeBE 8 (crc (front ++ bytes)).toNat ++ bytes)

/-- Response row and echo inputs. Servers have no sending counter on this path. -/
structure Reply where
  /-- Server method ID. -/
  server : Nat
  /-- Echoed request Data-ID. -/
  client : Nat
  /-- Echoed request stamp. -/
  sent : Stamp
  /-- Method result octet. -/
  result : Nat
  /-- Ordinary or refusal status. -/
  status : UCode
  /-- Kind octet, zero for ordinary responses. -/
  refusal : Nat
  deriving DecidableEq, Repr

/-- Validate response `(result, status, refusal)` components individually by name before
encoding, refusing out-of-range or cross-row values without truncation. -/
def checkResponseFields (result status refusal : Nat) : Except SendError Unit :=
  match result with
  | 0 =>
    if status ≠ 0 then .error (.fieldOutOfRange .status)
    else if refusal ≠ 0 then .error (.fieldOutOfRange .refusalKind)
    else .ok ()
  | 1 =>
    if !(1 ≤ status ∧ status ≤ 16) then .error (.fieldOutOfRange .status)
    else if refusal ≠ 0 then .error (.fieldOutOfRange .refusalKind)
    else .ok ()
  | 2 | 3 =>
    if status ≠ 10 then .error (.fieldOutOfRange .status)
    else if !(1 ≤ refusal ∧ refusal ≤ 7) then .error (.fieldOutOfRange .refusalKind)
    else .ok ()
  | _ => .error (.fieldOutOfRange .result)

/-- The shared named validation of one reply's `(result, status, refusal)` tuple
(`req~wire-e2e-common-refusal-by-name~1`). Every response producer runs it after setup and
route-kind checks and before dispatching on the body, so an illegal tuple component is refused
under its own name rather than as a generic body mismatch. -/
def Reply.checkFields (r : Reply) : Except SendError Unit :=
  checkResponseFields r.result r.status.toNat r.refusal

/-- Checked method prefix through the last reserved byte. Every out-of-range header field
or illegal response-tuple component is refused by name without truncation. -/
def replyHeader (r : Reply) (extent : Nat) : Except SendError Bytes := do
  if extent ≥ 2^32 then throw .extent
  if r.server ≥ 2^32 then throw (.fieldOutOfRange .serverDataID)
  if r.client ≥ 2^32 then throw (.fieldOutOfRange .clientSourceID)
  if r.sent.counter ≥ 2^48 then throw (.fieldOutOfRange .counter)
  if r.sent.incarnation ≥ 2^80 then throw (.fieldOutOfRange .incarnation)
  r.checkFields
  return writeBE 4 r.server ++ writeBE 4 extent ++ writeBE 6 r.sent.counter ++
    writeBE 10 r.sent.incarnation ++ writeBE 4 r.client ++ [3, .ofNat 8 r.result] ++
    writeBE 2 r.status.toNat ++ [.ofNat 8 r.refusal] ++ List.replicate 7 0

end E2E
end UPProtocol.Wires
