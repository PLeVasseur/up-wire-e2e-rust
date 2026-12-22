import UPProtocol.Spec.Wires.Profile

/-!
# Protected bytes and CRC-64/XZ

## Main definitions
`bigEndian`, `number`, `crcBit`, `crcByte`, `crc`, `sealBlock` and `OctetFault` reuse the
canonical Layer 2 `UPProtocol.Wires` / `UPProtocol.Wires.E2E` big-endian and CRC-64/XZ
definitions over `UInt8` / `UInt64` views.

## Main theorems
See `Thm.Safety.Checksum` for the single-octet substitution proof derived from
`UPProtocol.Thm.Wires.Profile`.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-serialized-coverage~1`
* safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc
  `aou~seooc-e2e-undetectable-faults-accepted~1`
-/

namespace UPProtocol.Safety

/-- Fixed-width network-order encoding, delegated to canonical `Wires.writeBE`. -/
def bigEndian (width value : Nat) : List UInt8 :=
  (Wires.writeBE width value).map UInt8.ofBitVec

/-- Interpret a network-order unsigned field, delegated to canonical `Wires.readBE`. -/
def number (bytes : List UInt8) : Nat :=
  Wires.readBE (bytes.map UInt8.toBitVec)

/-- One reflected CRC-64/XZ bit, delegated to canonical `Wires.E2E.bitStep`. -/
def crcBit (r : UInt64) : UInt64 :=
  UInt64.ofBitVec (Wires.E2E.bitStep r.toBitVec)

/-- XOR one octet into the low register before eight reflected shifts, delegated to
canonical `Wires.E2E.feed`. -/
def crcByte (r : UInt64) (b : UInt8) : UInt64 :=
  UInt64.ofBitVec (Wires.E2E.feed r.toBitVec b.toBitVec)

/-- Apply initialization and final XOR exactly once, delegated to canonical `Wires.E2E.crc`. -/
def crc (bytes : List UInt8) : UInt64 :=
  UInt64.ofBitVec (Wires.E2E.crc (bytes.map UInt8.toBitVec))

/-- Decoded topic block with the eight stored CRC octets removed from coverage. -/
structure Block where
  /-- First 24 network octets. -/
  header : List UInt8
  /-- Numerical stored checksum. -/
  tag : UInt64
  /-- Wrapped serialized bytes. -/
  payload : List UInt8
  deriving DecidableEq

/-- The checked byte sequence omits the stored tag. -/
def covered (b : Block) : List UInt8 := b.header ++ b.payload

/-- The sending event precedes all observations of the frame. -/
def sealBlock (header payload : List UInt8) : Block :=
  ⟨header, crc (header ++ payload), payload⟩

/-- Serialize the tag between the first 24 bytes and the inner value. -/
def serialize (b : Block) : Array UInt8 :=
  (b.header ++ bigEndian 8 b.tag.toNat ++ b.payload).toArray

/-- One substituted octet anywhere in the covered sequence. No syndrome premise. -/
def OctetFault (before after : List UInt8) : Prop :=
  ∃ pre post x y, x ≠ y ∧ before = pre ++ x :: post ∧ after = pre ++ y :: post

end UPProtocol.Safety
