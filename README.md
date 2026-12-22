<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-e2e-rust (proven from scratch)

End-to-End Protection Profile 1 for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
CRC-64/XZ, the canonical Data-ID, 32/48-byte big-endian headers and the 64-position replay
window, grown slice by slice with machine-checked evidence. It depends one way on the
wire-format-agnostic `up-rust` core; `up-rust` never depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** No qualified
toolchain build, ECU silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-e2e`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, no external dependencies, its own `Cargo.lock`. Allocation-free Profile 1 framing, verification and replay protection. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification. |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with a production mutant, and a target ELF audit with
QEMU smoke runs.
