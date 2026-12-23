<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-e2e-rust (proven from scratch)

End-to-End Protection Profile 1 for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
CRC-64/XZ, the canonical Data-ID, 32/48-byte big-endian headers and the 64-position replay
window, grown slice by slice with machine-checked evidence. It depends one way on the
wire-format-agnostic `up-rust` core; `up-rust` never depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** Emulation evidence is
`QEMU_EMULATED_ONLY` and `PRODUCT_QUALIFICATION_PASS = false`. No qualified toolchain build, ECU
silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-e2e`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, its own `Cargo.lock`. Its only dependency is `up-core`, pinned to a full `up-rust` commit. Allocation-free Profile 1 framing, verification and replay protection. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification. |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Use

A sender builds a checked `SequenceStamp` and seals a header with `E2eProfile1::protect_origin` or
`protect_reply`. A receiver keeps one `ReplayWindow` per sender and calls `admit`, which verifies
the frame before it touches the window and returns the payload borrowed from the frame.
[`tests/caller_workflows.rs`](safety-core/crates/up-wire-e2e/tests/caller_workflows.rs) shows five
complete callers.

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with the primary production mutant (`oracle/mutant.patch`),
and a target ELF audit with QEMU smoke runs (`QEMU_EMULATED_ONLY` on Thumb-2 and RV32; no Armv8-R
emulation claimed). Five additional production mutants live alongside `oracle/mutant.patch` and are
checked as supplemental field-aware runs.
