<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-e2e-rust (proven from scratch)

End-to-End Protection Profile 1 for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
CRC-64/XZ, bounded SHA-256, canonical Data-ID derivation with RFC 3986 / uProtocol authority
validation, 32/48-byte big-endian headers, 64-position replay windows, and an `E2eEnvelope`
adapter implementing `up_core::WireEnvelope` for direct composition with
`up_core::wire::{encode_framed, decode_framed}`. It depends one way on the wire-format-agnostic
`up-rust` core; `up-rust` never depends on this repository.

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

No qualified toolchain build, ECU silicon, or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-e2e`: Rust Edition 2021, MSRV 1.89 (toolchain `1.100.1` in `rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, `dead_code`/`unreachable_pub`/`clippy::cast_*` denied, its own `Cargo.lock`. Its only dependency is `up-core`, pinned to a full `up-rust` commit. |
| `proofs/` | Lean 4 (`v4.36.0`) refinement proofs of the stock Charon/Aeneas extraction (`UpWireE2e`) against live pinned `up-spec-lean4` `v0.12.1` (`proofs/SPEC_PIN.json`), with `autoImplicit = false` and `relaxedAutoImplicit = false`, plus the standalone `up-wire-e2e-drt` Lean 4 DRT oracle (`proofs/drt/Drt.lean`, outside `UpWireE2eCoreAllProofs` and `defaultTargets`). |
| `verification/` | Bare-metal `probe.rs` and `smoke.rs` entrypoints (`verification/elf/`) audited by `up-elf-check` across all 5 embedded targets under a `4096 B` stack budget (`QEMU_EMULATED_ONLY`), and the standalone zero-third-party-dep Rust-vs-Lean DRT diagnostic lane (`verification/diagnostics/drt/`). |
| `.github/workflows/ci.yml` | Stock Rust + 5-ISA ELF/QEMU CI via `up-verify-harness/rust-stock.yml`, Lean proof verification (`lake --no-cache --wfail build`, `up-lean-check`, `nanoda_bin`, `lake check --paranoid`), and live Rust-vs-Lean DRT cross-checking. |

## Use

A sender builds a checked `SequenceStamp` and seals a header with `E2eProfile1::protect_origin` or
`protect_reply`, or wraps the operation in `E2eEnvelope` to compose directly with
`up_core::wire::encode_framed` and `decode_framed`. A receiver keeps one `ReplayWindow` per sender
and calls `admit`, which verifies the frame before touching the window and returns the payload
borrowed from the frame.
[`tests/caller_workflows.rs`](safety-core/crates/up-wire-e2e/tests/caller_workflows.rs) shows
end-to-end caller workflows including framed `WireEnvelope` round-trips.

## Verification

CI runs stock tools only:

* **Rust (`rust-stock.yml`):** `rustfmt --check`, `cargo clippy --locked --all-targets -- -D warnings`
  (default and `--no-default-features`), `cargo test --locked`, `cargo doc --no-deps` with
  `-D warnings`, `cargo deny --locked --config deny.toml check`, and 5-ISA bare-metal
  `up-elf-check` (`thumbv7em`, `riscv32imac`, `aarch64`, `armv7r`, `armv8r`) with `4096 B` stack
  budget and QEMU smoke execution (`QEMU_EMULATED_ONLY`).
* **Lean (`lean` job):** verifies `proofs/SPEC_PIN.json` against the checked-out `up-spec-lean4`
  `v0.12.1` commit, builds `UpWireE2eCoreAllProofs` and `UpWireE2eCore.Witness` with
  `lake --no-cache --wfail build`, audits proof coverage and soundness with `up-lean-check proofs`,
  replays all exported roots in `nanoda_bin` (`unpermitted_axiom_hard_error: true`), runs
  `lake check --from-export ... --paranoid`, and builds/executes the standalone Rust-vs-Lean DRT
  oracle (`lake --no-cache --wfail build up-wire-e2e-drt` +
  `UP_WIRE_E2E_DRT_REQUIRE=1 cargo +1.100.1 test --manifest-path verification/diagnostics/drt/Cargo.toml --locked -- --include-ignored`,
  660 deterministic vectors plus comparator and live-oracle negative controls).
