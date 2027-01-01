-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline
import UpWireE2eCore.Witness

/-!
# Release root `UpWireE2eCoreAllProofs`

`UpWireE2eCore.Headline` proves total, panic-free refinement of every public function,
`up_core::WireEnvelope` trait method, and derived `Clone` implementation extracted from
`up-wire-e2e` against the pinned `v0.12.1` `UPProtocol.Spec` modules
(`ef16835a8a83b422f54e35fefe436079d826e693`). `UpWireE2eCore.Witness` instantiates every headline
theorem on concrete extracted values with inhabited premises.
-/
