-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline
import UpWireE2eCore.Witness

/-!
# Release root `UpWireE2eCoreAllProofs`

`UpWireE2eCore.Headline` proves total, panic-free refinement of every public function,
`up_core::WireEnvelope` trait method, and derived `Clone` implementation extracted from
`up-wire-e2e` against the pinned `v0.12.0` `UPProtocol.Spec` modules
(`6cf520378b293f505533ab382689bcccaa2a30d8`). `UpWireE2eCore.Witness` instantiates every headline
theorem on concrete extracted values with inhabited premises.
-/
