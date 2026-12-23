-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline

/-!
# Release root `UpWireE2eCoreAllProofs`

`UpWireE2eCore.Headline` proves the 122 A01 entries in `verification/obligations.json` against the
pinned `UPProtocol.Spec` modules (`695061f8`). They cover 91 public functions and 31 non-unit derived
`Clone` implementations. `UpWireE2eCore.Witness` separately instantiates each entry. The unit
`E2eProfile1` clone has a separate identity theorem outside A01.
-/
