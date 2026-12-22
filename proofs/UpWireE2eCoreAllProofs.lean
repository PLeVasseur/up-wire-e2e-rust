-- SPDX-License-Identifier: Apache-2.0
import UpWireE2eCore.Headline
import UpWireE2eCore.Anchors

/-!
# Release root `UpWireE2eCoreAllProofs`

* `UpWireE2eCore.Headline`: the R2b leaf umbrella, unchanged apart from the `-impl-namespace`
  names. Every public function (73) and derived `Clone::clone` (17) of `up-wire-e2e` returns
  `ok r` without panicking and meets its full specification against the pinned
  `UPProtocol.Spec.{Prelude,Safety.Checksum,Wires.{Profile,Identity,Window}}` (`695061f8`),
  including the exact error-branch bijections of `classify_id`, `verify_serialized`,
  `check_response_fields` and `protect_reply`.
* `UpWireE2eCore.Anchors`: the spec-anchored restatements that A01 needs (see that module).

`verification/obligations.json` lists the 89 A01 obligations; `UpWireE2eCore.Witness` applies each
to concrete values.
-/
