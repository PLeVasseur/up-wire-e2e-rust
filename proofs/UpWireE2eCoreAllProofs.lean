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

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpWireE2eContract.lean` directly from `UpWireE2eCore.Headline`, without
importing `UpWireE2eContract` or introducing any `sorry` into `UpWireE2eCoreAllProofs`. -/
namespace UpWireE2eContract

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires
open UpWireE2eCore

section Checksum

theorem crc64xz_compute_refines (bs : Slice U8) :
    ∃ r, checksum.Crc64Xz.impl.compute bs = ok r ∧
      r.bv = E2E.crc (oct bs) ∧ UInt64.ofBitVec r.bv = Safety.crc (absBytes bs) :=
  UpWireE2eCore.Headline.crc64xz_compute_refines bs

theorem crc64xz_compute_pair_refines (h t : Slice U8) :
    ∃ r, checksum.Crc64Xz.impl.compute_pair h t = ok r ∧ r.bv = E2E.crc (oct h ++ oct t) :=
  UpWireE2eCore.Headline.crc64xz_compute_pair_refines h t

theorem crc64block_seal_refines (h p : Slice U8) :
    ∃ b, checksum.Crc64Block.impl.seal h p = ok b ∧
      absBlock b = Safety.sealBlock (absBytes h) (absBytes p) :=
  UpWireE2eCore.Headline.crc64block_seal_refines h p

theorem crc64block_verify_refines (b : checksum.Crc64Block) :
    ∃ okb, checksum.Crc64Block.impl.verify b = ok okb ∧
      okb = decide (Safety.crc (Safety.covered (absBlock b)) = (absBlock b).tag) :=
  UpWireE2eCore.Headline.crc64block_verify_refines b

theorem sha256_refines (bs : Slice U8) :
    ∃ r, checksum.sha256 bs = ok r ∧
      if bs.val.length ≤ checksum.SHA256_MAX_BYTES.val then
        ∃ d, r = some d ∧ octA d = E2E.sha256 (oct bs)
      else r = none :=
  UpWireE2eCore.Headline.sha256_refines bs

end Checksum

section DataId

theorem canonical_endpoint_encode_bytes_refines (c : data_id.CanonicalEndpoint) :
    ∃ r, data_id.CanonicalEndpoint.impl.encode_bytes c = ok r ∧
      match r with
      | .Ok x => EncodedWF x ∧ CanonicalAuthorityBytes (oct c.authority) ∧
          ∀ u, CanonOf c u → E2E.uriBytes u = some (absEncoded x)
      | .Err e => EndpointCause c e ∧
          (CanonicalAuthorityBytes (oct c.authority) →
            ∀ u, CanonOf c u → E2E.uriBytes u = none) :=
  UpWireE2eCore.Headline.canonical_endpoint_encode_bytes_refines c

theorem data_id_from_digest_refines (digest : Array U8 32#usize) :
    ∃ d, data_id.DataId.impl.from_digest digest = ok d ∧
      d.raw.val = readBE ((octA digest).take 4) ∧
      d.raw.val = E2E.idPrefix (BitVec.ofNat 256 (readBE (octA digest))) :=
  UpWireE2eCore.Headline.data_id_from_digest_refines digest

theorem data_id_derive_publish_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_publish src route = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .publish srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .publish src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .publish srcU route.val none = none) :=
  UpWireE2eCore.Headline.data_id_derive_publish_refines src route srcU hs

theorem data_id_derive_request_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_request src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .request srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .request src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .request srcU route.val (some sinkU) = none) :=
  UpWireE2eCore.Headline.data_id_derive_request_refines src route sink srcU sinkU hs hk

theorem data_id_derive_response_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (srcU : E2E.Canonical)
    (hs : CanonOf src srcU) :
    ∃ r, data_id.DataId.impl.derive_response src route = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .response srcU route.val none).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src none
      | .Err e => BuildCause .response src route.val none e ∧
          (AuthValid src none → E2E.canonicalTuple .response srcU route.val none = none) :=
  UpWireE2eCore.Headline.data_id_derive_response_refines src route srcU hs

theorem data_id_derive_notification_refines (src : data_id.CanonicalEndpoint) (route : U16)
    (sink : data_id.CanonicalEndpoint) (srcU sinkU : E2E.Canonical)
    (hs : CanonOf src srcU) (hk : CanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_notification src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple .notification srcU route.val (some sinkU)).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src (some sink)
      | .Err e => BuildCause .notification src route.val (some sink) e ∧
          (AuthValid src (some sink) →
            E2E.canonicalTuple .notification srcU route.val (some sinkU) = none) :=
  UpWireE2eCore.Headline.data_id_derive_notification_refines src route sink srcU sinkU hs hk

theorem data_id_derive_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U16) (sink : Option data_id.CanonicalEndpoint) (srcU : E2E.Canonical)
    (sinkU : Option E2E.Canonical) (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataId.impl.derive_from_wire_tag tag src route sink = ok r ∧
      match r with
      | .Ok d => (E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU).map
          (fun bs => readBE ((E2E.sha256 bs).take 4)) = some d.raw.val ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink →
            E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = none) :=
  UpWireE2eCore.Headline.data_id_derive_from_wire_tag_refines tag src route sink srcU sinkU hs hk

theorem data_id_tuple_from_wire_tag_refines (tag : U8) (src : data_id.CanonicalEndpoint)
    (route : U16) (sink : Option data_id.CanonicalEndpoint) (srcU : E2E.Canonical)
    (sinkU : Option E2E.Canonical) (hs : CanonOf src srcU) (hk : OptCanonOf sink sinkU) :
    ∃ r, data_id.DataIdTuple.impl.from_wire_tag tag src route sink = ok r ∧
      match r with
      | .Ok t => E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = some (absTuple t) ∧
          TupleWF t ∧ AuthValid src sink
      | .Err e => BuildCause (absWireTag tag) src route.val sink e ∧
          (AuthValid src sink →
            E2E.canonicalTuple (absWireTag tag) srcU route.val sinkU = none) :=
  UpWireE2eCore.Headline.data_id_tuple_from_wire_tag_refines tag src route sink srcU sinkU hs hk

theorem data_id_tuple_derive_id_refines (t : data_id.DataIdTuple) :
    ∃ r, data_id.DataIdTuple.impl.derive_id t = ok r ∧
      (TupleWF t → r.raw.val = readBE ((E2E.sha256 (absTuple t)).take 4)) :=
  UpWireE2eCore.Headline.data_id_tuple_derive_id_refines t

end DataId

section Profile1

theorem e2e_profile1_check_integrity_refines (k : profile1.FrameKind) (c : profile1.CoveredFrame) :
    ∃ r, profile1.E2eProfile1.impl.check_integrity k c = ok r ∧
      match r with
      | .Ok () => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = true
      | .Err e => E2E.integrity (absFrameKind k) (oct c.frame) (oct c.payload) true = false ∧
          absFault? e = some .corrupt :=
  UpWireE2eCore.Headline.e2e_profile1_check_integrity_refines k c

theorem e2e_profile1_classify_id_refines (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (wire_id : data_id.DataId) :
    ∃ r, profile1.E2eProfile1.impl.classify_id expected declared wire_id = ok r ∧
      match r with
      | .Ok () => E2E.classifyID (absNumbers expected declared) wire_id.raw.val = none
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.classifyID (absNumbers expected declared) wire_id.raw.val = some fault :=
  UpWireE2eCore.Headline.e2e_profile1_classify_id_refines expected declared wire_id

theorem e2e_profile1_verify_serialized_refines (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.verify_serialized k expected declared f = ok r ∧
      match r with
      | .Ok v =>
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = none ∧
          v.frame_octets = f ∧ v.header_kind = k ∧ VerifiedWF v
      | .Err e => ∃ fault, absFault? e = some fault ∧
          E2E.verifySerialized (absFrameKind k) (absNumbers expected declared) (oct f) = some fault :=
  UpWireE2eCore.Headline.e2e_profile1_verify_serialized_refines k expected declared f

theorem e2e_profile1_protect_origin_refines (kind : profile1.OriginKind) (origin_id : data_id.DataId)
    (s : stamp.SequenceStamp) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_origin kind origin_id s payload = ok r ∧
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat :=
  UpWireE2eCore.Headline.e2e_profile1_protect_origin_refines kind origin_id s payload

theorem e2e_profile1_protect_reply_refines (reply : response.ReplyDescriptor) (payload : Slice U8) :
    ∃ r, profile1.E2eProfile1.impl.protect_reply reply payload = ok r ∧
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph = front ++ writeBE 8 (E2E.crc (front ++ oct payload)).toNat) :=
  UpWireE2eCore.Headline.e2e_profile1_protect_reply_refines reply payload

theorem verified_payload_payload_refines (v : profile1.VerifiedPayload) :
    ∃ s, profile1.VerifiedPayload.impl.payload v = ok s ∧
      oct s = (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind)) ∧
      (VerifiedWF v → E2E.integrity (absFrameKind v.header_kind) (oct v.frame_octets) (oct s) true = true) :=
  UpWireE2eCore.Headline.verified_payload_payload_refines v

theorem verified_payload_check_echo_refines (v : profile1.VerifiedPayload)
    (e : response.ReplyExpectation) :
    ∃ r, profile1.VerifiedPayload.impl.check_echo v e = ok r ∧
      match r with
      | .Ok () => v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧ E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c :=
  UpWireE2eCore.Headline.verified_payload_check_echo_refines v e

theorem response_fields_decode_refines (f : response.ResponseFields) :
    ∃ r, response.ResponseFields.impl.decode f = ok r ∧
      match r with
      | .Ok o => E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .ok () ∧
          outcomeRow o = rowOf f ∧ OutcomeWF o
      | .Err e => ∃ se, absSendError? e = some se ∧
          E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .error se :=
  UpWireE2eCore.Headline.response_fields_decode_refines f

theorem e2e_profile1_check_integrity_spans_refines (k : profile1.FrameKind) (f : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.check_integrity_spans k f spans = ok r ∧
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok () =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true
      | .Err e =>
          (spansValid payload 0 spans.val = false ∨
            E2E.integrity (absFrameKind k) (oct f) covered true = false) ∧
          absFault? e = some .corrupt :=
  UpWireE2eCore.Headline.e2e_profile1_check_integrity_spans_refines k f spans

theorem e2e_profile1_verify_spans_refines (k : profile1.FrameKind) (expected : data_id.DataId)
    (declared : Slice data_id.DataId) (f : Slice U8) (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.verify_spans k expected declared f spans = ok r ∧
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok v =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true ∧
          E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4) = none ∧
          v.frame_octets = f ∧ v.covered_spans = spans ∧ v.header_kind = k ∧ VerifiedSpansWF v
      | .Err e =>
          ∃ fault, absFault? e = some fault ∧
            (if spansValid payload 0 spans.val && E2E.integrity (absFrameKind k) (oct f) covered true
             then E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4)
             else some .corrupt) = some fault :=
  UpWireE2eCore.Headline.e2e_profile1_verify_spans_refines k expected declared f spans

theorem e2e_profile1_protect_origin_spans_refines (kind : profile1.OriginKind)
    (origin_id : data_id.DataId) (s : stamp.SequenceStamp) (payload : Slice U8)
    (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.protect_origin_spans kind origin_id s payload spans = ok r ∧
      let rpc := isRequest kind
      let extent := (if rpc then 48 else 32) + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧
        let front := E2E.originHeader (absOrigin origin_id s) (BitVec.ofNat 32 extent) rpc
        ph.header_kind = (if rpc then .Request else .Topic) ∧
        absProtectedHeader ph =
          front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat :=
  UpWireE2eCore.Headline.e2e_profile1_protect_origin_spans_refines kind origin_id s payload spans

theorem e2e_profile1_protect_reply_spans_refines (reply : response.ReplyDescriptor)
    (payload : Slice U8) (spans : Slice profile1.CoveredSpan) :
    ∃ r, profile1.E2eProfile1.impl.protect_reply_spans reply payload spans = ok r ∧
      let extent := 48 + payload.val.length
      if extent ≥ 2 ^ 32 then r = .Err .ExtentOverflow
      else if spansValid (oct payload) 0 spans.val = false then r = .Err .InvalidSpan
      else ∃ ph, r = .Ok ph ∧ ph.header_kind = .Response ∧
        (ReplyWF reply → ∃ front, E2E.replyHeader (absReply reply) extent = .ok front ∧
          absProtectedHeader ph =
            front ++ writeBE 8 (E2E.crc (front ++ coveredSpansBytes (oct payload) spans.val)).toNat) :=
  UpWireE2eCore.Headline.e2e_profile1_protect_reply_spans_refines reply payload spans

end Profile1

section Replay

theorem replay_window_start_refines (c : stamp.SequenceCounter) :
    ∃ w, replay.ReplayWindow.impl.start c = ok w ∧
      (absWindow w = Replay.start c.raw.val ∧ (CounterWF c → WindowWF w)) :=
  UpWireE2eCore.Headline.replay_window_start_refines c

theorem replay_window_judge_refines (w : replay.ReplayWindow) (route : replay.ReplayRoute)
    (c : stamp.SequenceCounter) :
    ∃ p, replay.ReplayWindow.impl.judge w route c = ok p ∧
      absJudgment p.1 p.2 = Replay.judge (absRoute route) (absWindow w) c.raw.val ∧
      p.2.epoch_floor = w.epoch_floor ∧ w.high_water.val ≤ p.2.high_water.val ∧
      (∀ e, p.1 = .Err e → p.2.high_water = w.high_water ∧ (e ≠ .LateTopic → p.2 = w)) ∧
      (WindowWF w → CounterWF c → WindowWF p.2) :=
  UpWireE2eCore.Headline.replay_window_judge_refines w route c

theorem replay_window_admit_refines (w : replay.ReplayWindow) (slot : replay.SlotExpectation)
    (frame : Slice U8) :
    ∃ p, replay.ReplayWindow.impl.admit w slot frame = ok p ∧
      (match E2E.verifySerialized (absRoute slot.route).kind (absNumbers slot.source_id slot.declared) (oct frame) with
       | some fault => p.2 = w ∧ ∃ e, p.1 = .Err (.Frame e) ∧ absFault? e = some fault
       | none =>
         if (E2E.stamp (oct frame)).incarnation ≠ slot.incarnation.raw.val then
           p.2 = w ∧ ∃ i, p.1 = .Err (.OtherIncarnation i) ∧ i.raw.val = (E2E.stamp (oct frame)).incarnation
         else
           let j := Replay.judge (absRoute slot.route) (absWindow w) (E2E.stamp (oct frame)).counter
           absWindow p.2 = j.window ∧
           match j.refusal with
           | some c => ∃ e, p.1 = .Err (.Replay e) ∧ absRefusal e = c
           | none => ∃ a, p.1 = .Ok a ∧ a.verified_frame.frame_octets = frame ∧
               absFrameKind a.verified_frame.header_kind = (absRoute slot.route).kind ∧
               a.window_delivery.lost.val = j.lost ∧ a.window_delivery.gap = j.gap) ∧
      (∀ e, p.1 = .Err e → p.2.epoch_floor = w.epoch_floor ∧ p.2.high_water = w.high_water ∧
        (e ≠ .Replay .LateTopic → p.2 = w)) ∧
      (WindowWF w → WindowWF p.2) :=
  UpWireE2eCore.Headline.replay_window_admit_refines w slot frame

theorem replay_window_apply_history_refines (w : replay.ReplayWindow)
    (route : replay.ReplayRoute) (xs : Slice stamp.SequenceCounter) :
    ∃ w', replay.ReplayWindow.impl.apply_history w route xs = ok w' ∧
      absWindow w' = Replay.history (absRoute route) (absWindow w) (xs.val.map fun c => c.raw.val) ∧
      w.high_water.val ≤ w'.high_water.val ∧
      w'.epoch_floor = w.epoch_floor :=
  UpWireE2eCore.Headline.replay_window_apply_history_refines w route xs

end Replay

section Envelope

theorem e2e_envelope_wire_header_len_refines (env : envelope.E2eEnvelope) :
    ∃ n, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.header_len env = ok n ∧
      n.val = E2E.headerSize (absModeKind env.mode) :=
  UpWireE2eCore.Headline.e2e_envelope_wire_header_len_refines env

theorem e2e_envelope_wire_trailer_len_refines (env : envelope.E2eEnvelope) :
    ∃ n, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.trailer_len env = ok n ∧
      n.val = 0 ∧
      n.val + E2E.headerSize (absModeKind env.mode) = E2E.headerSize (absModeKind env.mode) :=
  UpWireE2eCore.Headline.e2e_envelope_wire_trailer_len_refines env

theorem e2e_envelope_wire_seal_refines (env : envelope.E2eEnvelope)
    (header payload trailer : Slice U8) :
    ∃ p, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.seal env header payload trailer = ok p ∧
      SealPost env header payload trailer p.1 p.2.1 p.2.2 :=
  UpWireE2eCore.Headline.e2e_envelope_wire_seal_refines env header payload trailer

theorem e2e_envelope_wire_verify_refines (env : envelope.E2eEnvelope) (frame : Slice U8) :
    ∃ r, envelope.E2eEnvelope.Insts.Up_coreWireWireEnvelope.verify env frame = ok r ∧
      match r with
      | .Ok payload =>
          E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = none ∧
          oct payload = (oct frame).drop (E2E.headerSize (absModeKind env.mode))
      | .Err sc =>
          ∃ fault e, absFault? e = some fault ∧
            sc.raw.val = ((absErrorCode e).toNat : Int) ∧ sc.raw.val ≠ 0 ∧
            E2E.verifySerialized (absModeKind env.mode) (absEnvelopeNumbers env) (oct frame) = some fault :=
  UpWireE2eCore.Headline.e2e_envelope_wire_verify_refines env frame

end Envelope

end UpWireE2eContract
