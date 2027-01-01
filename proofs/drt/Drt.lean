-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Wires.Identity
import UPProtocol.Spec.Wires.Window
import UPProtocol.Spec.Safety.Checksum

/-!
# Executable Lean 4 DRT Oracle (`up-wire-e2e-drt`)

Standalone `lake exe` target outside `UpWireE2eCoreAllProofs` and `defaultTargets` (zero `IO` in
proof modules). Reads deterministic test vectors on stdin and emits one verdict line per vector
computed directly from live `UPProtocol.Spec.Wires.Profile`, `UPProtocol.Spec.Wires.Identity`,
`UPProtocol.Spec.Wires.Window`, and `UPProtocol.Spec.Safety.Checksum` (`up-spec-lean4` `v0.12.1`).
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Replay UPProtocol.Safety

namespace UpWireE2eDrt

private def counterBound : Nat := 2 ^ 48
private def incarnationBound : Nat := 2 ^ 80
private def extentLimit : Nat := 2 ^ 32

private def bStr (b : Bool) : String := if b then "1" else "0"

private def parseToken (tokens : Array String) (idx : Nat) : Except String String :=
  match tokens[idx]? with
  | some s => .ok s
  | none => .error s!"unexpected end of tokens at index {idx}"

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseInt (tok : String) : Except String Int :=
  match tok.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some n => .ok (-(n : Int))
    | none => .error s!"invalid int: {tok}"
  | _ =>
    match tok.toNat? with
    | some n => .ok (n : Int)
    | none => .error s!"invalid int: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def hexVal (c : Char) : Except String Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else if 65 ≤ n && n ≤ 70 then .ok (n - 55)
  else .error s!"invalid hex char: {c}"

private def parseHexLoop : List Char → Bytes → Except String Bytes
  | [], acc => .ok acc.reverse
  | [_], _ => .error "odd-length hex string"
  | c1 :: c2 :: rest, acc => do
    let hi ← hexVal c1
    let lo ← hexVal c2
    parseHexLoop rest (BitVec.ofNat 8 (hi * 16 + lo) :: acc)

private def parseHexBytes (tok : String) : Except String Bytes :=
  if tok == "-" then .ok []
  else parseHexLoop tok.toList []

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def fmtHexBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def fmtHexU8s (bs : List UInt8) : String :=
  fmtHexBytes (bs.map UInt8.toBitVec)

private def parseNatList (tokens : Array String) (start : Nat) : Except String (List Nat × Nat) := do
  let count ← parseNat (← parseToken tokens start)
  let mut idx := start + 1
  let mut out : List Nat := []
  for _ in [:count] do
    let v ← parseNat (← parseToken tokens idx)
    out := out ++ [v]
    idx := idx + 1
  return (out, idx)

private def parseKind (tok : String) : Except String E2E.Kind := do
  match ← parseNat tok with
  | 0 => .ok .topic
  | 1 => .ok .request
  | 2 => .ok .response
  | n => .error s!"invalid frame kind: {n}"

private def parseRoute (tok : String) : Except String Replay.Route := do
  match ← parseNat tok with
  | 0 => .ok .topic
  | 1 => .ok .request
  | n => .error s!"invalid replay route: {n}"

private def faultName : E2E.Fault → String
  | .corrupt => "corrupt"
  | .undeclaredID => "undeclared"
  | .identityMismatch => "mismatch"

private def faultStatus : E2E.Fault → Nat
  | .corrupt => UCode.dataLoss.toNat
  | .undeclaredID => UCode.permissionDenied.toNat
  | .identityMismatch => UCode.invalidArgument.toNat

private def causeName : Replay.Cause → String
  | .belowFloor => "below_floor"
  | .outOfWindow => "out_of_window"
  | .duplicate => "duplicate"
  | .lateTopic => "late_topic"
  | .stale => "stale"
  | .retired => "retired"
  | .older => "older"
  | .contended => "contended"
  | .undeclaredSource => "undeclared_source"
  | .early why => s!"early_{faultName why}"

private def bitmapToNat (bm : Vector Bool 64) : Nat :=
  (List.finRange 64).foldl (fun acc i => if bm[i.val] then acc + 2 ^ i.val else acc) 0

private def isSingleOctetFault (a b : Bytes) : Bool :=
  if a.length != b.length then false
  else
    let diffs := (a.zip b).foldl (fun acc p => if p.1 != p.2 then acc + 1 else acc) 0
    diffs == 1

private def fmtOutcomeRow (r s k : Nat) : Except String String :=
  match E2E.checkResponseFields r s k with
  | .ok () =>
    match r with
    | 0 => .ok s!"value:{r}:{s}:{k}"
    | 1 => .ok s!"failed:{r}:{s}:{k}"
    | 2 => .ok s!"final:{r}:{s}:{k}"
    | 3 => .ok s!"advisory:{r}:{s}:{k}"
    | _ => .error s!"unexpected legal response result {r}"
  | .error e => .error s!"illegal response row ({r},{s},{k}): {repr e}"

private def checkEchoNamed (k : E2E.Kind) (call : E2E.Call) (frame : Bytes) : Except String String := do
  let res :=
    if k != .response then "err:not_a_response"
    else if E2E.field frame 24 4 != call.clientID then "err:client_mismatch"
    else if E2E.stamp frame != call.sent then "err:stamp_mismatch"
    else if (E2E.field frame 30 2 : Int) != call.commstatus then "err:status_mismatch"
    else "ok"
  let specOk := decide (k = .response) && E2E.echoes call frame
  if (res == "ok") != specOk then
    throw s!"echo check mismatch: named={res} spec={specOk}"
  return res

private def buildOriginFrame (rpc : Bool) (originId ctr inc : Nat) (payload : Bytes) :
    Except String (Bytes × Bytes) := do
  let hdrSize := if rpc then 48 else 32
  let extent := hdrSize + payload.length
  if extent ≥ extentLimit then
    throw s!"origin extent overflow: {extent}"
  let origin : E2E.Origin :=
    ⟨BitVec.ofNat 32 originId, BitVec.ofNat 48 ctr,
     BitVec.ofNat 48 (inc / 2 ^ 32), BitVec.ofNat 32 (inc % 2 ^ 32)⟩
  let front := E2E.originHeader origin (BitVec.ofNat 32 extent) rpc
  let crcVal := E2E.crc (front ++ payload)
  let hdr := front ++ writeBE 8 crcVal.toNat
  return (hdr, hdr ++ payload)

private def buildReplyFrame (serverId clientId ctr inc r s k : Nat) (payload : Bytes) :
    Except String (Bytes × Bytes) := do
  let some stCode := UCode.ofNat? s
    | throw s!"reply status {s} is not a canonical UCode"
  let rep : E2E.Reply := ⟨serverId, clientId, ⟨ctr, inc⟩, r, stCode, k⟩
  let extent := 48 + payload.length
  let front ←
    match E2E.replyHeader rep extent with
    | .ok f => .ok f
    | .error e => .error s!"E2E.replyHeader failed: {repr e}"
  let crcVal := E2E.crc (front ++ payload)
  let hdr := front ++ writeBE 8 crcVal.toNat
  return (hdr, hdr ++ payload)

/-! ## Category 1: `checksum` -/

private def evalChecksum (tokens : Array String) : Except String String := do
  if tokens.size != 8 then throw s!"checksum: expected 8 tokens, got {tokens.size}"
  let id := tokens[1]!
  let regNat ← parseNat tokens[2]!
  let byteNat ← parseNat tokens[3]!
  let head ← parseHexBytes tokens[4]!
  let tail ← parseHexBytes tokens[5]!
  let tagNat ← parseNat tokens[6]!
  let other ← parseHexBytes tokens[7]!

  let regBv := BitVec.ofNat 64 regNat
  let byteBv := BitVec.ofNat 8 byteNat
  let stepBv := E2E.bitStep regBv
  let feedBv := E2E.feed regBv byteBv
  if stepBv.toNat != (Safety.crcBit (UInt64.ofBitVec regBv)).toNat then
    throw s!"checksum {id}: E2E.bitStep != Safety.crcBit"
  if feedBv.toNat != (Safety.crcByte (UInt64.ofBitVec regBv) (UInt8.ofBitVec byteBv)).toNat then
    throw s!"checksum {id}: E2E.feed != Safety.crcByte"

  let full := head ++ tail
  let crcVal := E2E.crc full
  let headU8 := head.map UInt8.ofBitVec
  let tailU8 := tail.map UInt8.ofBitVec
  let fullU8 := headU8 ++ tailU8
  if crcVal.toNat != (Safety.crc fullU8).toNat then
    throw s!"checksum {id}: E2E.crc != Safety.crc"

  let sealed := Safety.sealBlock headU8 tailU8
  if sealed.tag.toNat != crcVal.toNat then
    throw s!"checksum {id}: Safety.sealBlock tag != E2E.crc"
  let serBytes := (Safety.serialize sealed).toList

  let blk : Safety.Block := ⟨headU8, UInt64.ofBitVec (BitVec.ofNat 64 tagNat), tailU8⟩
  let verOk := decide (Safety.crc (Safety.covered blk) = blk.tag)
  let singleFault := isSingleOctetFault full other

  let digest := E2E.sha256 full
  if digest.length != 32 then
    throw s!"checksum {id}: SHA-256 digest length != 32 ({digest.length})"
  let idPref := E2E.idPrefix (BitVec.ofNat 256 (readBE digest))
  if idPref != readBE (digest.take 4) then
    throw s!"checksum {id}: E2E.idPrefix != readBE (digest.take 4)"

  return s!"checksum {id} {stepBv.toNat} {feedBv.toNat} {crcVal.toNat} {sealed.tag.toNat} {fmtHexU8s serBytes} {bStr verOk} {bStr singleFault} {fmtHexBytes digest} {idPref}"

/-! ## Category 2: `dataid` -/

private structure RawEp where
  authBytes : Bytes
  typeId : Nat
  instId : Nat
  major : Nat
  resId : Nat

private def parseRawEp (tokens : Array String) (start : Nat) : Except String (RawEp × Nat) := do
  let authBytes ← parseHexBytes (← parseToken tokens start)
  let typeId ← parseNat (← parseToken tokens (start + 1))
  let instId ← parseNat (← parseToken tokens (start + 2))
  let major ← parseNat (← parseToken tokens (start + 3))
  let resId ← parseNat (← parseToken tokens (start + 4))
  return (⟨authBytes, typeId, instId, major, resId⟩, start + 5)

private def isTopicRes (r : Nat) : Bool := decide (0x8000 ≤ r ∧ r < 0xffff)
private def isMethodRes (r : Nat) : Bool := decide (1 ≤ r ∧ r ≤ 0x7fff)

private def checkEndpoint (ep : RawEp) : Except String (Option Canonical × String) := do
  if ep.authBytes.length > 128 then
    return (none, "err:authority_too_long")
  if !ep.authBytes.all (fun b => decide (b.toNat < 128)) then
    return (none, "err:authority_not_ascii")
  let authStr := String.ofList (ep.authBytes.map fun b => Char.ofNat b.toNat)
  if E2E.authority authStr != some authStr then
    return (none, "err:invalid_authority")
  let canon : Canonical := ⟨authStr, ep.typeId, ep.instId, ep.major, ep.resId⟩
  if ep.typeId == 0xffff then
    if (E2E.uriBytes canon).isSome then throw "uriBytes accepted reserved type_id"
    return (none, "err:reserved_type")
  if ep.instId == 0 || ep.instId == 0xffff then
    if (E2E.uriBytes canon).isSome then throw "uriBytes accepted reserved instance_id"
    return (none, "err:reserved_instance")
  if ep.major == 0xff then
    if (E2E.uriBytes canon).isSome then throw "uriBytes accepted reserved major_version"
    return (none, "err:reserved_major")
  if ep.resId == 0xffff then
    if (E2E.uriBytes canon).isSome then throw "uriBytes accepted reserved resource_id"
    return (none, "err:reserved_resource")
  let some encoded := E2E.uriBytes canon
    | throw "expected E2E.uriBytes = some on validated endpoint"
  return (some canon, s!"ok:{fmtHexBytes encoded}")

private def msgTypeOfTag (tag : Nat) : UMessageType :=
  match tag with
  | 1 => .publish
  | 2 => .request
  | 3 => .response
  | 4 => .notification
  | _ => .unspecified

private def checkResourcesNamed (tag srcRes routeRes : Nat) (sinkRes : Option Nat) :
    Except String String := do
  let kind := msgTypeOfTag tag
  let res :=
    match tag with
    | 1 =>
      match sinkRes with
      | some _ => "err:unexpected_sink"
      | none =>
        if !isTopicRes srcRes then "err:source_resource"
        else if !isTopicRes routeRes then "err:route_resource"
        else "ok"
    | 2 =>
      match sinkRes with
      | none => "err:missing_sink"
      | some d =>
        if srcRes != 0 then "err:source_resource"
        else if !isMethodRes routeRes then "err:route_resource"
        else if !isMethodRes d then "err:sink_resource"
        else "ok"
    | 3 =>
      match sinkRes with
      | some _ => "err:unexpected_sink"
      | none =>
        if !isMethodRes srcRes then "err:source_resource"
        else if !isMethodRes routeRes then "err:route_resource"
        else "ok"
    | 4 =>
      match sinkRes with
      | none => "err:missing_sink"
      | some d =>
        if !isTopicRes srcRes then "err:source_resource"
        else if !isTopicRes routeRes then "err:route_resource"
        else if d != 0 then "err:sink_resource"
        else "ok"
    | _ => "err:unknown_kind"
  let dummySink : Option Canonical := sinkRes.map fun r => ⟨"", 0, 1, 1, r⟩
  let specOk := E2E.resourceDomain kind srcRes routeRes dummySink
  if (res == "ok") != specOk then
    throw s!"resourceDomain mismatch for tag={tag}: named={res} spec={specOk}"
  return res

private def stripErrPrefix (s : String) : String :=
  if s.startsWith "err:" then (s.drop 4).toString else s

private def evalDataId (tokens : Array String) : Except String String := do
  if tokens.size < 10 then throw s!"dataid: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let kindTag ← parseNat tokens[2]!
  let routeRes ← parseNat tokens[3]!
  let (srcEp, afterSrc) ← parseRawEp tokens 4
  let hasSink ← parseBool (← parseToken tokens afterSrc)
  let (sinkEpOpt, nextIdx) ←
    if hasSink then
      let (ep, idx) ← parseRawEp tokens (afterSrc + 1)
      pure (some ep, idx)
    else
      pure (none, afterSrc + 1)
  if nextIdx != tokens.size then
    throw s!"dataid {id}: trailing tokens ({nextIdx} != {tokens.size})"

  let resCheck ← checkResourcesNamed kindTag srcEp.resId routeRes (sinkEpOpt.map RawEp.resId)
  let (srcCanonOpt, srcVerdict) ← checkEndpoint srcEp
  let (sinkCanonOpt, sinkVerdict) ←
    match sinkEpOpt with
    | none => pure (none, "-")
    | some ep => checkEndpoint ep

  let tupleVerdict ←
    if resCheck != "ok" then
      pure resCheck
    else
      match srcCanonOpt with
      | none => pure s!"err:source:{stripErrPrefix srcVerdict}"
      | some srcCanon =>
        match sinkEpOpt, sinkCanonOpt with
        | some _, none => pure s!"err:sink:{stripErrPrefix sinkVerdict}"
        | _, _ =>
          let kind := msgTypeOfTag kindTag
          let some tupleBytes := E2E.canonicalTuple kind srcCanon routeRes sinkCanonOpt
            | throw s!"dataid {id}: expected E2E.canonicalTuple = some"
          let digest := E2E.sha256 tupleBytes
          let derived := readBE (digest.take 4)
          if derived != E2E.idPrefix (BitVec.ofNat 256 (readBE digest)) then
            throw s!"dataid {id}: idPrefix mismatch"
          pure s!"ok:{fmtHexBytes tupleBytes}:{derived}"

  return s!"dataid {id} {resCheck} {srcVerdict} {sinkVerdict} {tupleVerdict}"

/-! ## Category 3: `stamp_resp` -/

private def replayCauseOfIdx (idx : Nat) : Except String Replay.Cause :=
  match idx with
  | 0 => .ok .belowFloor
  | 1 => .ok .outOfWindow
  | 2 => .ok .duplicate
  | 3 => .ok .lateTopic
  | 4 => .ok .stale
  | 5 => .ok .retired
  | 6 => .ok .older
  | 7 => .ok .contended
  | _ => .error s!"invalid replay refusal index: {idx}"

private def evalStampResp (tokens : Array String) : Except String String := do
  if tokens.size != 11 then throw s!"stamp_resp: expected 11 tokens, got {tokens.size}"
  let id := tokens[1]!
  let rawCtr ← parseNat tokens[2]!
  let rawStart ← parseNat tokens[3]!
  let entropy ← parseNat tokens[4]!
  let rawInc ← parseNat tokens[5]!
  let resCode ← parseNat tokens[6]!
  let statusCode ← parseNat tokens[7]!
  let refusalCode ← parseNat tokens[8]!
  let refWireCode ← parseNat tokens[9]!
  let replayRefIdx ← parseNat tokens[10]!

  let oor := UCode.outOfRange.toNat
  let inv := UCode.invalidArgument.toNat

  let ctrStr :=
    if rawCtr < counterBound then s!"ok:{rawCtr}"
    else s!"err:counter_out_of_range:{oor}"

  let startIncStr ←
    match E2E.newSender 0 rawStart entropy with
    | .ok sender =>
      if rawStart ≥ counterBound then
        throw s!"stamp_resp {id}: newSender accepted start >= 2^48"
      let packed := sender.start.toNat * 2 ^ 32 + sender.entropy.toNat
      if packed ≥ incarnationBound then
        throw s!"stamp_resp {id}: packed incarnation >= 2^80"
      pure s!"ok:{packed}"
    | .error .start =>
      if rawStart < counterBound then
        throw s!"stamp_resp {id}: newSender rejected start < 2^48"
      pure s!"err:start_out_of_range:{oor}"
    | .error e =>
      throw s!"stamp_resp {id}: unexpected newSender error {repr e}"

  let incStr :=
    if rawInc < incarnationBound then s!"ok:{rawInc}"
    else s!"err:incarnation_out_of_range:{oor}"

  let specTuple := E2E.responseTuple resCode statusCode refusalCode
  let rowStr ←
    match E2E.checkResponseFields resCode statusCode refusalCode with
    | .ok () =>
      if !specTuple then throw s!"stamp_resp {id}: checkResponseFields=ok but responseTuple=false"
      let rowTok ← fmtOutcomeRow resCode statusCode refusalCode
      pure s!"ok:{rowTok}"
    | .error (.fieldOutOfRange .result) =>
      if specTuple then throw s!"stamp_resp {id}: responseTuple=true on invalid result"
      pure s!"err:invalid_result:{inv}"
    | .error (.fieldOutOfRange .status) =>
      if specTuple then throw s!"stamp_resp {id}: responseTuple=true on invalid status"
      pure s!"err:invalid_status:{inv}"
    | .error (.fieldOutOfRange .refusalKind) =>
      if specTuple then throw s!"stamp_resp {id}: responseTuple=true on invalid refusal"
      pure s!"err:invalid_refusal:{inv}"
    | .error e =>
      throw s!"stamp_resp {id}: unexpected checkResponseFields error {repr e}"

  let refCodeStr :=
    if 1 ≤ refWireCode && refWireCode ≤ 7 then s!"ok:{refWireCode}"
    else "none"

  let cause ← replayCauseOfIdx replayRefIdx
  let replayRefKindStr :=
    match Replay.refusalKind cause with
    | some k => s!"ok:{k}"
    | none => "none"

  return s!"stamp_resp {id} {ctrStr} {startIncStr} {incStr} {rowStr} {refCodeStr} {replayRefKindStr}"

/-! ## Category 4: `profile1` -/

private def evalVerifyTail (k : E2E.Kind) (nums : E2E.Numbers) (call : E2E.Call) (frame : Bytes) :
    Except String String := do
  match E2E.verifySerialized k nums frame with
  | some fault =>
    return s!"err:{faultName fault}:{faultStatus fault}"
  | none =>
    let wid := E2E.field frame 0 4
    let st := E2E.stamp frame
    let payload := frame.drop (E2E.headerSize k)
    let outcomeTok ←
      match k with
      | .response =>
        fmtOutcomeRow (E2E.field frame 29 1) (E2E.field frame 30 2) (E2E.field frame 32 1)
      | .topic | .request => pure "none"
    let echoTok ← checkEchoNamed k call frame
    return s!"ok:{wid}:{st.counter}:{st.incarnation}:{fmtHexBytes payload}:{outcomeTok}:{echoTok}"

private def evalProfile1 (tokens : Array String) : Except String String := do
  if tokens.size < 4 then throw s!"profile1: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let submode := tokens[2]!
  match submode with
  | "origin" =>
    let originKindNat ← parseNat (← parseToken tokens 3)
    let rpc := originKindNat == 1
    if originKindNat > 1 then throw s!"profile1 {id}: invalid origin kind {originKindNat}"
    let originId ← parseNat (← parseToken tokens 4)
    let ctr ← parseNat (← parseToken tokens 5)
    let inc ← parseNat (← parseToken tokens 6)
    let payload ← parseHexBytes (← parseToken tokens 7)
    let expId ← parseNat (← parseToken tokens 8)
    let (declared, afterDecl) ← parseNatList tokens 9
    let callClient ← parseNat (← parseToken tokens afterDecl)
    let callCtr ← parseNat (← parseToken tokens (afterDecl + 1))
    let callInc ← parseNat (← parseToken tokens (afterDecl + 2))
    let callOuter ← parseInt (← parseToken tokens (afterDecl + 3))
    if afterDecl + 4 != tokens.size then
      throw s!"profile1 {id} origin: trailing tokens ({afterDecl + 4} != {tokens.size})"

    let (hdr, frame) ← buildOriginFrame rpc originId ctr inc payload
    let k : E2E.Kind := if rpc then .request else .topic
    let storedCrc := E2E.stored k hdr
    let call : E2E.Call := ⟨callClient, ⟨callCtr, callInc⟩, callOuter⟩
    let verStr ← evalVerifyTail k ⟨expId, declared⟩ call frame
    return s!"profile1 {id} origin {hdr.length} {fmtHexBytes hdr} {storedCrc} {verStr}"

  | "reply" =>
    let serverId ← parseNat (← parseToken tokens 3)
    let clientId ← parseNat (← parseToken tokens 4)
    let ctr ← parseNat (← parseToken tokens 5)
    let inc ← parseNat (← parseToken tokens 6)
    let resCode ← parseNat (← parseToken tokens 7)
    let statusCode ← parseNat (← parseToken tokens 8)
    let refusalCode ← parseNat (← parseToken tokens 9)
    let payload ← parseHexBytes (← parseToken tokens 10)
    let expId ← parseNat (← parseToken tokens 11)
    let (declared, afterDecl) ← parseNatList tokens 12
    let callClient ← parseNat (← parseToken tokens afterDecl)
    let callCtr ← parseNat (← parseToken tokens (afterDecl + 1))
    let callInc ← parseNat (← parseToken tokens (afterDecl + 2))
    let callOuter ← parseInt (← parseToken tokens (afterDecl + 3))
    if afterDecl + 4 != tokens.size then
      throw s!"profile1 {id} reply: trailing tokens ({afterDecl + 4} != {tokens.size})"

    let (hdr, frame) ← buildReplyFrame serverId clientId ctr inc resCode statusCode refusalCode payload
    let storedCrc := E2E.stored .response hdr
    let call : E2E.Call := ⟨callClient, ⟨callCtr, callInc⟩, callOuter⟩
    let verStr ← evalVerifyTail .response ⟨expId, declared⟩ call frame
    return s!"profile1 {id} reply {hdr.length} {fmtHexBytes hdr} {storedCrc} {verStr}"

  | "verify" =>
    let k ← parseKind (← parseToken tokens 3)
    let expId ← parseNat (← parseToken tokens 4)
    let (declared, afterDecl) ← parseNatList tokens 5
    let frame ← parseHexBytes (← parseToken tokens afterDecl)
    let splitPayload ← parseHexBytes (← parseToken tokens (afterDecl + 1))
    let callClient ← parseNat (← parseToken tokens (afterDecl + 2))
    let callCtr ← parseNat (← parseToken tokens (afterDecl + 3))
    let callInc ← parseNat (← parseToken tokens (afterDecl + 4))
    let callOuter ← parseInt (← parseToken tokens (afterDecl + 5))
    if afterDecl + 6 != tokens.size then
      throw s!"profile1 {id} verify: trailing tokens ({afterDecl + 6} != {tokens.size})"

    let storedStr :=
      if frame.length < E2E.headerSize k then "none"
      else s!"ok:{E2E.stored k frame}"
    let stampStr :=
      if frame.length < 24 then "none"
      else
        let st := E2E.stamp frame
        s!"ok:{st.counter}:{st.incarnation}"
    let integStr :=
      if E2E.integrity k frame splitPayload true then "ok"
      else s!"err:corrupt:{UCode.dataLoss.toNat}"
    let nums : E2E.Numbers := ⟨expId, declared⟩
    let classStr :=
      match E2E.classifyID nums (E2E.field frame 0 4) with
      | none => "ok"
      | some f => s!"err:{faultName f}:{faultStatus f}"
    let call : E2E.Call := ⟨callClient, ⟨callCtr, callInc⟩, callOuter⟩
    let verStr ← evalVerifyTail k nums call frame
    return s!"profile1 {id} verify {storedStr} {stampStr} {integStr} {classStr} {verStr}"

  | other => throw s!"profile1 {id}: unknown submode {other}"

/-! ## Category 5: `replay` -/

private def evalReplay (tokens : Array String) : Except String String := do
  if tokens.size < 4 then throw s!"replay: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let submode := tokens[2]!
  match submode with
  | "hist" =>
    let route ← parseRoute (← parseToken tokens 3)
    let initCtr ← parseNat (← parseToken tokens 4)
    let probeOff ← parseNat (← parseToken tokens 5)
    let probeMiss ← parseNat (← parseToken tokens 6)
    let (steps, nextIdx) ← parseNatList tokens 7
    if nextIdx != tokens.size then
      throw s!"replay {id} hist: trailing tokens ({nextIdx} != {tokens.size})"

    let mut win := Replay.start initCtr
    let mut stepToks : List String := []
    for c in steps do
      let before := win
      let j := Replay.judge route win c
      if j.window.floor != before.floor then
        throw s!"replay {id}: floor mutated"
      if j.window.high < before.high then
        throw s!"replay {id}: high decreased"
      match j.refusal with
      | none =>
        stepToks := stepToks ++ [s!"ok:{j.lost}:{bStr j.gap}"]
      | some cause =>
        if j.window.high != before.high then
          throw s!"replay {id}: refusal moved high"
        if cause != .lateTopic && j.window != before then
          throw s!"replay {id}: non-LateTopic refusal mutated window"
        stepToks := stepToks ++ [s!"err:{causeName cause}"]
      win := j.window

    let histWin := Replay.history route (Replay.start initCtr) steps
    if win != histWin then
      throw s!"replay {id}: step-by-step window != Replay.history"

    let mask := bitmapToNat win.seenBitmap
    let pend := Replay.evicted win 64
    let ev1 := Replay.evicted win 1
    let ev63 := Replay.evicted win 63
    let ev64 := Replay.evicted win 64
    let ev100 := Replay.evicted win 100
    let seen := Replay.bit win probeOff
    let missing :=
      decide (win.floor ≤ probeMiss ∧ probeMiss ≤ win.high ∧ win.high - probeMiss < 64) &&
        !Replay.bit win (win.high - probeMiss)
    let stepsCsv := if stepToks.isEmpty then "-" else String.intercalate "," stepToks
    return s!"replay {id} hist {win.floor} {win.high} {mask} {pend} {ev1} {ev63} {ev64} {ev100} {bStr seen} {bStr missing} {stepsCsv}"

  | "admit" =>
    let route ← parseRoute (← parseToken tokens 3)
    let initCtr ← parseNat (← parseToken tokens 4)
    let slotInc ← parseNat (← parseToken tokens 5)
    let slotSrcId ← parseNat (← parseToken tokens 6)
    let (declared, afterDecl) ← parseNatList tokens 7
    let nFrames ← parseNat (← parseToken tokens afterDecl)
    let mut idx := afterDecl + 1
    let mut frames : List Bytes := []
    for _ in [:nFrames] do
      let frm ← parseHexBytes (← parseToken tokens idx)
      frames := frames ++ [frm]
      idx := idx + 1
    if idx != tokens.size then
      throw s!"replay {id} admit: trailing tokens ({idx} != {tokens.size})"

    let kind := route.kind
    let nums : E2E.Numbers := ⟨slotSrcId, declared⟩
    let mut win := Replay.start initCtr
    let mut stepToks : List String := []
    for frm in frames do
      let before := win
      match E2E.verifySerialized kind nums frm with
      | some fault =>
        stepToks := stepToks ++ [s!"err:frame:{faultName fault}"]
      | none =>
        let st := E2E.stamp frm
        if st.incarnation != slotInc then
          stepToks := stepToks ++ [s!"err:other_inc:{st.incarnation}"]
        else
          let j := Replay.judge route win st.counter
          match j.refusal with
          | none =>
            let payload := frm.drop (E2E.headerSize kind)
            stepToks := stepToks ++ [s!"ok:{j.lost}:{bStr j.gap}:{fmtHexBytes payload}"]
          | some cause =>
            if cause != .lateTopic && j.window != before then
              throw s!"replay {id} admit: non-LateTopic refusal mutated window"
            stepToks := stepToks ++ [s!"err:replay:{causeName cause}"]
          win := j.window

    let mask := bitmapToNat win.seenBitmap
    let pend := Replay.evicted win 64
    let stepsCsv := if stepToks.isEmpty then "-" else String.intercalate "," stepToks
    return s!"replay {id} admit {win.floor} {win.high} {mask} {pend} {stepsCsv}"

  | other => throw s!"replay {id}: unknown submode {other}"

/-! ## Category 6: `envelope` -/

private def evalEnvelope (tokens : Array String) : Except String String := do
  if tokens.size < 10 then throw s!"envelope: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let mode ← parseNat tokens[2]!
  let (kind, expId, sealedHdr, declStart) ←
    match mode with
    | 0 | 1 =>
      let senderId ← parseNat (← parseToken tokens 3)
      let ctr ← parseNat (← parseToken tokens 4)
      let inc ← parseNat (← parseToken tokens 5)
      let rpc := mode == 1
      let k : E2E.Kind := if rpc then .request else .topic
      pure (k, senderId, (fun p => buildOriginFrame rpc senderId ctr inc p), 6)
    | 2 =>
      let serverId ← parseNat (← parseToken tokens 3)
      let clientId ← parseNat (← parseToken tokens 4)
      let ctr ← parseNat (← parseToken tokens 5)
      let inc ← parseNat (← parseToken tokens 6)
      let resCode ← parseNat (← parseToken tokens 7)
      let statusCode ← parseNat (← parseToken tokens 8)
      let refusalCode ← parseNat (← parseToken tokens 9)
      pure (.response, serverId, (fun p => buildReplyFrame serverId clientId ctr inc resCode statusCode refusalCode p), 10)
    | _ => throw s!"envelope {id}: invalid mode {mode}"

  let (declared, afterDecl) ← parseNatList tokens declStart
  let sealHdrLen ← parseNat (← parseToken tokens afterDecl)
  let sealTrlLen ← parseNat (← parseToken tokens (afterDecl + 1))
  let outCap ← parseNat (← parseToken tokens (afterDecl + 2))
  let payload ← parseHexBytes (← parseToken tokens (afterDecl + 3))
  let rxFrame ← parseHexBytes (← parseToken tokens (afterDecl + 4))
  if afterDecl + 5 != tokens.size then
    throw s!"envelope {id}: trailing tokens ({afterDecl + 5} != {tokens.size})"

  let hdrLen := E2E.headerSize kind
  let trlLen : Nat := 0
  let (hdr, fullFrame) ← sealedHdr payload

  let directSealStr :=
    if sealHdrLen != hdrLen || sealTrlLen != trlLen then
      s!"err:{UCode.invalidArgument.toNat}"
    else
      s!"ok:{fmtHexBytes hdr}"

  let nums : E2E.Numbers := ⟨expId, declared⟩
  let directVerifyStr :=
    match E2E.verifySerialized kind nums rxFrame with
    | none => s!"ok:{fmtHexBytes (rxFrame.drop hdrLen)}"
    | some fault => s!"err:{faultStatus fault}"

  let encFramedStr :=
    if outCap < hdrLen + payload.length then
      s!"err:{UCode.resourceExhausted.toNat}"
    else
      s!"ok:{fullFrame.length}:{fmtHexBytes fullFrame}"

  let decFramedStr :=
    if rxFrame.length < hdrLen then
      s!"err:{UCode.invalidArgument.toNat}"
    else
      directVerifyStr

  return s!"envelope {id} {hdrLen} {trlLen} {expId} {directSealStr} {directVerifyStr} {encFramedStr} {decFramedStr}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "checksum" => evalChecksum tokens
  | "dataid" => evalDataId tokens
  | "stamp_resp" => evalStampResp tokens
  | "profile1" => evalProfile1 tokens
  | "replay" => evalReplay tokens
  | "envelope" => evalEnvelope tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpWireE2eDrt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpWireE2eDrt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
