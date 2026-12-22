-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Prelude
import UPProtocol.Spec.Safety.Checksum
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Wires.Identity
import UPProtocol.Spec.Wires.Window

/-!
# G10 Lean runner for up-wire-e2e C2 (up-verify-harness `check-oracle`)

Evaluates the pinned spec (`695061f8`) directly: `Safety.{crc,sealBlock,covered,serialize}`,
`E2E.{crc,sha256,stored,stamp,resourceDomain,canonicalTuple,originHeader,checkResponseFields,
replyHeader,verifySerialized,echoes}` and `Replay.{start,judge,evicted,bit,history,refusalKind}`.
No Aeneas model is imported.

The structured inputs are derived from the primitive vector arguments with the same arithmetic as
`../runner.rs`, and the derived values are printed, so both constructions are cross-checked.
Five decisions are mirrored here rather than called, because the spec states them as
propositions or as a composition the crate realises in one step:
* `crc` `fault`: equal length and exactly one differing octet (`Safety.OctetFault`);
* `stamp`: the 48-bit bounds of `E2E.Stamp`'s counter and start fields;
* `p1_origin` / `p1_reply` `result`: the extent, counter, start and incarnation checks run in the
  crate's order before `E2E.originHeader` / `E2E.replyHeader`;
* `replay` `missing`: an in-window clear bit above the floor (`Replay.bit`).
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Replay

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def padHex (width n : Nat) : String :=
  String.ofList ((List.range width).reverse.map fun i => hexDigit (n / 16 ^ i % 16))

def hexOf (bs : List Nat) : String :=
  if bs.isEmpty then "-" else String.join (bs.map (padHex 2))

def nibble (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else 0

def unhex (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (nibble a * 16 + nibble b) :: go rest
    | _ => []
  if s == "-" then [] else go s.toList

def num (s : String) : Nat := s.toNat!

def int (s : String) : Int :=
  if s.startsWith "-" then -((s.drop 1).toString.toNat! : Int) else (s.toNat! : Int)

def bit01 (b : Bool) : String := if b then "1" else "0"

def octets (bs : List Nat) : Bytes := bs.map fun b => BitVec.ofNat 8 b

def u8s (bs : List Nat) : List UInt8 := bs.map UInt8.ofNat

def natsOf (bs : Bytes) : List Nat := bs.map BitVec.toNat

def faultStr : Option Fault → String
  | none => "ok"
  | some .corrupt => "corrupt"
  | some .undeclaredID => "undeclared"
  | some .identityMismatch => "mismatch"

def sendErrStr : SendError → String
  | .extent => "extent"
  | .start => "start"
  | .fieldOutOfRange .counter => "counter"
  | .fieldOutOfRange .incarnation => "incarnation"
  | .fieldOutOfRange .result => "result"
  | .fieldOutOfRange .status => "status"
  | .fieldOutOfRange .refusalKind => "refusal"
  | _ => "other"

def causeStr : Option Cause → String
  | none => "ok"
  | some .belowFloor => "bf"
  | some .outOfWindow => "ow"
  | some .duplicate => "dup"
  | some .lateTopic => "lt"
  | some .stale => "stale"
  | some .retired => "ret"
  | some .older => "old"
  | some .contended => "cont"
  | some _ => "other"

/-- `crc`: the alternative byte string (mode 0 one flip, 1 same, 2 two flips, 3 one more octet). -/
def alternative (all : List Nat) (mode pos x : Nat) : List Nat :=
  let n := all.length
  let flip := fun (l : List Nat) (i : Nat) => l.set i ((l.getD i 0) ^^^ x)
  if mode = 0 ∧ n > 0 then flip all (pos % n)
  else if mode = 2 ∧ n > 1 then
    let p := pos % n
    flip (flip all p) ((p + 1 + pos / 7 % (n - 1)) % n)
  else if mode = 3 then all ++ [0]
  else all

/-- Mirror of `Safety.OctetFault` as a decision: equal length, exactly one differing octet. -/
def singleOctetFault (a b : List Nat) : Bool :=
  a.length == b.length && ((a.zip b).filter fun p => p.1 != p.2).length == 1

def opCrc (a : List String) : String :=
  let head := unhex a[0]!
  let tail := unhex a[1]!
  let all := head ++ tail
  let alt := alternative all (num a[2]!) (num a[3]!) (num a[4]!)
  let blk := Safety.sealBlock (u8s head) (u8s tail)
  let bad : Safety.Block := ⟨blk.header, blk.tag ^^^ 1, blk.payload⟩
  let ok := fun (b : Safety.Block) => decide (Safety.crc (Safety.covered b) = b.tag)
  let ser := (Safety.serialize blk).toList.map UInt8.toNat
  let flt := singleOctetFault all alt
  let branch := if flt then "fault" else if alt == all then "same" else "other"
  s!"alt={hexOf alt}\tcrc={padHex 16 (E2E.crc (octets all)).toNat}\tpair={padHex 16 (Safety.crc (u8s head ++ u8s tail)).toNat}\tverify={bit01 (ok blk)}\tbad={bit01 (ok bad)}\tser={hexOf ser}\tfault={bit01 flt}\tbranch={branch}"

def opSha (a : List String) : String :=
  let msg := unhex a[0]!
  let blocks := (msg.length + 9 + 63) / 64
  let branch := if blocks = 1 then "one" else if blocks = 2 then "two" else "many"
  s!"digest={hexOf (natsOf (E2E.sha256 (octets msg)))}\tbranch={branch}"

def frameKind (n : Nat) : Kind := if n = 0 then .topic else if n = 1 then .request else .response

def opField (a : List String) : String :=
  let frame := octets (unhex a[0]!)
  let k := num a[1]!
  let st := E2E.stamp frame
  let branch := if k = 0 then "topic" else if k = 1 then "request" else "response"
  s!"stored={padHex 16 (E2E.stored (frameKind k) frame)}\tcounter={padHex 16 st.counter}\tincarnation={padHex 32 st.incarnation}\tbranch={branch}"

def topicRes (n : Nat) : Nat := 0x8000 + n % 0x7fff
def methodRes (n : Nat) : Nat := 1 + n % 0x7fff

/-- `dataid` resources `(source, route, sink)` from the shape selector. -/
def shapeOf (kind sh r1 r2 r3 : Nat) (has : Bool) : Nat × Nat × Option Nat :=
  let raw := (r1, r2, if has then some r3 else none)
  let valid := match kind with
    | 1 => (topicRes r1, topicRes r2, none)
    | 2 => (0, methodRes r2, some (methodRes r3))
    | 3 => (methodRes r1, methodRes r2, none)
    | 4 => (topicRes r1, topicRes r2, some 0)
    | _ => raw
  if sh = 0 then raw
  else if sh = 1 then valid
  else (valid.1, valid.2.1, if valid.2.2.isSome then none else some r3)

def messageType (n : Nat) : UMessageType :=
  match n with
  | 1 => .publish
  | 2 => .request
  | 3 => .response
  | 4 => .notification
  | _ => .unspecified

/-- Strict UTF-8 decoding: invalid sequences are `none`, never coerced to `""`. -/
def utf8? (bs : List Nat) : Option String := String.fromUTF8? (ByteArray.mk (u8s bs).toArray)

def opDataid (a : List String) : String :=
  let kind := num a[0]!
  let (src, route, sinkRes) := shapeOf kind (num a[1]!) (num a[7]!) (num a[8]!) (num a[9]!) (num a[10]! == 1)
  let k := messageType kind
  let dom := E2E.resourceDomain k src route (sinkRes.map fun r => ⟨"", 0, 1, 0, r⟩)
  let tuple : Option Bytes := do
    let sa ← utf8? (unhex a[2]!)
    let srcU : Canonical := ⟨sa, num a[4]!, num a[5]!, num a[6]!, src⟩
    let sinkU ← match sinkRes with
      | none => pure none
      | some r => do
        let ka ← utf8? (unhex a[3]!)
        pure (some (⟨ka, num a[4]!, num a[5]!, num a[6]!, r⟩ : Canonical))
    E2E.canonicalTuple k srcU route sinkU
  let idStr := match tuple with
    | none => "none"
    | some t => padHex 8 (readBE ((E2E.sha256 t).take 4))
  let shapeOk := (kind = 1 ∧ sinkRes.isNone) ∨ (kind = 2 ∧ sinkRes.isSome) ∨
    (kind = 3 ∧ sinkRes.isNone) ∨ (kind = 4 ∧ sinkRes.isSome)
  let typed := if shapeOk then idStr else "na"
  let tupleStr := match tuple with | none => "none" | some t => hexOf (natsOf t)
  let branch := match tuple with
    | none => "none"
    | some _ => if kind = 1 then "pub" else if kind = 2 then "req" else if kind = 3 then "res" else "not"
  let sinkStr := match sinkRes with | none => "-" | some r => toString r
  s!"src={src}\troute={route}\tsink={sinkStr}\tdomain={bit01 dom}\ttuple={tupleStr}\tid={idStr}\tgeneric={idStr}\ttyped={typed}\ttyped_tuple={typed}\tbranch={branch}"

def opStamp (a : List String) : String :=
  let c := num a[0]!
  let st := num a[1]!
  let inc := st * 2 ^ 32 + num a[2]!
  let valid := bit01 (decide (c < 2 ^ 48 ∧ inc < 2 ^ 80))
  if c < 2 ^ 48 ∧ st < 2 ^ 48 then
    let s : Stamp := ⟨c, inc⟩
    s!"stamp={padHex 16 s.counter}:{padHex 32 s.incarnation}\tvalid={valid}\tbranch=some"
  else s!"stamp=none\tvalid={valid}\tbranch=none"

def satAdd (a b : Nat) : Nat := min (a + b) (2 ^ 64 - 1)

/-- `replay`: the counter walk encoded by `ops` (one step per byte) and the final high counter. -/
def walk (start : Nat) (ops : List Nat) : List Nat × Nat :=
  let step := fun (acc : List Nat × Nat) (op : Nat) =>
    let (seq, cur) := acc
    let k := op % 7
    let m := op / 7
    let next :=
      if k = 0 then satAdd cur (1 + m % 10)
      else if k = 1 then satAdd cur ([62, 63, 64, 65, 100, 500].getD (m % 6) 0)
      else if k = 2 then cur - min m cur
      else if k = 3 then cur - [64, 65, 128].getD (m % 3) 0
      else if k = 4 then start - min (1 + m % 10) start
      else if k = 5 then (if m % 2 = 0 then start else cur)
      else if m * 4 ≥ 72 then satAdd cur (m * 4 - 72) else cur - (72 - m * 4)
    (seq ++ [next], if k ≤ 1 then max cur next else cur)
  ops.foldl step ([], start)

def maskOf (w : Window) : Nat :=
  (List.range 64).foldl (fun acc i => if bit w i then acc + 2 ^ i else acc) 0

def opReplay (a : List String) : String :=
  let route : Route := if num a[0]! = 1 then .request else .topic
  let start := num a[1]!
  let (seq, cur) := walk start (unhex a[2]!)
  let q := cur - min (num a[3]!) cur
  let w0 := Replay.start start
  let (stepsRev, w, causes) := seq.foldl (fun (acc : List String × Window × List (Option Cause)) c =>
    let (steps, w, causes) := acc
    let j := judge route w c
    let wc := match j.refusal.bind refusalKind with | none => "-" | some n => toString n
    (s!"{causeStr j.refusal}:{wc}:{j.lost}:{bit01 j.gap}" :: steps, j.window, j.refusal :: causes))
    ([], w0, [])
  let has := fun (x : Cause) => causes.contains (some x)
  let branch := if has .lateTopic then "late" else if has .duplicate then "dup"
    else if has .outOfWindow then "out" else if has .belowFloor then "below" else "clean"
  let missing := decide (w.floor ≤ q ∧ q ≤ w.high ∧ w.high - q < 64) && !bit w (w.high - q)
  let seqStr := if seq.isEmpty then "-" else ",".intercalate (seq.map toString)
  let stepStr := if stepsRev.isEmpty then "-" else ",".intercalate stepsRev.reverse
  s!"seq={seqStr}\tsteps={stepStr}\tfloor={w.floor}\thigh={w.high}\tmask={padHex 16 (maskOf w)}\tpending={evicted w 64}\tmissing={bit01 missing}\tevicted={evicted w (num a[4]!)}\thistory={bit01 (decide (history route w0 seq = w))}\tbranch={branch}"

/-- Declared set and expected ID of identity case `c` (origin or reply). -/
def identity (c id other : Nat) (origin : Bool) : List Nat × Nat :=
  if origin then
    if c = 0 then ([id, id ^^^ 0x55aa], id)
    else if c = 1 then ([id ^^^ 1], id)
    else if c = 2 then ([id, id ^^^ 0x1234], id ^^^ 0x1234)
    else ([], id)
  else
    if c = 0 then ([id], id)
    else if c = 1 then ([id ^^^ 7], id)
    else if c = 2 then ([id, id ^^^ 9], id ^^^ 9)
    else ([id, other], id)

def flipAt (f : Bytes) (i : Int) : Bytes :=
  if i < 0 then f else f.set i.toNat (f.getD i.toNat 0 ^^^ 1#8)

def verifyBoth (k : Kind) (exp : Nat) (decl : List Nat) (frame : Bytes) (flip : Int) : String × String :=
  let v1 := verifySerialized k ⟨exp, decl⟩ frame
  let st := E2E.stamp frame
  let stamp := match v1 with
    | none => s!"{padHex 16 st.counter}:{padHex 32 st.incarnation}"
    | some _ => "-"
  (s!"{faultStr v1}\tstamp={stamp}", faultStr (verifySerialized k ⟨exp, decl⟩ (flipAt frame flip)))

def opP1Origin (a : List String) : String :=
  let id := num a[0]!
  let c := num a[1]!
  let st := num a[2]!
  let rpc := num a[4]! == 1
  let pay := octets (unhex a[5]!)
  let (decl, exp) := identity (num a[6]!) id 0 true
  let k : Kind := if rpc then .request else .topic
  let extent := headerSize k + pay.length
  if c ≥ 2 ^ 48 then "result=err:counter\tbranch=err"
  else if st ≥ 2 ^ 48 then "result=err:start\tbranch=err"
  else if extent ≥ 2 ^ 32 then "result=err:extent\tbranch=err"
  else
    let o : Origin := ⟨BitVec.ofNat 32 id, BitVec.ofNat 48 c, BitVec.ofNat 48 st, BitVec.ofNat 32 (num a[3]!)⟩
    let front := originHeader o (BitVec.ofNat 32 extent) rpc
    let hdr := front ++ writeBE 8 (E2E.crc (front ++ pay)).toNat
    let (v1, v2) := verifyBoth k exp decl (hdr ++ pay) (int a[7]!)
    let branch := (if rpc then "req_" else "topic_") ++ (v1.splitOn "\t").headD ""
    s!"result=ok\theader={hexOf (natsOf hdr)}\tverify={v1}\tflipped={v2}\tbranch={branch}"

/-- Response `(result, status, refusal)` rows: 9 legal, then 16 illegal (`../runner.rs` `ROWS`). -/
def rows : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 1, 0), (1, 3, 0), (1, 16, 0), (2, 10, 1), (2, 10, 7), (3, 10, 1), (3, 10, 4),
   (3, 10, 7), (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 17, 0), (1, 3, 1), (1, 65535, 0), (2, 9, 1),
   (2, 11, 1), (2, 10, 0), (2, 10, 8), (3, 0, 1), (3, 10, 0), (3, 10, 8), (3, 10, 255), (4, 0, 0),
   (255, 10, 1)]

def outerStatus (mode st : Nat) : Int :=
  if mode = 0 then st else if mode = 1 then -1 else if mode = 2 then -2147483648
  else if mode = 3 then 65536 + st else ((st + 1) % 17 : Nat)

def opP1Reply (a : List String) : String :=
  let srv := num a[0]!
  let cli := num a[1]!
  let c := num a[2]!
  let inc := num a[3]!
  let (res, st, rf) := rows.getD (num a[4]! % 25) (0, 0, 0)
  let pay := octets (unhex a[5]!)
  let (decl, exp) := identity (num a[6]!) srv cli false
  let outer := outerStatus (num a[7]!) st
  let row := s!"row={res}:{st}:{rf}:{outer}"
  let fields := match checkResponseFields res st rf with
    | .ok () => "ok"
    | .error e => sendErrStr e
  let extent := 48 + pay.length
  let header : Except SendError Bytes :=
    if extent ≥ 2 ^ 32 then .error .extent
    else if c ≥ 2 ^ 48 then .error (.fieldOutOfRange .counter)
    else if inc ≥ 2 ^ 80 then .error (.fieldOutOfRange .incarnation)
    else match checkResponseFields res st rf with
      | .error e => .error e
      | .ok () => match UCode.ofNat? st with
        | some u => replyHeader ⟨srv, cli, ⟨c, inc⟩, res, u, rf⟩ extent
        | none => .error (.fieldOutOfRange .status)
  match header with
  | .error e => s!"{row}\tfields={fields}\tresult=err:{sendErrStr e}\tbranch=err"
  | .ok front =>
    let hdr := front ++ writeBE 8 (E2E.crc (front ++ pay)).toNat
    let frame := hdr ++ pay
    let (v1, v2) := verifyBoth .response exp decl frame (int a[8]!)
    let echo := echoes ⟨cli, ⟨c, inc⟩, outer⟩ frame
    s!"{row}\tfields={fields}\tresult=ok\theader={hexOf (natsOf hdr)}\tverify={v1}\techoes={bit01 echo}\tflipped={v2}\tbranch={(v1.splitOn "\t").headD ""}"

def evalLine (line : String) : Option String :=
  match line.splitOn "\t" with
  | cid :: op :: args =>
    let row := match op with
      | "crc" => opCrc args
      | "sha" => opSha args
      | "field" => opField args
      | "dataid" => opDataid args
      | "stamp" => opStamp args
      | "replay" => opReplay args
      | "p1_origin" => opP1Origin args
      | "p1_reply" => opP1Reply args
      | _ => "unknown=1\tbranch=unknown"
    some s!"{cid}\t{op}\t{row}"
  | _ => none

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match evalLine (String.ofList (line.toList.filter (· ≠ '\n'))) with
  | some row => stdout.putStrLn row
  | none => pure ()
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
