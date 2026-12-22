import UPProtocol.Spec.Wires.Profile

/-!
# RW1 and reference changes

## Main definitions
`judge` advances one window. `dispatch` additionally tracks candidate and retired epochs.

## Main theorems
`zero_replay` is per epoch. `bounded_resync` counts increasing observations.

## up-spec References
* up-l1/wires/e2e/replay-window.adoc (oft-sid req~wire-e2e-replay-window~1,
  req~wire-e2e-window-below-floor-refused~1, req~wire-e2e-window-out-of-window-refused~1,
  req~wire-e2e-window-repeat-refused~1, req~wire-e2e-window-late-request-delivered~1,
  req~wire-e2e-window-late-topic-refused~1, req~wire-e2e-window-lost-counted~1).
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-started~1,
  req~wire-e2e-run-extended~1, req~wire-e2e-run-ended~1, req~wire-e2e-run-adopted~2,
  req~wire-e2e-other-restart-cost~2, req~wire-e2e-run-rule-subject-to-older-refusal~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~2,
  req~wire-e2e-early-refusal-no-state~1, req~wire-e2e-mismatch-no-lock~1).
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- Topics refuse late holes. Requests deliver them once. Responses bypass replay. -/
inductive Route where
  /-- Publish or notification. -/
  | topic
  /-- Server-side RPC request. -/
  | request
  deriving DecidableEq, Repr

/-- The header interpretation is fixed by the route. -/
def Route.kind : Route → Kind
  | .topic => .topic
  | .request => .request

/-- A precise local refusal. Run progress is reported as stale. -/
inductive Cause where
  /-- Raw source absent from the applicable declaration. -/
  | undeclaredSource
  /-- Frame failed before acquisition. -/
  | early (why : Fault)
  /-- Slot already held. -/
  | contended
  /-- Counter below join floor. -/
  | belowFloor
  /-- At least 64 behind H. -/
  | outOfWindow
  /-- Previously marked counter. -/
  | duplicate
  /-- Unseen late topic marked without delivery. -/
  | lateTopic
  /-- Ineligible or incomplete restart. -/
  | stale
  /-- Strict retirement refusal. -/
  | retired
  /-- Strict older-incarnation refusal. -/
  | older
  deriving DecidableEq, Repr

/-- Byte 32 for a refused request. Undeclared numerical ID gets ordinary InvalidArgument.
Missing source membership, corruption and identity mismatch receive no answer. -/
def refusalKind : Cause → Option Nat
  | .stale => some 1
  | .duplicate => some 2
  | .outOfWindow => some 3
  | .belowFloor => some 4
  | .contended => some 5
  | .retired => some 6
  | .older => some 7
  | .early .undeclaredID => some 0
  | _ => none

/-- Sliding mask. A starting window marks all positions below its floor as sentinels. -/
structure Window where
  /-- Counter at join or adoption. -/
  floor : Nat
  /-- Highest delivered counter. -/
  high : Nat
  /-- Arrival mask and below-floor sentinels. -/
  seenBitmap : Vector Bool 64
  deriving DecidableEq, Repr

/-- First delivery in a reference epoch, including the adopting delivery. -/
def start (c : Nat) : Window := ⟨c, c, Vector.replicate 64 true⟩

/-- Look back a bounded distance. Positions outside the mask are handled by age first. -/
def bit (w : Window) (i : Nat) : Bool :=
  if h : i < 64 then w.seenBitmap[i] else false

/-- One bulk slide, even when the distance is much greater than 64. -/
def slide (w : Window) (c : Nat) : Window :=
  let d := c - w.high
  { w with high := c, seenBitmap := Vector.ofFn fun i =>
      if i.val = 0 then true
      else if i.val < d then false
      else bit w (i.val - d) }

/-- Record an in-window hole without moving the high-water mark. -/
def mark (w : Window) (c : Nat) : Window :=
  { w with seenBitmap := Vector.ofFn fun i =>
      if i.val = w.high - c then true else bit w i.val }

/-- Count evicted eligible clear bits. A shift of 64 flushes the whole old window. -/
def evicted (w : Window) (d : Nat) : Nat :=
  (List.finRange 64).countP fun i =>
    decide (64 ≤ i.val + d ∧ w.floor + i.val ≤ w.high) && !w.seenBitmap[i.val]

/-- A counter judgment and its diagnostic increments. No refusal means delivery. -/
structure Judgment where
  /-- Updated reference window. -/
  window : Window
  /-- Local cause, absent on delivery. -/
  refusal : Option Cause := none
  /-- Newly posted losses. -/
  lost : Nat := 0
  /-- One newly discovered run of missing counters. -/
  gap : Bool := false
  deriving DecidableEq, Repr

/-- RW1 in order. Test above H before subtraction and below F before age or mask. -/
def judge (route : Route) (w : Window) (c : Nat) : Judgment :=
  if c > w.high then
    let d := c - w.high
    { window := slide w c, lost := evicted w d + (d - 64), gap := decide (d > 1) }
  else if c < w.floor then {window := w, refusal := some .belowFloor}
  else if w.high - c ≥ 64 then {window := w, refusal := some .outOfWindow}
  else if bit w (w.high - c) then {window := w, refusal := some .duplicate}
  else {window := mark w c, refusal := if route = .topic then some .lateTopic else none}

/-- Fold all intervening reference-incarnation judgments, including refused topics. -/
def history (r : Route) (w : Window) (xs : List Nat) : Window :=
  xs.foldl (fun old x => (judge r old x).window) w

/-- An admitted threshold is always in the deployment range. -/
structure Limit where
  /-- Required strict increases. -/
  value : Nat
  /-- At least one increase. -/
  positive : 1 ≤ value
  /-- Fits an unsigned byte. -/
  bounded : value ≤ 255
  deriving DecidableEq, Repr

/-- Default to two refusals and reject out-of-range explicit settings. -/
def configure (setting : Option Nat) : Option Limit :=
  let n := setting.getD 2
  if h : 1 ≤ n ∧ n ≤ 255 then some ⟨n,h.1,h.2⟩ else none

/-- Strict refusal is effective only for an increasing sender on a request route. -/
structure Policy where
  /-- Topic or request behavior. -/
  route : Route
  /-- Starts declared increasing. -/
  increasing : Bool
  /-- Older-incarnation refusal selected. -/
  strict : Bool
  /-- Fixed run threshold. -/
  limit : Limit
  deriving DecidableEq, Repr

/-- The two historical registers are consulted only for increasing senders. -/
structure Reference where
  /-- Current incarnation. -/
  incarnation : Nat
  /-- Current arrival history. -/
  window : Window
  /-- Largest adopted incarnation for increasing senders. -/
  newest : Nat
  /-- Most recent reference displaced by restart. -/
  retired : Option Nat := none
  deriving DecidableEq, Repr

/-- A run counts strict increases after its initial observation at count zero. -/
structure Run where
  /-- Incarnation being tracked. -/
  candidate : Nat
  /-- Number of record increases. -/
  count : Nat
  /-- Largest observation for this candidate. -/
  last : Nat
  deriving DecidableEq, Repr

/-- One sender slot. Resynchronization retains the live reference and its entire window. -/
inductive State where
  /-- Await first judgment. -/
  | init
  /-- Reference without a candidate. -/
  | synced (ref : Reference)
  /-- Reference with an open run. -/
  | resyncing (ref : Reference) (run : Run)
  deriving DecidableEq, Repr

/-- Per-transition increments. A restart and a resync are distinct events. -/
inductive Event where
  /-- No reference change. -/
  | ordinary
  /-- First delivery. -/
  | join
  /-- Immediate newer adoption. -/
  | restart
  /-- Run completed. -/
  | resync
  deriving DecidableEq, Repr

/-- One outcome includes the next state even on a late-topic or pending-run refusal. -/
structure Result where
  /-- State after the judgment. -/
  next : State
  /-- Local cause, absent on delivery. -/
  refusal : Option Cause := none
  /-- Reference change classification. -/
  event : Event := .ordinary
  /-- Loss increment. -/
  lost : Nat := 0
  /-- Whether to post a gap. -/
  gap : Bool := false
  deriving DecidableEq, Repr

/-- Distinguish strict policy from ordinary stale and run-eligible cases. -/
inductive Relation where
  /-- Same incarnation. -/
  | current
  /-- Strictly above newest. -/
  | newer
  /-- Retirement or strict refusal. -/
  | blocked (why : Cause)
  /-- Eligible for run tracking. -/
  | candidate
  deriving DecidableEq, Repr

/-- Compare unsigned packed Start/Entropy values, testing the reference first. -/
def classify (p : Policy) (ref : Reference) (i : Nat) : Relation :=
  let strict := p.strict && decide (p.route = .request)
  if i = ref.incarnation then .current
  else if !p.increasing then .candidate
  else if i > ref.newest then .newer
  else if ref.retired = some i then .blocked (if strict then .retired else .stale)
  else if strict && decide (i < ref.newest) then .blocked .older
  else .candidate

/-- Adoption flushes outstanding holes and keeps the newest and retired registers intact. -/
def adopt (ref : Reference) (s : Stamp) : Result :=
  { next := .synced {ref with incarnation := s.incarnation, window := start s.counter}
    event := .resync, lost := evicted ref.window 64 }

/-- Start, replace, extend, ignore or complete a run. Duplicates never advance it. -/
def track (limit : Limit) (ref : Reference) (prior : Option Run) (s : Stamp) : Result :=
  let pending := fun run => Result.mk (.resyncing ref run) (some .stale) .ordinary 0 false
  let beginRun := pending ⟨s.incarnation, 0, s.counter⟩
  match prior with
  | none => beginRun
  | some run =>
    if s.incarnation ≠ run.candidate then beginRun
    else if s.counter ≤ run.last then pending run
    else if run.count + 1 = limit.value then adopt ref s
    else pending {run with last := s.counter, count := run.count + 1}

/-- Retain the active run only across non-delivery outcomes. -/
def retain (ref : Reference) : Option Run → State
  | none => .synced ref
  | some r => .resyncing ref r

/-- Judge a checked frame while holding its declared sender's slot. -/
def against (p : Policy) (ref : Reference) (prior : Option Run) (s : Stamp) : Result :=
  match classify p ref s.incarnation with
  | .current =>
    let j := judge p.route ref.window s.counter
    let updated := {ref with window := j.window}
    { next := if j.refusal.isSome then retain updated prior else .synced updated
      refusal := j.refusal, lost := j.lost, gap := j.gap }
  | .newer =>
    { next := .synced ⟨s.incarnation, start s.counter, s.incarnation, some ref.incarnation⟩
      event := .restart, lost := evicted ref.window 64 }
  | .blocked why => {next := retain ref prior, refusal := some why}
  | .candidate => track p.limit ref prior s

/-- First lock-admitted frame joins immediately. Later frames share the same dispatcher. -/
def dispatch (p : Policy) (state : State) (s : Stamp) : Result :=
  match state with
  | .init => {next := .synced ⟨s.incarnation, start s.counter, s.incarnation, none⟩, event := .join}
  | .synced ref => against p ref none s
  | .resyncing ref run => against p ref (some run) s

/-- Arithmetic trace on Nat. Use wireTrace for representable sequences. -/
def trace (p : Policy) (i : Nat) (state : State) : List Nat → List (Option Cause) × State
  | [] => ([], state)
  | c :: cs =>
    let step := dispatch p state ⟨c, i⟩
    let rest := trace p i step.next cs
    (step.refusal :: rest.1, rest.2)

end UPProtocol.Wires.Replay
