import LeanGtk.App.Runtime
import LeanGtk.Event.Check
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Gen

/-! # Random raw-event streams (Plan.md §4.6 H-3, H-4, H-5, §9)

Each stream starts from the same immutable published window. Runtime.step
processes every raw input. Target handlers record actual pointer deliveries,
including cancellations queued by presentation changes. Tab tests run against
the runtime's current focus scope after every step.
-/

namespace Tests.Fuzz.Events

open LeanGtk Tests.Kit

/-- A small window keeps repeated publications inexpensive. -/
def limits : Limits := { Limits.default with side := 32 }

private inductive Msg where
  | change (key : KeyEvent)
  | signal (id : NodeId) (value : EventDispatch.Signal)
  | unused
  deriving DecidableEq

private def cell (i state : Nat) : View Msg :=
  View.Spacer (minimum := ⟨4,4⟩) |>.onTap .unused |>.id i
    |>.disabled (state == i+1) |>.hidden (state == i+4)

private def program : Program Nat Msg Unit Unit where
  init := (0,[])
  update m state := match m with
    | .change k => match k.logical with
      | .function n => (n,[])
      | _ => (state,[])
    | _ => (state,[])
  scene state := Window "events" <| HStack (spacing := 0) do
    for i in [0:3] do
      if state != i+7 then cell i state
  subscriptions _ := [.rawKeys Msg.change]

private def trace (id : NodeId) (sig : EventDispatch.Signal) : Option Msg :=
  match sig with
  | .down .. | .up .. | .cancel .. | .chord .. => some (.signal id sig)
  | .input e => match e.raw with
    | .pointer _ | .scroll _ => some (.signal id sig)
    | _ => none
  | _ => none

private def handler : EventDispatch.Handler Msg limits := fun target sig slot =>
  if slot.phase == .bubble && slot.node.id == target then { message := trace target sig }
  else {}

/-- Reusable starting snapshot, built through the ordinary runtime entry point. -/
structure Initial where
  private state : Runtime.State Nat Msg limits

/-- Coverage of the observed stream, including repairs and remounts. -/
structure Stats where
  inputs : Nat := 0
  validated : Nat := 0
  synthetic : Nat := 0
  suppressed : Nat := 0
  downs : Nat := 0
  ups : Nat := 0
  cancels : Nat := 0
  lost : Nat := 0
  tabs : Nat := 0
  focused : Nat := 0
  deriving Repr

/-- Require non-vacuous coverage and a settled terminal for every press. -/
def Stats.complete (s : Stats) : Bool :=
  s.downs == s.ups + s.cancels && s.synthetic > 0 && s.suppressed > 0 &&
    s.ups > 0 && s.cancels > 0 && s.lost > 0 && s.tabs > 0 && s.focused > 0

/-- Check both positive and deliberately inconsistent histories before fuzzing. -/
def initial (face : Face limits) : Except String Initial := do
  let (s,out) := Runtime.start program {
    context := {fonts := .single face, constraints := .tight ⟨12,4⟩}
    target := {w := 12,h := 4}
    host.routing.handler := handler }
  let r := s.host.route
  let some root := r.root | throw "missing initial presentation"
  if !out.errors.isEmpty || r.scope.order.length != 3 ||
      !Event.Check.focus root r.scope none || Event.Check.focus root r.scope (some root.id) then
    throw "focus checker self-test"
  let ctx : Grab.Context Msg limits := { root, session := r.session }
  let some q := Grab.pick ctx ⟨1,1⟩ | throw "missing initial hit target"
  let p : PointerEvent := { action := .down 1, position := ⟨1,1⟩ }
  let down : Grab.Delivery Msg limits := ⟨q,.down 1 p⟩
  let stop : Grab.Delivery Msg limits := ⟨q,.cancel 1⟩
  if !Event.Check.pairing none [down,stop] none ||
      Event.Check.pairing none [down,down,stop] none ||
      Event.Check.pairing none [down] none || Event.Check.pairing none [stop] none then
    throw "pairing checker self-test"
  let bad : RawEvent := .pointer {p with action := .move}
  if Event.Check.validation limits {} bad [⟨bad,false⟩] {} ||
      !Event.Check.validation limits {} bad [] {} then throw "validation checker self-test"
  return ⟨s⟩

private def sample (x : Nat) : RawEvent :=
  let b := UInt8.ofNat (if x % 3 == 0 then 1 else x / 128 % 5 + 1)
  let px : Len := ⟨((x / 1024 % 12 : Nat) : Int) * 64⟩
  let hi : Len := ⟨2^75⟩
  let p : Point := match x / 16384 % 12 with
    | 0 => ⟨hi,-hi⟩
    | 1 => ⟨-1,2⟩
    | 2 => ⟨12,4⟩
    | _ => ⟨px,1⟩
  let ptr := fun a => RawEvent.pointer {action := a, position := p}
  let key := fun k shift => RawEvent.key {
    physical := x.toUInt32, logical := k, down := true, modifiers.shift := shift }
  match x / 8 % 32 with
  | 0 | 1 | 2 | 3 | 4 => ptr (.down b)
  | 5 | 6 | 7 | 8 | 9 => ptr (.up b)
  | 10 | 11 => ptr .enter
  | 12 | 13 => ptr .leave
  | 14 | 15 | 16 | 17 => ptr .move
  | 18 | 19 => .scroll { position := p, delta := ⟨-hi,hi⟩ }
  | 20 => .window (.focus false)
  | 21 => .window .unmapped
  | 22 => .window (.focus true)
  | 23 | 24 => key .tab (x % 2 == 0)
  | 25 | 26 | 27 | 28 => key (.function (x / 65536 % 10)) false
  | 29 => .text (.commit "é")
  | 30 => .window .expose
  | _ => .window (.resized ⟨12,4⟩)

private def add (stats : Stats) (d : Grab.Delivery Msg limits) : Stats :=
  match d.signal with
  | .down .. => { stats with downs := stats.downs + 1 }
  | .up .. => { stats with ups := stats.ups + 1 }
  | .cancel .. => { stats with cancels := stats.cancels + 1 }
  | _ => stats

private def checked (s : Runtime.State Nat Msg limits) (raw : RawEvent) (stats : Stats) :
    Except String (Runtime.State Nat Msg limits × Stats) := do
  let before := s.host.route
  let (next,out) := Runtime.step program s (.native raw)
  let after := next.host.route
  if !out.errors.isEmpty || !out.retry.isEmpty || !out.retryCommands.isEmpty then
    throw s!"unexpected host diagnostic: {out.errors}"
  if !Event.Check.validation limits before.stream raw out.events after.stream then
    throw "H-3 validation"
  let some root := before.root | throw "missing live window"
  let ctx : Grab.Context Msg limits := {root,session := before.session}
  let routed := Grab.run ctx before.grab s.host.clock.now out.events
  let repaired := match after.root with
    | none => Grab.finish routed.state
    | some t => Grab.repair { root := t, session := after.session } routed.state
  let ds := routed.deliveries ++ repaired.deliveries
  if !Event.Check.pairing (Grab.token before.grab) ds (Grab.token after.grab) then
    throw "H-4 pairing"
  -- Compare the delivery trace to the actual target callbacks. A cancellation
  -- during publication is queued for the next step, so count it exactly once.
  let emitted := (out.processed.drop s.host.queue.items.size) ++
    (next.host.queue.items.toList.map (·.message))
  let observed := emitted.filter fun | .signal .. => true | _ => false
  if observed != ds.filterMap (fun d => trace d.recipient.target.id d.signal) then
    throw "H-4 target callback trace"
  match after.root with
  | none =>
    if after.focus.isSome || after.grab.isSome || !after.scope.order.isEmpty then
      throw "window teardown"
  | some t =>
    if !Event.Check.liveGrab {root := t,session := after.session} after.stream after.grab then
      throw "H-4 stale owner"
    if !Event.Check.focus t after.scope after.focus then throw "H-5 focus"
    match raw with
    | .key k =>
      if k.logical == .tab then
        let expected := if k.modifiers.shift then before.scope.tabPrev before.focus
          else before.scope.tabNext before.focus
        if after.focus != expected then throw "H-5 tab dispatch"
    | _ => pure ()
  let tab : Bool := match raw with | .key k => k.logical == .tab | _ => false
  let stats := ds.foldl add stats
  return (next, { stats with
    inputs := stats.inputs + 1
    validated := stats.validated + out.events.length
    suppressed := stats.suppressed + (if out.events.isEmpty then 1 else 0)
    synthetic := stats.synthetic + (out.events.countP (·.synthetic))
    lost := stats.lost + repaired.deliveries.length
    tabs := stats.tabs + (if tab then 1 else 0)
    focused := stats.focused + (if after.focus.isSome then 1 else 0) })

/-- Derive a fresh generator directly from (seed,index), independent of earlier
trials. One number stands for each event of the stream. -/
def input (seed index : Nat) : List UInt64 :=
  let rng := Rng.mk (mix64 (seed.toUInt64 + index.toUInt64 * goldenGamma))
  let (n,rng) := rng.next
  rng.take (8 + n.toNat % 17 + 1)

/-- Close every stream with the last number so no pending down can escape the
terminal checks. -/
def run (start : Initial) (words : List UInt64) (stats : Stats) : Except String Stats := do
  let mut s := start.state
  let mut totals := stats
  for (x,i) in words.zipIdx do
    let raw := if i + 1 < words.length then sample x.toNat else
      if x % 2 == 0 then RawEvent.window .disconnected else .window .closed
    match checked s raw totals with
    | .error reason => throw s!"step {i} {repr raw}: {reason}"
    | .ok (next,t) =>
      s := next
      totals := t
  if !s.closed || totals.downs != totals.ups + totals.cancels then throw "H-4 dangling press"
  return totals

/-- One stream, a function of the seed and its number only. -/
def trial (start : Initial) (seed index : Nat) (stats : Stats) : Except String Stats :=
  run start (input seed index) stats

end Tests.Fuzz.Events
