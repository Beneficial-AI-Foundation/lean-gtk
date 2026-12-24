import LeanGtk.App.Fast.Latency
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Late pointer latching at random latch points (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9) -/

namespace Tests.App.Latency
open LeanGtk LeanGtk.Latency Tests.Kit

/-- Waiting inputs of the tests: native events of this window, of another
window, and clock readings. -/
private inductive Item where
  | mine (e : RawEvent)
  | other (e : RawEvent)
  | tick (ms : Nat)
  deriving DecidableEq, Repr

private def view : Item → Option RawEvent
  | .mine e => some e
  | _ => none

/-- One turn: the permission and the inputs that arrive before its decision. -/
private abbrev Turn := Bool × List Item

private instance : ToString (Nat × List Turn) := ⟨fun x => reprStr x⟩

private def below (n : Nat) (r : Rng) : Nat × Rng :=
  let (x,r) := r.next
  (x.toNat % n,r)

private def ptr (action : PointerAction) (x : Nat) (mods : Modifiers := {})
    (time : Option UInt32 := none) : RawEvent :=
  .pointer {action,position := ⟨.ofPx x,.ofPx (x % 37)⟩,modifiers := mods,gestureTimeMs := time}

private def keyPress (down : Bool) (space : Bool) : RawEvent :=
  .key {physical := if space then 65 else 23,logical := if space then .space else .tab,down}

/-- Two thirds of the inputs are motion. The rest covers every kind of barrier. -/
private def item (r : Rng) : Item × Rng :=
  let (kind,r) := below 36 r
  let (x,r) := below 100 r
  (if kind < 22 then .mine (ptr .move x)
   else match kind with
    | 22 => .mine (ptr .move x {control := true})
    | 23 => .mine (ptr .move x {} (some x.toUInt32))
    | 24 => .other (ptr .move x)
    | 25 | 26 => .mine (ptr (.down 1) x)
    | 27 | 28 => .mine (ptr (.up 1) x)
    | 29 => .mine (ptr .enter x)
    | 30 => .mine (ptr .leave x)
    | 31 => .mine (keyPress (x % 2 == 0) (x % 3 == 0))
    | 32 => .mine (.scroll {position := ⟨.ofPx x,3⟩,delta := ⟨0,1⟩})
    | 33 => .mine (.window (.focus (x % 2 == 0)))
    | _ => .tick x,r)

private def turns (r : Rng) : List Turn × Rng := Id.run do
  let (n,first) := below 14 r
  let mut r := first
  let mut out := #[]
  for _ in [:n] do
    let (ok,next) := below 4 r
    let (len,next) := below 9 next
    r := next
    let mut items := #[]
    for _ in [:len] do
      let (i,next) := item r
      items := items.push i
      r := next
    out := out.push (ok != 0,items.toList)
  return (out.toList,r)

private def sessions : Gen (Nat × List Turn) := fun r =>
  let (limit,r) := below 12 r
  let (xs,r) := turns r
  ((limit,xs),r)

private def shrink (x : Nat × List Turn) : List (Nat × List Turn) :=
  (shrinkList (fun t => (shrinkList (fun _ => []) t.2).map (t.1,·)) x.2).map (x.1,·)

private def plainMove : Item → Option PointerEvent
  | .mine (.pointer p) => if p.action == .move then some p else none
  | _ => none

/-- The reference looks at the whole queue. It tries the furthest sample first
and accepts it if every input up to it is an equivalent motion. -/
private def reference (limit : Nat) (ok : Bool) (queue : List Item) : Nat :=
  let reachable := fun k => (queue.take (k+1)).all fun a =>
    match plainMove a, queue[k]?.bind plainMove with
    | some p, some q => p.modifiers == q.modifiers && p.gestureTimeMs.isSome == q.gestureTimeMs.isSome
    | _, _ => false
  if !ok then 0 else
    ((List.range (min queue.length (max 1 limit))).reverse.find? reachable).getD 0

private def choices (x : Nat × List Turn) : Bool := Id.run do
  let lim := {Limits.default with eventQueue := x.1}
  let mut queue := []
  let mut sent := #[]
  for (ok,arrived) in x.2 do
    queue := queue ++ arrived
    match latch lim ok view queue with
    | none => if !queue.isEmpty then return false
    | some l =>
      let k := reference x.1 ok queue
      if l.held.skipped != k || some l.held.event != queue[k]? || l.rest != queue.drop (k+1) then
        return false
      -- Ask for more input exactly when one more motion could be absorbed.
      let more := l.rest.isEmpty && k + 1 < x.1 && (plainMove l.held.event).isSome
      if l.wants lim view != more then return false
      sent := sent.push l.held.event
      queue := l.rest
  return play lim view x.2 [] == (sent.toList,queue)

/-- Decoding one input at a time never changes the choice. -/
private def incremental (x : Nat × List Turn) : Bool := Id.run do
  let lim := {Limits.default with eventQueue := x.1}
  let all := x.2.flatMap (·.2)
  let some l := latch lim true view all | return all.isEmpty
  let mut queue : List Item := []
  for a in all do
    let some now := latch lim true view (queue ++ [a]) | return false
    queue := queue ++ [a]
    if !now.wants lim view then return now.held.event == l.held.event && now.held.skipped == l.held.skipped
  return l.rest.isEmpty

/-! ## The real runtime -/

private abbrev State := Runtime.State Nat Nat .default
private abbrev Input := HostInput Nat Nat

/-- Two buttons and a periodic timer. The model records every message. -/
private def app : Program Nat Nat Nat Nat where
  init := (0,[])
  update msg n := ((n*7+msg) % 1000003,[])
  subscriptions _ := [.every 20000000 3]
  scene n := Window "latency" (HStack do
    Button "a" 1
    Button (if n % 2 == 0 then "b" else "c") 2)

private def native (now : Nat) : Item → Nat × Input
  | .mine e => (now,.native e)
  | .other _ => (now,.clock now)
  | .tick ms => (now+ms*1000000,.clock (now+ms*1000000))

private structure Trace where
  window : State
  commands : List (Cmd Nat Nat) := []
  processed : Array Nat := #[]
  events : Array Event := #[]
  skipped : Nat := 0

/-- Finish all continuations before the next fresh input, as a host must. -/
private def Trace.finish (t : Trace) (out : HostOutput Nat Nat) : Option Trace := Id.run do
  let mut t := t
  let mut out := out
  for _ in [:50] do
    t := {t with commands := out.retryCommands,processed := t.processed ++ out.processed.toArray
                 events := t.events ++ out.events.toArray}
    let some e := Runtime.continuation (ρ := Nat) t.window out | return some t
    let (w,next) := Runtime.step app t.window e t.commands
    t := {t with window := w}
    out := next
  return none

private def Trace.latched (t : Trace) (mode : Coalesce.Mode) (queue : List Input) :
    Option (Trace × List Input) := do
  let r ← Runtime.Latency.step mode .ordinary app t.window queue t.commands
  return (← Trace.finish {t with window := r.state,skipped := t.skipped + r.held.skipped} r.output,r.rest)

private def Trace.today (t : Trace) (e : Input) : Option Trace :=
  let (window,out) := Runtime.step app t.window e t.commands
  Trace.finish {t with window} out

private def run (start : Trace) (script : List Turn) : Option (Trace × Trace) := do
  let mut now := 0
  let mut latched := start
  let mut today := start
  let mut queue : List Input := []
  for (ok,arrived) in script do
    for a in arrived do
      let (later,e) := native now a
      now := later
      queue := queue ++ [e]
      today ← today.today e
    if !queue.isEmpty then
      let (next,rest) ← latched.latched (if ok then .hover else .everySample) queue
      latched := next
      queue := rest
  -- No new input arrives. Every turn must shorten the queue.
  for _ in [:queue.length] do
    if queue.isEmpty then break
    let (next,rest) ← latched.latched .hover queue
    latched := next
    queue := rest
  guard queue.isEmpty
  return (latched,today)

/-- Same messages in the same order, same barriers, same final pointer. -/
private def agrees (start : Trace) (x : Nat × List Turn) : Bool := Id.run do
  let some (a,b) := run start x.2 | return false
  return a.processed == b.processed && a.window.model == b.window.model &&
    a.events.filter Coalesce.barrier == b.events.filter Coalesce.barrier &&
    a.events.size + a.skipped == b.events.size &&
    a.window.host.route.stream == b.window.host.route.stream &&
    a.window.host.route.pointer == b.window.host.route.pointer &&
    a.window.host.route.focus == b.window.host.route.focus

/-- With a secure or gesture target nothing is ever skipped. -/
private def exact (start : Trace) (x : Nat × List Turn) : Bool := Id.run do
  let secure := {start with window.cfg.host.routing.secure := fun _ => true}
  let gesture := {start with window.cfg.host.routing.recognizers := fun _ => [.hover]}
  for s in [secure,gesture] do
    let some (a,b) := run s x.2 | return false
    if a.skipped != 0 || a.events != b.events || a.processed != b.processed then return false
  return true

private def entered (start : Trace) : Option Trace := start.today (.native (ptr .enter 3))

/-- A flood is one frame. The clock behind it is next, and a dwell starts again. -/
private def flood (start : Trace) : Bool := Id.run do
  let some s := entered start | return false
  let moves := (List.range 3000).map fun i => HostInput.native (ptr .move (i % 90))
  let queue := moves ++ [.clock 30000000,.native (ptr .move 5)]
  let some r := Runtime.Latency.step .hover .ordinary app s.window queue | return false
  let some h := r.state.host.route.gate.dwell.map (·.2) | return r.held.skipped == 2999
  return r.held.skipped == 2999 && r.output.events.length == 1 && h == s.window.host.route.activation.now &&
    r.rest.length == 2 && r.rest.head?.any (· matches .clock _)

/-- More motion than one queue budget takes several frames, never one endless one. -/
private def budget : Bool := Id.run do
  let lim := {Limits.default with eventQueue := 8}
  let moves := (List.range 20).map fun i => Item.mine (ptr .move i)
  let turns := List.replicate 4 (true,[])
  return play lim view turns moves ==
    ([7,15,19].map fun i => Item.mine (ptr .move i),[])

/-- Random sessions over the pure choice and over a real window. -/
def suite : Suite where
  name := "app.latency"
  run := do
    let a ← checkWith "choice agrees with the reference" sessions shrink choices 3000
    let b ← checkWith "decoding step by step" sessions shrink incremental 3000
    let c ← expect "motion beyond one budget" budget
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "latency font" false
    let cfg : Runtime.Config Nat .default :=
      {context := {fonts := .single face,constraints := .tight ⟨.ofPx 90,.ofPx 40⟩}
       target := {w := 90,h := 40}}
    let (window,out) := Runtime.start app cfg
    let some start := Trace.finish {window} out | return ← expect "latency start" false
    let d ← checkWith "runtime agrees with one input per frame" sessions shrink (agrees start) 60
    let e ← checkWith "protected windows see every sample" sessions shrink (exact start) 25
    let f ← expect "one frame for a flood" (flood start)
    let some (l,_) := (entered start).bind fun s =>
        run s [(true,(List.range 50).map fun i => .mine (ptr .move i))]
      | return ← expect "latency run" false
    let g ← expect "the runtime really skips" (l.skipped == 49)
    return a+b+c+d+e+f+g

end Tests.App.Latency
