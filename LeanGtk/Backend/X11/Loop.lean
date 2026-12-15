import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.DBus.Pump
import LeanGtk.Backend.Posix
import LeanGtk.Tree.FontDiscovery

/-! # Scheduling the shared display and optional bus (Plan.md §3.4, §4.9–11)

At most one service transition accompanies one display turn or short
write. Pause service input when its output batch awaits the application.
Clock ticks precede ordinary inputs. Alternate display bytes with local
work, and alternate local completions with service messages. The service
observes only the latest settled application snapshot.
-/

namespace LeanGtk.Driver
open DBus

/-- Local startup grants. Durations are ns. Stop after the first upload plus
the requested duration. Empty authority explicitly selects anonymous setup. -/
structure Config where
  fontDirectory : Option FontDirectory := none
  display : Option String := none
  authority : Option String := none
  size : Size := ⟨640,480⟩
  scale : Option Scale := none  -- Override monitor and Xft scale for every window.
  background : Rgba := .ofRgb 255 255 255
  interval : Duration := 16666667
  stopAfter : Option Duration := none
  applicationName : String := "LeanGtk"
/-- Complete nonempty frames flushed to the socket, with monotone ns samples.
These are client submissions, independent of server scanout. -/
structure Stats where
  code : UInt32 := 0
  frames : Nat := 0
  first : Instant := 0
  last : Instant := 0
  /-- The first terminal bus failure, independent of the application's exit status. -/
  busError : Option Error := none
  deriving Repr
/-- Nanoseconds spanning frames minus one intervals. -/
def Stats.elapsed (s : Stats) := s.last - s.first

/-- An application message targets an exact live window generation.
Neither it nor a global appearance change constitutes a user activation. -/
inductive Notice (μ : Type) where
  | assist (owner : WindowRoster.Owner) (action : Windows.Assist)
  | message (owner : WindowRoster.Owner) (value : μ)
  | appearance (value : Appearance)

/-- An explicit service grant. The host trusts these handlers with access
to the current application snapshot and the named local endpoint. -/
structure Bus (σ μ : Type) where
  Model : Type
  config : Pump.Config Model (Windows.State σ μ .default) (Notice μ)

namespace Loop
variable {β σ μ ε ρ : Type}

/-- Runtime details shared with the pure service handlers. -/
abbrev Snapshot (σ μ : Type) := Windows.State σ μ .default

/-- A single opt-in service with a bounded outstanding write or handshake. -/
structure Service (β σ μ : Type) where
  pump : Pump.State β (Snapshot σ μ) (Notice μ) .default
  disconnect : β → Array (Notice μ)
  deadline : Option Instant
  dirty : Bool := true
  preferWrite : Bool := true
  preferRead : Bool := false

/-- One service turn, chosen after observing both directions of readiness. -/
inductive Work (σ μ : Type) where
  | read (budget : Nat)
  | write (bytes : ByteArray) (offset : Nat)
  | step (input : Pump.Input (Snapshot σ μ))
  | idle

private def stall : Duration := 10000000000

/-- Give authentication a fixed deadline, even when no bus bytes arrive. -/
def start (cfg : Pump.Config β (Snapshot σ μ) (Notice μ)) (uid : UInt32) (t : Instant) :
    Result (Service β σ μ) := do
  return ⟨← Pump.start .default cfg uid,cfg.disconnected,some (t+stall),true,true,false⟩

/-- Retain at most one service notification batch. The display offset
tracks short writes without repeating command handling. -/
structure State (β σ μ ρ : Type) where
  service : Option (Service β σ μ) := none
  notices : List (Notice μ) := []
  replies : List (X11.Multi.Input μ ρ) := []
  staged : Option (X11.Multi.Input μ ρ) := none
  preferDisplay : Bool := true
  preferBus : Bool := true
  buf : ByteArray := .empty
  off : Nat := 0
  stallAt : Option Instant := none
  stop : Option Instant := none
  lost : Bool := false
  stats : Stats := {}

/-- Plan a single poll. The display may still need to read under write pressure. -/
structure Plan where
  timeoutMs : Option Nat
  readLimit : Nat
  writing : Bool
  bus : Bool
  busWriting : Bool
  retryWrite : Bool

/-- Retain short writes. Count only completed uploads. When multiple
publications occur under bus pressure, refresh once with the latest state. -/
def State.sent (s : State β σ μ ρ) (out : X11.Multi.Output μ ε) (n : Nat)
    (stopAfter : Option Duration) (t : Instant) : Result (State β σ μ ρ) := do
  let off := s.off+n
  if off > out.display.size then throw (.protocol "X11" "invalid display write count")
  if off < out.display.size then
    if n == 0 && s.stallAt.any (· ≤ t) then throw (.protocol "X11" "display write stalled")
    let stallAt := if n != 0 || s.stallAt.isNone then some (t+stall) else s.stallAt
    return {s with off,stallAt}
  let changed := out.outputs.any fun o =>
    !o.processed.isEmpty || !o.frames.isEmpty || !o.removed.isEmpty || !o.added.isEmpty
  let service := if changed then s.service.map (fun b => {b with dirty := true}) else s.service
  let next := {s with off,stallAt := none,service}
  if out.uploaded == 0 then return next
  let first := s.stats.frames == 0
  return {next with
    stop := if first then stopAfter.map (t+·) else s.stop
    stats := {s.stats with
      frames := s.stats.frames + out.uploaded,last := t,first := if first then t else s.stats.first}}

private def snapshot (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    Option (Snapshot σ μ) := do
  guard (!x.closing && !out.more)
  let rt ← x.runtime
  guard (!rt.busy)
  return rt.state

private def millis (t : Instant) (wake : List (Option Instant)) : Option Nat :=
  wake.reduceOption.min?.map fun d => min 0x7fffffff ((d - t + 999999) / 1000000)

/-- A new task completion is sampled only when it can be staged. -/
def State.checkJobs (s : State β σ μ ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) : Bool :=
  s.off == out.display.size && !x.closing && !out.more && s.staged.isNone

/-- Never block with work already staged or a runnable internal step.
While writing, bound accumulated X11 input by the remaining decoder budget. -/
def State.plan (s : State β σ μ ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant) : Plan :=
  let writing := s.off < out.display.size
  let link := s.service.filter fun b =>
    !x.closing && (s.notices.isEmpty || b.pump.write?.isSome)
  let internal := link.any fun b =>
    b.pump.more || (b.dirty && b.pump.canSubmit && (snapshot x out).isSome)
  let localWork := !x.closing && (!s.replies.isEmpty || (!s.notices.isEmpty && x.runtime.isSome))
  let immediate := internal || (!writing && (out.more || s.staged.isSome ||
    !s.buf.isEmpty || localWork))
  let task := if jobs && !x.closing then some (t+2000000) else none
  -- The native pair poll always watches reads. Once the bus input
  -- budget is full, retry nonblocking output on a short timer instead
  -- of spinning on unread data or a hangup.
  let retry := link.any fun b => b.pump.write?.isSome && b.pump.readLimit == 0
  let retryAt := if retry then some (t+1000000) else none
  let wake := if writing then [s.stallAt] else
    [if x.closing then none else s.stop,out.wakeAt,task]
  let ms := if immediate then some 0 else millis t (retryAt :: (link.bind (·.deadline)) :: wake)
  let held := match s.staged with | some (.display bytes) => bytes.size | _ => 0
  let budget := if writing then Limits.default.displayReply - x.buffered - s.buf.size - held
    else if s.staged.isNone && s.buf.isEmpty then out.readLimit else 0
  ⟨ms,budget,writing,link.isSome,link.any (·.pump.write?.isSome),retry⟩

/-- A pending batch can still finish writing. Backpressure prevents
subsequent callbacks from growing the service notification queue. -/
def State.work (s : State β σ μ ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (r : Posix.Ready) (t : Instant) : Result (Work σ μ) := do
  let some b := s.service | return .idle
  let p := b.pump
  if b.deadline.any (· ≤ t) then throw (.protocol "D-Bus" "handshake or write stalled")
  if p.more then return .step .pump
  let read := p.readLimit != 0 && (r.readable || r.hangup || r.error)
  if let some (bytes,off) := p.write? then
    if r.writable && (b.preferWrite || !read) then return .write bytes off
    if read then return .read p.readLimit
    if r.error || r.hangup then throw (.protocol "D-Bus" "write side disconnected")
    return .idle
  if b.dirty && p.canSubmit && (!b.preferRead || !read) then
    if let some value := snapshot x out then return .step (.application value)
  return if read then .read p.readLimit else .idle

/-- A transport failure retires only the optional service. Preserve the
first terminal diagnostic and deliver disconnect notifications once. -/
def State.failed (s : State β σ μ ρ) (err : Error) : State β σ μ ρ :=
  match s.service with
  | none => s
  | some b =>
    let last := b.disconnect b.pump.model
    if last.size + s.notices.length ≤ Limits.default.eventQueue then
      {s with service := none,notices := s.notices ++ last.toList,stats.busError := some err}
    else {s with
      service := none,stats.busError := some
        (.limitExceeded .eventQueue (last.size+s.notices.length) Limits.default.eventQueue)}

/-- Advance exactly once. Switch direction after a successful transfer.
Only forward progress on a pending batch renews its stall timeout. -/
def State.serviceStep (s : State β σ μ ρ) (input : Pump.Input (Snapshot σ μ)) (t : Instant) :
    State β σ μ ρ := Id.run do
  let some b := s.service | return s
  let output := Pump.step b.pump input
  match output with
  | .error e => return s.failed e
  | .ok o =>
    let state := o.state
    let count := s.notices.length + o.messages.size
    if count > Limits.default.eventQueue then
      return s.failed (.limitExceeded .eventQueue count Limits.default.eventQueue)
    let notices := s.notices ++ o.messages.toList
    if state.closed then return {s with service := none,notices}
    let written := match input with | .written n => n != 0 | _ => false
    let deadline := if state.uniqueName.isNone then b.deadline
      else if state.write?.isNone then none
      else if b.deadline.isNone || written || b.pump.uniqueName.isNone then some (t+stall)
      else b.deadline
    let application := input matches .application _
    let b := {b with
      pump := state,deadline,dirty := b.dirty && !application,
      preferWrite := !(input matches .written _),preferRead := application}
    return {s with service := some b,notices}

/-- Select one local source without starving an already queued reply or
bus action. Leave actions queued until X11 has launched the runtime. -/
private def State.localInput (s : State β σ μ ρ) (running : Bool) : State β σ μ ρ := Id.run do
  if running && (s.preferBus || s.replies.isEmpty) then
    if let n::ns := s.notices then
      let input := match n with
        | .assist owner a => X11.Multi.Input.assist owner a
        | .message owner msg => X11.Multi.Input.service owner msg
        | .appearance value => .appearance value
      return {s with staged := some input,notices := ns,preferBus := false}
  return {s with staged := s.replies.head?,replies := s.replies.drop 1,preferBus := true}

/-- Choose the next backend input after the display batch has been sent.
A clock sample always precedes staged notifications and display bytes. -/
def State.next (s : State β σ μ ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : State β σ μ ρ × X11.Multi.Input μ ρ := Id.run do
  let s := {s with off := 0}
  if s.lost then return ({s with lost := false},.disconnected)
  if out.more then return (s,.pump)
  let closing := x.closing
  let s := if closing then {s with stop := none} else s
  if s.stop.any (· ≤ t) then return ({s with stop := none},.quit)
  if let some input := s.staged then
    return ({s with staged := none},if !closing || input matches .display _ then input else .pump)
  let localIdle := s.replies.isEmpty && (s.notices.isEmpty || x.runtime.isNone)
  if !s.buf.isEmpty && (closing || localIdle || s.preferDisplay) then
    return ({s with staged := some (.display s.buf),buf := .empty,preferDisplay := false},.clock t)
  if closing then return (s,.clock t)
  return ({s.localInput x.runtime.isSome with preferDisplay := true},.clock t)

end Loop
end LeanGtk.Driver
