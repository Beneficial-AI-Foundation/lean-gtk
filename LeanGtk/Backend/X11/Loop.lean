import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.Portal.Appearance
import LeanGtk.Backend.Posix
import LeanGtk.Tree.FontDiscovery

/-! # Scheduling the shared display and optional bus (Plan.md §3.4, §4.9–11)

At most one service transition accompanies one display turn or short
write. Pause service input when its output batch awaits the application.
Clock ticks precede ordinary inputs. Alternate display bytes with local
work, and alternate local completions with service messages. The service
observes only the latest settled application snapshot.

A wake-up of the host for late answers sets `State.rung`. While it is set and a reply can be taken,
the wait is zero, and each turn asks for one late reply until there is none. Nothing else about
late answers reaches the plan: effects that wait for an answer do not shorten the wait.
-/

namespace LeanGtk.Driver
open DBus

/-- Local startup grants. Durations are ns. Stop after the first upload plus
the requested duration. Empty authority explicitly selects anonymous setup. -/
structure Config where
  /-- A folder with more fonts to load at the start. `none` uses only the bundled fonts. -/
  fontDirectory : Option FontDirectory := none
  /-- The local X11 display, such as `:0` or `:1.0`. `none` reads `$DISPLAY`. -/
  display : Option String := none
  /-- Path of the Xauthority file. `none` reads `$XAUTHORITY`, or else `~/.Xauthority`, and connects
  without credentials if neither is there. An empty string connects without credentials. -/
  authority : Option String := none
  /-- Size of the content, in logical pixels, for windows without `WindowOptions.initial`. It is
  moved into the bounds of the window. -/
  size : Size := ⟨640,480⟩
  /-- Device pixels per logical pixel for every window. `none` follows the monitor of each window,
  or else the `Xft.dpi` resource, or else is 1. -/
  scale : Option Scale := none
  /-- The color behind the content of every window. -/
  background : Rgba := .ofRgb 255 255 255
  /-- Nanoseconds between animation frames, by default 1/60 second. A program at rest draws no
  frames. -/
  interval : Duration := 16666667
  /-- Quit this many nanoseconds after the first frame was sent, for tests and measurements. `none`
  runs until the program ends. -/
  stopAfter : Option Duration := none
  /-- Name in the strip above full-screen windows, and for the input method. It is not the window
  title. -/
  applicationName : String := "LeanGtk"
  /-- On X11, the class of every window. The desktop groups windows by it and finds the menu entry
  whose `StartupWMClass` is the same. Printable Latin-1, not empty. -/
  windowClass : String := "LeanGtk"
  /-- On X11, the icon of every window, in one or several sizes. The desktop picks the best one.
  Elsewhere the icon comes with the installed program (`docs/tutorial.md`). -/
  icons : Array Image := #[]
  /-- Draw through memory shared with a server on this machine that offers MIT-SHM 1.2.
  False sends every pixel over the socket and never asks for the extension. -/
  sharedMemory : Bool := true
  /-- Let an X11 server with the Present extension pace animations by its refreshes instead of
  the timer. Off by default, and then the extension is never asked for. Without the extension,
  after a refusal and while answers are late, the timer paces them (`docs/perf/pacing.md`). -/
  vsync : Bool := false
  /-- Let a frame on X11 show the newest waiting pointer sample instead of the oldest. With it on you
  promise that nothing outside the window tree depends on intermediate positions. Dragging, hover
  handlers, gestures and secure targets still get every sample. Off by default
  (`docs/perf/latency.md`). -/
  latching : Bool := false
/-- Complete nonempty frames flushed to the socket, with monotone ns samples.
These are client submissions, independent of server scanout. -/
structure Stats where
  /-- The exit code. 0 is a normal end, 1 a lost display connection before the program started. -/
  code : UInt32 := 0
  /-- Number of window frames sent. -/
  frames : Nat := 0
  /-- When the first frame was sent, in nanoseconds of the monotonic clock. Zero if there was
  none. -/
  first : Instant := 0
  /-- When the latest frame was sent, on the same clock. -/
  last : Instant := 0
  /-- The first terminal bus failure, independent of the application's exit status. -/
  busError : Option Error := none
  /-- Commands that were refused, or that this driver cannot carry out, cursors that the X server did
  not give, late answers for which no effect waited, and key tables of XKB that could not be read. They
  do not end the run. -/
  refused : Nat := 0
  /-- Why the first of them was. The commands come before the late answers. -/
  refusal : Option Error := none
  deriving Repr

/-- Count refused commands and keep the first reason. -/
def Stats.refuse (s : Stats) (reasons : List Error) : Stats :=
  {s with refused := s.refused + reasons.length,refusal := s.refusal <|> reasons.head?}

/-- Nanoseconds spanning frames minus one intervals. -/
def Stats.elapsed (s : Stats) := s.last - s.first

/-- An application message targets an exact live window generation.
Neither it nor a global appearance change constitutes a user activation. -/
inductive Notice (μ : Type) where
  | assist (owner : WindowRoster.Owner) (action : Windows.Assist)
  | message (owner : WindowRoster.Owner) (value : μ)
  | appearance (value : Appearance)
  | settings (value : Portal.Settings.Preferences)

/-- An explicit service grant. The host trusts these handlers with access
to the current application snapshot and the named local endpoint. -/
structure Bus (σ μ : Type) where
  Model : Type
  config : Pump.Config Model (Windows.State σ μ .default) (Notice μ)

/-- Opt into the settings portal with `Driver.runWithBus app (Driver.settings address)`.
This dedicated grant neither reads application snapshots nor captures commands.
As with other explicit bus grants, a failure to open the socket fails startup.
After connection, owner loss and disconnect remove only the portal layer.
The display retains XSETTINGS even when a portal preference masks it. -/
def settings {σ μ : Type} (address : Address) : Bus σ μ :=
  let cfg := Portal.Appearance.config .default address
  let route := fun (s : Portal.Appearance.State) (d : Pump.Decision Portal.Appearance.State Appearance) =>
    let messages : Array (Notice μ) := if s.preferences == d.model.preferences then #[]
      else #[.settings d.model.preferences]
    {d with messages : Pump.Decision Portal.Appearance.State (Notice μ)}
  { Model := Portal.Appearance.State
    config := {
      address,initial := cfg.initial,issued := cfg.issued
      startup := fun s caller => route s <$> cfg.startup s caller
      receive := fun s event => route s <$> cfg.receive s event
      application := fun s _ => .ok {model := s}
      disconnected := fun s => if s.preferences == {} then #[] else #[.settings {}] } }

namespace Loop
variable {β σ μ ε ρ : Type}

/-- Runtime details shared with the pure service handlers. -/
abbrev Snapshot (σ μ : Type) := Windows.State σ μ .default

open WindowRoster (Owner)
open Commands (Receipt)

/-- Supply at most one receipt per settled snapshot. Time is relative
to the runtime epoch. Only a selected operation can request entropy.
`window` is the X11 window that the receipt came from, or 0. -/
structure Update (σ μ ε : Type) where
  windows : Snapshot σ μ
  now : Instant
  source : Option (Owner × Receipt μ ε) := none
  needsToken : Bool := false
  entropy : ByteArray := .empty
  window : UInt32 := 0

/-- Service-specific scheduling policy. Selected records are charged by
payload bytes. A pending protected write must pass permit at offset zero.
`unserved` answers a receipt that the service never got, because the connection is gone; without an
answer there `rejected` gives one for those that were in the queue. `refused` is how many commands the
model has refused so far, with the first reason, for `Stats`. -/
structure Hooks (β σ μ ε : Type) where
  capture : Receipt μ ε → Option Nat := fun _ => none
  needsToken : Receipt μ ε → Bool := fun _ => false
  canStart : β → Bool := fun _ => true
  needsCheck : β → Bool := fun _ => false
  protectedWrite : β → Bool := fun _ => false
  permit : β → Snapshot σ μ → Instant → Bool := fun _ _ _ => false
  rejected : Owner → Option (Notice μ) := fun _ => none
  unserved : Owner × Receipt μ ε → Option (Notice μ) := fun _ => none
  refused : β → Nat × Option Error := fun _ => (0,none)

/-- Trusted pump handlers with explicit scheduling hooks. -/
structure Grant (σ μ ε : Type) where
  Model : Type
  config : Pump.Config Model (Update σ μ ε) (Notice μ)
  hooks : Hooks Model σ μ ε := {}

/-- Snapshot-only services receive no commands. -/
def snapshots (cfg : Pump.Config β (Snapshot σ μ) (Notice μ)) :
    Pump.Config β (Update σ μ ε) (Notice μ) :=
  {cfg with application := fun model u => cfg.application model u.windows}

/-- A single opt-in service with a bounded outstanding write or handshake. -/
structure Service (β σ μ ε : Type) where
  pump : Pump.State β (Update σ μ ε) (Notice μ) .default
  hooks : Hooks β σ μ ε
  queue : Array (Owner × Receipt μ ε) := #[]
  cost : Nat := 0
  excess : Option Error := none
  pendingUntil : Option Instant := none
  disconnect : β → Array (Notice μ)
  deadline : Option Instant
  dirty : Bool := true
  preferWrite : Bool := true
  preferRead : Bool := false

/-- One service turn, chosen after observing both directions of readiness. -/
inductive Work (σ μ ε : Type) where
  | read (budget : Nat)
  | write (bytes : ByteArray) (offset : Nat)
  | step (input : Pump.Input (Update σ μ ε))
  | idle

@[noinline] private def stall : Duration := 10000000000
@[noinline] private def operationTimeout : Duration := 60000000000

/-- Give authentication a fixed deadline, even when no bus bytes arrive. -/
def start (cfg : Pump.Config β (Update σ μ ε) (Notice μ)) (uid : UInt32) (t : Instant)
    (hooks : Hooks β σ μ ε := {}) :
    Result (Service β σ μ ε) := do
  return {pump := ← Pump.start .default cfg uid,hooks,
          disconnect := cfg.disconnected,deadline := some (t+stall)}

private def Service.runnable (b : Service β σ μ ε) :=
  b.dirty || b.hooks.needsCheck b.pump.model ||
    (!b.queue.isEmpty && b.hooks.canStart b.pump.model)

private def Service.collect (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    Service β σ μ ε := Id.run do
  let mut b := b
  for o in out.outputs do
    for item in o.records do
      if let some n := b.hooks.capture item.2 then
        -- The service is lost. Keep the rest of the batch only for its answers.
        if b.excess.isSome then
          b := {b with queue := b.queue.push item}
          continue
        if let .error e := Limits.default.check .eventQueue (b.queue.size+1) then
          b := {b with excess := some e,queue := b.queue.push item}
          continue
        if let .error e := Limits.default.check .displayReply (b.cost+n) then
          b := {b with excess := some e,queue := b.queue.push item}
          continue
        b := {b with queue := b.queue.push item,cost := b.cost+n}
  return b

private def Service.rejected (b : Service β σ μ ε) :=
  b.queue.filterMap fun item => b.hooks.unserved item <|> b.hooks.rejected item.1

/-- Retain at most one service notification batch. The display offset
tracks short writes without repeating command handling. -/
structure State (β σ μ ε ρ : Type) where
  service : Option (Service β σ μ ε) := none
  inputOpen : Bool := false
  inputReady : Option (Result Posix.Ready) := none
  preferInput : Bool := false
  preferInputWrite : Bool := true
  notices : List (Notice μ) := []
  replies : List (X11.Multi.Input μ ρ) := []
  staged : Option (X11.Multi.Input μ ρ) := none
  preferDisplay : Bool := true
  preferBus : Bool := true
  buf : ByteArray := .empty
  off : Nat := 0
  stallAt : Option Instant := none
  grabUntil : Option Instant := none
  stop : Option Instant := none
  lost : Bool := false
  /-- The outcome of the copies that the last output asked for. -/
  filled : Option Bool := none
  /-- `MultiSession.State.refusedMaps` as far as `stats` has it. -/
  refusedMaps : Nat := 0
  stats : Stats := {}
  /-- The host was woken for late answers, and has not yet said that it has no more. -/
  rung : Bool := false
  /-- The answer to a command for a service that is lost. The host sets it from the hooks. -/
  unserved : Owner × Receipt μ ε → Option (Notice μ) := fun _ => none

/-- Bytes of the display server that were read and that the session has not got: those of the buffer, and those of
the inputs that are ready. -/
def State.waiting (s : State β σ μ ε ρ) : Nat :=
  s.buf.size + (s.staged.map (·.arrived)).getD 0 + (s.replies.map (·.arrived)).sum

/-- Bytes of the input method in the input that is ready for the next turn. -/
def State.typed (s : State β σ μ ε ρ) : Nat := (s.staged.map (·.typed)).getD 0

/-- Little is ready beside the bytes of the display server: at most one read of the input method, and at most one
reply, which has no bytes of either. -/
def State.Slight (s : State β σ μ ε ρ) : Prop :=
  s.typed ≤ 65536 ∧ s.replies.length ≤ 1 ∧ ∀ i ∈ s.replies, i.typed = 0

/-- Whether the service takes this command. Such a command is not refused by the loop. -/
def State.serves (s : State β σ μ ε ρ) (r : Receipt μ ε) : Bool :=
  s.service.any fun b => (b.hooks.capture r).isSome

/-- The answer to a command that comes too late for the service. A service that is over its budget gives
the answer that its queue would get, a lost one the answer that the host has set. -/
def State.tooLate (s : State β σ μ ε ρ) (item : Owner × Receipt μ ε) : Option (Notice μ) :=
  match s.service with
  | none => s.unserved item
  | some b => if (b.hooks.capture item.2).isSome then b.hooks.unserved item <|> b.hooks.rejected item.1
    else none

/-- The answers to the commands of a batch that a lost service would have taken, within the limit for
notices. Empty while there is a service. A service whose queue went over its budget counts as lost here:
it takes no further batch, and its next turn ends it with an error. -/
def State.orphans (s : State β σ μ ε ρ) (out : X11.Multi.Output μ ε) : List (Notice μ) :=
  if s.service.any (·.excess.isNone) then []
  else (out.outputs.toList.flatMap fun o => o.records.toList.filterMap s.tooLate).take
    (Limits.default.eventQueue - s.notices.length)

/-- What to send to the bus when the program ends, at most once and without waiting for a reply. -/
def State.parting (s : State β σ μ ε ρ) : ByteArray :=
  (s.service.map (·.pump.parting)).getD .empty

/-- Plan a single poll. The display may still need to read under write pressure. -/
structure Plan where
  /-- Nanoseconds to wait at most. None waits for a descriptor only. -/
  waitNs : Option Duration
  readLimit : Nat
  writing : Bool
  bus : Bool
  busWriting : Bool
  retryWrite : Bool

/-- The wait in whole milliseconds, rounded up so that it never ends early. -/
def Plan.timeoutMs (p : Plan) : Option Nat := p.waitNs.map fun ns => (ns + 999999) / 1000000

/-- Retain short writes. Count only completed uploads. When multiple
publications occur under bus pressure, refresh once with the latest state. -/
def State.sent (s : State β σ μ ε ρ) (out : X11.Multi.Output μ ε) (n : Nat)
    (stopAfter : Option Duration) (t : Instant) (critical := false) : Result (State β σ μ ε ρ) := do
  -- One absolute half-second budget, never extended by fragments.
  let grabUntil := if critical then some (s.grabUntil.getD (t+500000000)) else none
  if grabUntil.any (· ≤ t) then throw (.protocol "X11" "settings grab timed out")
  let s := {s with grabUntil}
  let off := s.off+n
  if off > out.display.size then throw (.protocol "X11" "invalid display write count")
  if off < out.display.size then
    if n == 0 && s.stallAt.any (· ≤ t) then throw (.protocol "X11" "display write stalled")
    let stallAt := if n != 0 || s.stallAt.isNone then some (t+stall) else s.stallAt
    return {s with off,stallAt}
  if critical then return {s with off,stallAt := none}
  let changed := out.outputs.any fun o =>
    !o.processed.isEmpty || !o.frames.isEmpty || !o.removed.isEmpty || !o.added.isEmpty
  let service := s.service.map fun b =>
    -- After an excess the queue only waits for its answers. A later batch does not make it longer.
    {(if b.excess.isSome then b else b.collect out) with dirty := changed || b.dirty}
  let next := {s with off,stallAt := none,service,notices := s.notices ++ s.orphans out}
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

private def Service.deferred (b : Service β σ μ ε)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) : Bool :=
  b.hooks.protectedWrite b.pump.model && (b.pump.write?.any (·.2 == 0)) &&
    (snapshot x out).isNone

/-- Longest single wait: 2^31 - 1 milliseconds, about 24 days. -/
@[noinline] def longestWait : Duration := 2147483647000000

/-- Exact time from `t` to the earliest deadline, zero if it has passed. Without a deadline
there is no wake-up. A wait cut off at the longest one ends early once in 24 days, and the
loop then waits for the rest. -/
def remaining (t : Instant) (wake : List (Option Instant)) : Option Duration :=
  wake.reduceOption.min?.map fun d => min longestWait (d - t)

/-- A new task completion is sampled only when it can be staged. -/
def State.checkJobs (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) : Bool :=
  !x.critical && !x.inputWaiting && s.off == out.display.size && !x.closing && !out.more && s.staged.isNone

/-- Remember a wake-up until the loop can ask for late answers. -/
def State.hear (s : State β σ μ ε ρ) (woken : Bool) : State β σ μ ε ρ :=
  {s with rung := s.rung || woken}

/-- The host was asked for one late answer. If it had one, it must be asked again before a wait
that can block: one wake-up can stand for many answers. -/
def State.asked (s : State β σ μ ε ρ) (more : Bool) : State β σ μ ε ρ := {s with rung := more}

/-- The plan without regard to late answers.
Never block with work already staged or a runnable internal step.
Read from the display server only what the decoder has room for, with what waits already. -/
def State.planned (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant) : Plan :=
  let writing := s.off < out.display.size
  let link := s.service.filter fun b =>
    !x.critical && !x.closing && (s.notices.isEmpty || b.pump.write?.isSome)
  let internal := link.any fun b =>
    b.excess.isSome || b.pump.more || (b.runnable && b.pump.canSubmit && (snapshot x out).isSome)
  let localWork := !x.inputWaiting && !x.critical && !x.closing && (!s.replies.isEmpty || (!s.notices.isEmpty && x.runtime.isSome))
  let staged := if x.critical then s.staged matches some (.display _) else s.staged.isSome
  let display := !s.buf.isEmpty && !x.inputWaiting
  let immediate := internal || (!writing && (out.more || staged || display || localWork))
  let task := if jobs && !x.closing && !x.inputWaiting then some (t+2000000) else none
  -- The native pair poll always watches reads. Once the bus input
  -- budget is full, retry nonblocking output on a short timer instead
  -- of spinning on unread data or a hangup.
  let retry := link.any fun b => b.pump.write?.isSome &&
    (b.pump.readLimit == 0 || b.deferred x out)
  let retryAt := if retry then some (t+1000000) else none
  let wake := if x.critical then [s.grabUntil] else if writing then [s.stallAt] else
    [if x.closing then none else s.stop,out.wakeAt,task]
  let wait := if immediate then some 0 else remaining t (retryAt :: (link.bind (·.deadline)) ::
    (link.bind (·.pendingUntil)) :: wake)
  let held := (s.staged.map (·.arrived)).getD 0
  let budget := if writing then Limits.default.displayReply - x.buffered - s.waiting
    else if (s.staged.isNone || (x.critical && held == 0)) && s.buf.isEmpty then
      min out.readLimit (Limits.default.displayReply - x.buffered - s.waiting) else 0
  ⟨wait,budget,writing,link.isSome,link.any (·.pump.write?.isSome),retry⟩

/-- As `planned`, but do not block while there may be a late answer that can be taken now. -/
def State.plan (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant) : Plan :=
  let p := s.planned x out jobs t
  if s.rung && s.checkJobs x out then {p with waitNs := some 0} else p

/-- A pending batch can still finish writing. Backpressure prevents
subsequent callbacks from growing the service notification queue. -/
def State.work (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (r : Posix.Ready) (t : Instant) : Result (Work σ μ ε) := do
  let some b := s.service | return .idle
  let p := b.pump
  if let some e := b.excess then throw e
  if b.pendingUntil.any (· ≤ t) then throw (.protocol "D-Bus" "operation timed out")
  if b.deadline.any (· ≤ t) then throw (.protocol "D-Bus" "handshake or write stalled")
  if p.more then return .step .pump
  let read := p.readLimit != 0 && (r.readable || r.hangup || r.error)
  if let some (bytes,off) := p.write? then
    if off == 0 && b.hooks.protectedWrite p.model && (r.hangup || r.error) then
      throw (.protocol "D-Bus" "peer lost before dispatch")
    if b.deferred x out then return .idle
    if r.writable && (b.preferWrite || !read) then return .write bytes off
    if read then return .read p.readLimit
    if r.error || r.hangup then throw (.protocol "D-Bus" "write side disconnected")
    return .idle
  if b.runnable && p.canSubmit && (!b.preferRead || !read) then
    if let some windows := snapshot x out then
      let source := if b.hooks.canStart p.model then b.queue[0]? else none
      let needsToken := source.any fun item => b.hooks.needsToken item.2
      let window := ((source.bind fun item => x.session.bind (·.windowOf item.1)).map (·.id)).getD 0
      return .step (.application {windows,now := t-x.epoch,source,needsToken,window})
  return if read then .read p.readLimit else .idle

/-- Evaluate under the transport lock on every attempt to start a batch.
Unsettled runtime state never authorizes a protected write. -/
def State.permit (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : Bool :=
  s.service.any fun b => !b.hooks.protectedWrite b.pump.model ||
    (snapshot x out).any fun windows => b.hooks.permit b.pump.model windows (t-x.epoch)

/-- A transport failure retires only the optional service. Preserve the
first terminal diagnostic and deliver disconnect notifications once. -/
def State.failed (s : State β σ μ ε ρ) (err : Error) : State β σ μ ε ρ :=
  match s.service with
  | none => s
  | some b =>
    let last := b.disconnect b.pump.model ++ b.rejected
    if last.size + s.notices.length ≤ Limits.default.eventQueue then
      {s with service := none,notices := s.notices ++ last.toList,stats.busError := some err}
    else {s with
      service := none,stats.busError := some
        (.limitExceeded .eventQueue (last.size+s.notices.length) Limits.default.eventQueue)}

/-- What the program is told when the service is lost, for proofs outside this file: the answers of the
model, then one for each command in the queue. -/
theorem State.failed_notices (s : State β σ μ ε ρ) (b : Service β σ μ ε) (err : Error)
    (hs : s.service = some b)
    (room : s.notices.length + (b.disconnect b.pump.model).size + b.queue.size ≤ Limits.default.eventQueue) :
    (s.failed err).service = none ∧ (s.failed err).notices = s.notices ++ (b.disconnect b.pump.model ++
      b.queue.filterMap fun item => b.hooks.unserved item <|> b.hooks.rejected item.1).toList := by
  have few : b.rejected.size ≤ b.queue.size := Array.size_filterMap_le
  have fits : (b.disconnect b.pump.model ++ b.rejected).size + s.notices.length ≤
      Limits.default.eventQueue := by
    rw [Array.size_append]; omega
  unfold failed
  simp only [hs]
  rw [ite_eq_left fits]
  exact ⟨rfl,rfl⟩

/-- Advance exactly once. Switch direction after a successful transfer.
Only forward progress on a pending batch renews its stall timeout. -/
def State.serviceStep (s : State β σ μ ε ρ) (input : Pump.Input (Update σ μ ε)) (t : Instant) :
    State β σ μ ε ρ := Id.run do
  let some b := s.service | return s
  if (input matches .eof) && b.pump.write?.isSome && b.hooks.protectedWrite b.pump.model then
    return s.failed (.protocol "D-Bus" "peer closed during dispatch")
  let output := Pump.step b.pump input
  match output with
  | .error e => return s.failed e
  | .ok o =>
    let state := o.state
    let messages := if state.closed then o.messages ++ b.rejected else o.messages
    let count := s.notices.length + messages.size
    if count > Limits.default.eventQueue then
      return s.failed (.limitExceeded .eventQueue count Limits.default.eventQueue)
    let notices := s.notices ++ messages.toList
    let (before,_) := b.hooks.refused b.pump.model
    let (after,reason) := b.hooks.refused state.model
    let s := if before < after then {s with
        stats.refused := s.stats.refused + (after-before),stats.refusal := s.stats.refusal <|> reason}
      else s
    if state.closed then return {s with service := none,notices}
    let written := match input with | .written n => n != 0 | _ => false
    let deadline := if state.uniqueName.isNone then b.deadline
      else if state.write?.isNone then none
      else if b.deadline.isNone || written || b.pump.uniqueName.isNone then some (t+stall)
      else b.deadline
    let application := input matches .application _
    let pendingUntil := if state.uniqueName.isNone || b.hooks.canStart state.model then none
      else some (b.pendingUntil.getD (t+operationTimeout))
    let consumed := match input with | .application u => u.source.isSome | _ => false
    let b := if consumed then
        let charge := (b.queue[0]?.bind fun item => b.hooks.capture item.2).getD 0
        {b with queue := b.queue.extract 1 b.queue.size,cost := b.cost-charge}
      else b
    let b := {b with
      pump := state,deadline,pendingUntil,dirty := b.dirty && !application,
      preferWrite := !(input matches .written _),preferRead := application}
    return {s with service := some b,notices}

/-- Select one local source without starving an already queued reply or
bus action. Leave actions queued until X11 has launched the runtime. -/
private def State.localInput (s : State β σ μ ε ρ) (running : Bool) : State β σ μ ε ρ := Id.run do
  if running && (s.preferBus || s.replies.isEmpty) then
    if let n::ns := s.notices then
      let input := match n with
        | .assist owner a => X11.Multi.Input.assist owner a
        | .message owner msg => X11.Multi.Input.service owner msg
        | .appearance value => .appearance value
        | .settings value => .settings value
      return {s with staged := some input,notices := ns,preferBus := false}
  return {s with staged := s.replies.head?,replies := s.replies.drop 1,preferBus := true}

/-- Count the answers of XKB that the display session refused since the last call. -/
def State.tally (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default) : State β σ μ ε ρ :=
  let seen := (x.session.map (·.refusedMaps)).getD 0
  let new := List.replicate (seen-s.refusedMaps) (Error.protocol "XKB" "key symbols refused")
  if new.isEmpty then s else {s with refusedMaps := seen,stats := s.stats.refuse new}

/-- Choose the next backend input after the display batch has been sent.
A clock sample always precedes staged notifications and display bytes. -/
def State.next (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : State β σ μ ε ρ × X11.Multi.Input μ ρ := Id.run do
  let s := s.tally x
  let s := {s with off := 0}
  if s.lost then return ({s with lost := false},.disconnected)
  if let some serial := out.withdrawn then return (s,.withdrawn serial)
  if let some copied := s.filled then return ({s with filled := none},.filled copied)
  if out.more then return (s,.pump)
  if x.critical then
    if let some (.display bytes) := s.staged then return ({s with staged := none},.display bytes)
    if !s.buf.isEmpty then return ({s with buf := .empty},.display s.buf)
    return (s,.pump)
  let closing := x.closing
  let s := if closing then {s with stop := none} else s
  if s.stop.any (· ≤ t) then return ({s with stop := none},.quit)
  if let some input := s.staged then
    return ({s with staged := none},if !closing || input matches .display _ then input else .pump)
  -- Only readiness is held across the clock. Recompute the actual write
  -- suffix, input budget and retirement state before performing the syscall.
  if s.inputReady.isSome || x.inputWaiting then return (s,.clock t)
  let localIdle := s.replies.isEmpty && (s.notices.isEmpty || x.runtime.isNone)
  if !s.buf.isEmpty && (closing || localIdle || s.preferDisplay) then
    return ({s with staged := some (.display s.buf),buf := .empty,preferDisplay := false},.clock t)
  if closing then return (s,.clock t)
  return ({s.localInput x.runtime.isSome with preferDisplay := true},.clock t)

private theorem State.localInput_rung (s : State β σ μ ε ρ) (running : Bool) :
    (s.localInput running).rung = s.rung := by
  simp only [State.localInput,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem State.tally_rung (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default) :
    (s.tally x).rung = s.rung := by
  unfold State.tally
  dsimp only
  split <;> rfl

/-- Choosing the next input leaves the mark of a wake-up as it is, for proofs outside this file. -/
theorem State.next_rung (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : (s.next x out t).1.rung = s.rung := by
  simp only [State.next,Id.run,pure]
  repeat' split
  all_goals first
    | exact s.tally_rung x
    | exact (State.localInput_rung _ _).trans (s.tally_rung x)

private theorem State.localInput_off (s : State β σ μ ε ρ) (running : Bool) :
    (s.localInput running).off = s.off := by
  simp only [State.localInput,Id.run,pure]
  repeat' split
  all_goals rfl

/-- Every newly selected input starts its next display batch at byte zero. -/
theorem State.next_off (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : (s.next x out t).1.off = 0 := by
  simp only [State.next,Id.run,pure]
  repeat' split
  all_goals first | rfl | exact State.localInput_off _ _

/-- After a batch with a withdrawn claim the backend hears of the refusal first, unless the
connection is lost, which ends every transaction. -/
theorem State.next_withdrawn {s : State β σ μ ε ρ} {x : X11.Multi.State σ μ ε ρ .default}
    {out : X11.Multi.Output μ ε} {serial : Nat} (t : Instant) (replaced : out.withdrawn = some serial) :
    (s.next x out t).2 = if s.lost then .disconnected else .withdrawn serial := by
  have same : (s.tally x).lost = s.lost := by
    unfold State.tally
    dsimp only
    split <;> rfl
  simp only [State.next,Id.run,pure,same,replaced]
  split <;> rfl

/-- One step of the service queue, retaining even over-budget records for
later refusal. Only the first failed charge is recorded. -/
def Service.record (b : Service β σ μ ε) (item : Owner × Receipt μ ε) : Service β σ μ ε :=
  match b.hooks.capture item.2 with
  | none => b
  | some n =>
    let queued := {b with queue := b.queue.push item}
    if b.excess.isSome then queued else
    match Limits.default.check .eventQueue (b.queue.size+1) with
    | .error e => {queued with excess := some e}
    | .ok _ =>
      match Limits.default.check .displayReply (b.cost+n) with
      | .error e => {queued with excess := some e}
      | .ok _ => {queued with cost := b.cost+n}

private theorem yield_fold {α γ : Type} {xs : List α} {a : γ}
    {f : α → γ → Id (ForInStep γ)} {g : γ → α → γ}
    (step : ∀ x s, f x s = ForInStep.yield (g s x)) :
    (forIn xs a f : Id γ) = xs.foldl g a := by
  have eq : f = fun x s => pure (ForInStep.yield (g s x)) := funext fun x => funext (step x)
  rw [eq,List.forIn_pure_yield_eq_foldl]
  rfl

private theorem Service.collect_eq (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    b.collect out = (out.outputs.toList.flatMap (·.records.toList)).foldl Service.record b := by
  simp only [Service.collect,← Array.forIn_toList,List.foldl_flatMap,Id.run,bind,pure]
  apply yield_fold
  intro o s
  apply congrArg ForInStep.yield
  apply yield_fold
  intro item cur
  simp only [record]
  cases cap : cur.hooks.capture item.2 with
  | none => rfl
  | some n =>
    dsimp only
    cases cur.excess.isSome <;> cases Limits.default.check .eventQueue (cur.queue.size+1) <;>
      cases Limits.default.check .displayReply (cur.cost+n) <;> rfl

/-- Service state when an entire ordinary batch has reached the display.
Records are read from the visible reports, in order, including duplicates.
A service that is already over its budget takes nothing. -/
def Service.gather (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :=
  let changed := out.outputs.any fun o =>
    !o.processed.isEmpty || !o.frames.isEmpty || !o.removed.isEmpty || !o.added.isEmpty
  let records := out.outputs.toList.flatMap (·.records.toList)
  {(if b.excess.isSome then b else records.foldl Service.record b) with dirty := changed || b.dirty}

/-- Error precedence for the display send. A failure exits before collection. -/
theorem State.sent_error (s : State β σ μ ε ρ) (out : X11.Multi.Output μ ε) (n : Nat)
    (stopAfter : Option Duration) (t : Instant) (critical : Bool) (err : Error) :
    s.sent out n stopAfter t critical = .error err ↔
      if (if critical then some (s.grabUntil.getD (t+500000000)) else none).any (· ≤ t) then
        err = .protocol "X11" "settings grab timed out"
      else if s.off+n > out.display.size then
        err = .protocol "X11" "invalid display write count"
      else if s.off+n < out.display.size then
        n = 0 ∧ s.stallAt.any (· ≤ t) = true ∧ err = .protocol "X11" "display write stalled"
      else False := by
  simp only [State.sent,bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure]
  repeat' split
  all_goals simp_all <;> exact eq_comm

/-- Exact progress and disposition of the service for a successful display
write. Short writes and critical batches preserve the whole service. -/
theorem State.sent_service {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n : Nat}
    {stopAfter : Option Duration} {t : Instant} {critical : Bool}
    (ok : s.sent out n stopAfter t critical = .ok next) :
    next.off = s.off+n ∧ next.off ≤ out.display.size ∧
    (if s.off+n < out.display.size ∨ critical then
      next.service = s.service ∧ next.notices = s.notices
    else
      next.service = s.service.map (·.gather out) ∧ next.notices = s.notices ++ s.orphans out) := by
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | split at ok | contradiction
  all_goals cases ok
  all_goals refine ⟨rfl, Nat.le_of_not_gt (by assumption), ?_⟩
  all_goals split <;> first
    | exact ⟨rfl,rfl⟩
    | exact ⟨by simp only [Service.gather,Service.collect_eq],rfl⟩
    | grind

/-- The deadline after a short write: ten seconds after the last byte that was sent. -/
theorem State.sent_deadline {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n : Nat}
    {stopAfter : Option Duration} {t : Instant} {critical : Bool}
    (ok : s.sent out n stopAfter t critical = .ok next) (short : next.off < out.display.size) :
    ∃ d, next.stallAt = some d ∧
      ((n ≠ 0 ∨ s.stallAt = none) ∧ d = t+10000000000 ∨ (n = 0 ∧ s.stallAt = some d ∧ t < d)) := by
  have off := (State.sent_service ok).1
  rw [off] at short
  clear off
  simp only [State.sent,short,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | split at ok | contradiction
  all_goals
    cases ok
    by_cases zero : n = 0
    · cases held : s.stallAt with
      | none => exact ⟨t+10000000000,by simp_all [stall],.inl ⟨.inr rfl,rfl⟩⟩
      | some d => exact ⟨d,by simp_all,.inr ⟨zero,rfl,by simp_all⟩⟩
    · exact ⟨t+10000000000,by simp_all [stall],.inl ⟨.inl zero,rfl⟩⟩

/-- While an output waits, the server's own bytes are read only as far as the decoder may hold them. -/
theorem State.plan_read (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant) (waits : s.off < out.display.size) :
    (s.plan x out jobs t).writing = true ∧ ((s.plan x out jobs t).readLimit = 0 ∨
      (s.plan x out jobs t).readLimit + x.buffered + s.buf.size ≤ Limits.default.displayReply) := by
  have same : (s.plan x out jobs t).writing = (s.planned x out jobs t).writing ∧
      (s.plan x out jobs t).readLimit = (s.planned x out jobs t).readLimit := by
    unfold State.plan
    dsimp only
    split <;> exact ⟨rfl,rfl⟩
  rw [same.1,same.2]
  simp only [State.planned,State.waiting,waits,decide_true,↓reduceIte,true_and]
  omega

/-- A plan never asks for more of the server than the decoder has room for, with what waits already. -/
theorem State.plan_room (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant) :
    (s.plan x out jobs t).readLimit = 0 ∨
      (s.plan x out jobs t).readLimit + x.buffered + s.waiting ≤ Limits.default.displayReply := by
  have same : (s.plan x out jobs t).readLimit = (s.planned x out jobs t).readLimit := by
    unfold State.plan
    dsimp only
    split <;> rfl
  rw [same]
  simp only [State.planned]
  repeat' split
  all_goals omega

private theorem State.localInput_waiting (s : State β σ μ ε ρ) (running : Bool) :
    (s.localInput running).waiting ≤ s.waiting ∧ (s.Slight → (s.localInput running).Slight) := by
  have reply : ({s with staged := s.replies.head?,replies := s.replies.drop 1,preferBus := true} :
      State β σ μ ε ρ).waiting ≤ s.waiting ∧
      (s.Slight → ({s with staged := s.replies.head?,replies := s.replies.drop 1,preferBus := true} :
        State β σ μ ε ρ).Slight) := by
    unfold State.Slight State.waiting State.typed
    cases s.replies <;> simp +contextual <;> omega
  simp only [State.localInput,Id.run,pure]
  split
  · split
    · rename_i n _ _
      unfold State.Slight State.waiting State.typed
      cases n <;> simp +contextual [X11.Multi.Input.arrived,X11.Multi.Input.typed] <;> omega
    · exact reply
  · exact reply

-- What each way to take an input does with the two counts. `a` is the loop state before, `b` after.
private theorem took {a b : State β σ μ ε ρ} {i j : X11.Multi.Input μ ρ} (h : a.staged = some i)
    (buf : b.buf = a.buf) (staged : b.staged = none) (replies : b.replies = a.replies)
    (small : j.arrived ≤ i.arrived) : b.waiting + j.arrived ≤ a.waiting ∧ (a.Slight → b.Slight) := by
  unfold State.Slight State.waiting State.typed
  rw [h,buf,staged,replies]
  simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none]
  exact ⟨by omega,fun few => ⟨Nat.zero_le _,few.2⟩⟩

private theorem drained {a b : State β σ μ ε ρ} (buf : b.buf = .empty) (staged : b.staged = a.staged)
    (replies : b.replies = a.replies) :
    b.waiting + (X11.Multi.Input.display (μ := μ) (ρ := ρ) a.buf).arrived ≤ a.waiting ∧ (a.Slight → b.Slight) := by
  unfold State.Slight State.waiting State.typed
  rw [buf,staged,replies]
  simp only [X11.Multi.Input.arrived,ByteArray.size_empty]
  exact ⟨by omega,id⟩

private theorem shifted {a b : State β σ μ ε ρ} {t : Instant} (buf : b.buf = .empty) (staged : b.staged = some (.display a.buf))
    (replies : b.replies = a.replies) :
    b.waiting + (X11.Multi.Input.clock (μ := μ) (ρ := ρ) t).arrived ≤ a.waiting ∧ (a.Slight → b.Slight) := by
  unfold State.Slight State.waiting State.typed
  rw [buf,staged,replies]
  simp only [X11.Multi.Input.arrived,X11.Multi.Input.typed,ByteArray.size_empty,Option.map_some,Option.getD_some]
  exact ⟨by omega,fun few => ⟨Nat.zero_le _,few.2⟩⟩

/-- Choosing the next input moves the bytes that wait and adds none. -/
theorem State.next_waiting (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) :
    (s.next x out t).1.waiting + (s.next x out t).2.arrived ≤ s.waiting ∧ (s.Slight → (s.next x out t).1.Slight) := by
  have tally : (s.tally x).waiting = s.waiting ∧ ((s.tally x).Slight ↔ s.Slight) := by
    unfold State.tally
    dsimp only
    split <;> exact ⟨rfl,.rfl⟩
  rw [← tally.1,← tally.2]
  simp only [State.next,Id.run,pure]
  generalize s.tally x = s
  have idle {b : State β σ μ ε ρ} {i : X11.Multi.Input μ ρ} (w : b.waiting = s.waiting) (y : s.Slight → b.Slight)
      (none : i.arrived = 0) : b.waiting + i.arrived ≤ s.waiting ∧ (s.Slight → b.Slight) := by
    rw [w,none]; exact ⟨Nat.le_refl _,y⟩
  split
  · exact idle rfl id rfl
  split
  · exact idle rfl id rfl
  split
  · exact idle rfl id rfl
  split
  · exact idle rfl id rfl
  split
  · split
    · exact took (a := {s with off := 0}) (by assumption) rfl rfl rfl (Nat.le_refl _)
    · split
      · exact drained (a := {s with off := 0}) rfl rfl rfl
      · exact idle rfl id rfl
  generalize same : (if x.closing = true then _ else _ : State β σ μ ε ρ) = r
  have w : r.waiting = s.waiting ∧ (r.Slight ↔ s.Slight) := by rw [← same]; split <;> exact ⟨rfl,.rfl⟩
  clear same idle
  rw [← w.1,← w.2]
  clear w
  split
  · exact ⟨Nat.le_refl _,id⟩
  split
  · rename_i input staged
    refine took (a := r) (i := input) staged rfl rfl rfl ?_
    dsimp only
    repeat' split
    all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _
  split
  · exact ⟨Nat.le_refl _,id⟩
  split
  · exact shifted (a := r) rfl rfl rfl
  split
  · exact ⟨Nat.le_refl _,id⟩
  · exact State.localInput_waiting r _

/-- A write leaves what waits as it is. -/
theorem State.sent_waiting {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n : Nat}
    {stopAfter : Option Duration} {t : Instant} {critical : Bool}
    (ok : s.sent out n stopAfter t critical = .ok next) : next.buf = s.buf ∧ next.staged = s.staged ∧ next.replies = s.replies := by
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | split at ok | contradiction
  all_goals cases ok
  all_goals exact ⟨rfl,rfl,rfl⟩

/-- So does the loss of the service. -/
theorem State.failed_waiting (s : State β σ μ ε ρ) (err : Error) :
    (s.failed err).buf = s.buf ∧ (s.failed err).staged = s.staged ∧
      (s.failed err).replies = s.replies := by
  unfold State.failed
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl⟩

/-- And a turn of the service. -/
theorem State.serviceStep_waiting (s : State β σ μ ε ρ) (input : Pump.Input (Update σ μ ε)) (t : Instant) :
    (s.serviceStep input t).buf = s.buf ∧ (s.serviceStep input t).staged = s.staged ∧
      (s.serviceStep input t).replies = s.replies := by
  simp only [State.serviceStep,Id.run,pure]
  repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | exact s.failed_waiting _

/-! ## Service scheduling and snapshots -/

variable {s : State β σ μ ε ρ} {x : X11.Multi.State σ μ ε ρ .default}
  {out : X11.Multi.Output μ ε} {t : Instant} {r : Posix.Ready}

/-- A completed window budget available to the bus. Neither a closing
display nor a pending continuation is a valid authorization snapshot. -/
def Settled (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
    (m : Windows.Machine σ μ ε ρ .default) : Prop :=
  x.closing = false ∧ out.more = false ∧ x.runtime = some m ∧ m.busy = false

private theorem snapshot_iff {windows : Snapshot σ μ} :
    snapshot x out = some windows ↔ ∃ m, Settled x out m ∧ windows = m.state := by
  cases rt : x.runtime with
  | none => simp [snapshot,Settled,rt,guard]
  | some m =>
    cases xc : x.closing <;> cases more : out.more <;> cases busy : m.busy <;>
      simp [snapshot,Settled,rt,xc,more,busy,guard,and_assoc,failure,Alternative.failure] <;> exact eq_comm

/-- The permit predicate itself checks the protected flag and a fresh
snapshot. Write readiness and the offset are checked in the caller. -/
theorem State.permit_iff :
    s.permit x out t = true ↔ ∃ b, s.service = some b ∧
      (b.hooks.protectedWrite b.pump.model = false ∨
        ∃ m, Settled x out m ∧ b.hooks.permit b.pump.model m.state (t-x.epoch) = true) := by
  simp only [permit,Option.any_eq_true,Bool.or_eq_true,Bool.not_eq_true',snapshot_iff]
  constructor
  · rintro ⟨b,link,plain | ⟨_,⟨m,ready,rfl⟩,ok⟩⟩
    · exact ⟨b,link,.inl plain⟩
    exact ⟨b,link,.inr ⟨m,ready,ok⟩⟩
  · rintro ⟨b,link,plain | ⟨m,ready,ok⟩⟩
    · exact ⟨b,link,.inl plain⟩
    exact ⟨b,link,.inr ⟨_,⟨m,ready,rfl⟩,ok⟩⟩

/-- Check capacity failure, absolute deadlines and internal pump priority
before either submitting an update or attempting a write. -/
def Service.Available (b : Service β σ μ ε) (t : Instant) : Prop :=
  b.excess = none ∧ b.pendingUntil.any (· ≤ t) = false ∧
    b.deadline.any (· ≤ t) = false ∧ b.pump.more = false

/-- Poll information that can take precedence over a submission or write. -/
def Service.readNow (b : Service β σ μ ε) (r : Posix.Ready) : Bool :=
  b.pump.readLimit != 0 && (r.readable || r.hangup || r.error)

/-- The update before any driver-supplied entropy. A blocked service may
still be asked to recheck its retained job without taking a new receipt. -/
def Service.updateFor (b : Service β σ μ ε) (x : X11.Multi.State σ μ ε ρ .default)
    (windows : Snapshot σ μ) (t : Instant) : Update σ μ ε :=
  let source := if b.hooks.canStart b.pump.model then b.queue[0]? else none
  let needsToken := source.any fun item => b.hooks.needsToken item.2
  let window := ((source.bind fun item => x.session.bind (·.windowOf item.1)).map (·.id)).getD 0
  {windows,now := t-x.epoch,source,needsToken,window}

/-- Exact scheduling condition for an application update. -/
def Service.Submits (b : Service β σ μ ε) (r : Posix.Ready) (t : Instant) : Prop :=
  b.Available t ∧ b.pump.write? = none ∧
    (b.dirty || b.hooks.needsCheck b.pump.model ||
      (!b.queue.isEmpty && b.hooks.canStart b.pump.model)) = true ∧
    b.pump.canSubmit = true ∧ (!b.preferRead || !b.readNow r) = true

/-- The actual service application branch, including the empty source
used for rechecks and the precise first queued receipt for submissions. -/
theorem State.work_application_iff {u : Update σ μ ε} :
    s.work x out r t = .ok (.step (.application u)) ↔
    ∃ b m, s.service = some b ∧ b.Submits r t ∧ Settled x out m ∧
      u = b.updateFor x m.state t := by
  constructor
  · intro ok
    simp only [work,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' first | split at ok | contradiction
    all_goals cases ok
    all_goals
      rename_i _ b link _ cap pending deadline more _ empty sched _ windows snap can
      obtain ⟨m,settled,rfl⟩ := snapshot_iff.mp snap
      refine ⟨b,m,link,?_,settled,by simp [Service.updateFor,can]⟩
      simp only [Bool.and_eq_true] at sched
      refine ⟨⟨?_,Bool.eq_false_iff.mpr pending,Bool.eq_false_iff.mpr deadline,
        Bool.eq_false_iff.mpr more⟩,?_,sched.1.1,sched.1.2,sched.2⟩
      · cases eq : b.excess with
        | none => rfl
        | some e => exact absurd eq (cap e)
      · cases eq : b.pump.write? with
        | none => rfl
        | some pair => exact absurd eq (empty pair.1 pair.2)
  · rintro ⟨b,m,link,⟨⟨cap,pending,deadline,more⟩,empty,runnable,submit,pref⟩,ready,rfl⟩
    have snap : snapshot x out = some m.state := snapshot_iff.mpr ⟨m,ready,rfl⟩
    change b.runnable = true at runnable
    unfold Service.readNow at pref
    simp only [work,bind,Except.bind,pure,Except.pure,link,cap,pending,deadline,more,empty,
      runnable,submit,pref,snap,Bool.false_eq_true,Bool.true_and,ite_false,ite_true]
    rfl

/-- The exact write chosen by the pump. Only starting a protected batch
requires a settled snapshot and an intact peer before the separate permit
check. A continuation uses the exact pending bytes and offset. -/
def Service.Writes (b : Service β σ μ ε) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (r : Posix.Ready) (t : Instant)
    (bytes : ByteArray) (off : Nat) : Prop :=
  b.Available t ∧ b.pump.write? = some (bytes,off) ∧
    (off = 0 → b.hooks.protectedWrite b.pump.model = true →
      r.hangup = false ∧ r.error = false ∧ ∃ m, Settled x out m) ∧
    r.writable = true ∧ (b.preferWrite || !b.readNow r) = true

/-- Write scheduling is equivalent to the precise pending and ready conditions. -/
theorem State.work_write_iff {bytes : ByteArray} {off : Nat} :
    s.work x out r t = .ok (.write bytes off) ↔
    ∃ b, s.service = some b ∧ b.Writes x out r t bytes off := by
  constructor
  · intro ok
    simp only [work,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' first | split at ok | contradiction
    all_goals cases ok
    rename_i _ b link _ cap pending deadline more _ active sched intact write
    refine ⟨b,link,⟨?_,Bool.eq_false_iff.mpr pending,Bool.eq_false_iff.mpr deadline,
      Bool.eq_false_iff.mpr more⟩,write,?_,(Bool.and_eq_true ..).mp sched⟩
    · cases eq : b.excess with
      | none => rfl
      | some e => exact absurd eq (cap e)
    intro zero flag
    simp [zero,flag] at intact
    refine ⟨intact.1,intact.2,?_⟩
    cases snap : snapshot x out with
    | none => simp [Service.deferred,write,zero,flag,snap] at active
    | some windows =>
      obtain ⟨m,settled,_⟩ := snapshot_iff.mp snap
      exact ⟨m,settled⟩
  · rintro ⟨b,link,⟨cap,pending,deadline,more⟩,write,secure,wr,pref⟩
    have loss : (off == 0 && b.hooks.protectedWrite b.pump.model &&
        (r.hangup || r.error)) = false := by
      by_cases zero : off = 0
      · cases flag : b.hooks.protectedWrite b.pump.model with
        | false => simp
        | true => simp [(secure zero flag).1,(secure zero flag).2.1]
      · simp [zero]
    have allowed : b.deferred x out = false := by
      unfold Service.deferred
      rw [write]
      by_cases zero : off = 0
      · cases flag : b.hooks.protectedWrite b.pump.model with
        | false => rfl
        | true =>
          obtain ⟨m,ready⟩ := (secure zero flag).2.2
          have snap : snapshot x out = some m.state := snapshot_iff.mpr ⟨m,ready,rfl⟩
          simp [snap]
      · simp [zero]
    unfold Service.readNow at pref
    simp only [work,bind,Except.bind,pure,Except.pure,link,cap,pending,deadline,more,write,
      loss,allowed,wr,pref,Bool.false_eq_true,Bool.true_and,ite_false,ite_true]

/-! ## Service lifecycle and queue updates -/

private theorem State.localInput_service (s : State β σ μ ε ρ) (running : Bool) :
    (s.localInput running).service = s.service := by
  simp only [State.localInput,Id.run,pure]
  repeat' split
  all_goals rfl

/-- Staging any next input leaves the service and its queued receipts
intact. This includes selecting a queued notice or a disconnect. -/
theorem State.next_service (s : State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : (s.next x out t).1.service = s.service := by
  have tally : (s.tally x).service = s.service := by
    unfold State.tally
    dsimp only
    split <;> rfl
  simp only [State.next,Id.run,pure]
  repeat' split
  all_goals first | exact tally | exact (State.localInput_service _ _).trans tally

/-- On failure the original queue is retired in order. If the resulting
notice batch cannot fit, keep only the old notices and expose the error. -/
theorem State.failed_queue {b : Service β σ μ ε} {err : Error} (link : s.service = some b) :
    let last := b.disconnect b.pump.model ++
      b.queue.filterMap fun item => b.hooks.unserved item <|> b.hooks.rejected item.1
    let count := last.size + s.notices.length
    (s.failed err).service = none ∧
      (if count ≤ Limits.default.eventQueue then
        (s.failed err).notices = s.notices ++ last.toList ∧ (s.failed err).stats.busError = some err
      else
        (s.failed err).notices = s.notices ∧ (s.failed err).stats.busError = some
          (.limitExceeded .eventQueue count Limits.default.eventQueue)) := by
  simp only [State.failed,link,Service.rejected]
  split <;> rename_i room <;> simp only [room,ite_true,ite_false] <;> exact ⟨trivial,trivial,trivial⟩

/-- Input source as passed to the pump, before checking its provenance. -/
def supplied : Pump.Input (Update σ μ ε) → Option (Owner × Receipt μ ε)
  | .application u => u.source
  | _ => none

/-- Changes to the queue when the pump remains connected. The pump
itself is the exact returned state, including pending output and offset. -/
structure Service.Kept (b next : Service β σ μ ε) (i : Pump.Input (Update σ μ ε))
    (o : Pump.Output β (Update σ μ ε) (Notice μ) .default) : Prop where
  pump : next.pump = o.state
  hooks : next.hooks = b.hooks
  disconnect : next.disconnect = b.disconnect
  excess : next.excess = b.excess
  queue : next.queue = if (supplied i).isSome then b.queue.extract 1 b.queue.size else b.queue
  cost : next.cost = if (supplied i).isSome then
      b.cost - (b.queue[0]?.bind fun item => b.hooks.capture item.2).getD 0 else b.cost

/-- All service outcomes. A pump failure or notice overflow uses the
old service for failure handling. A graceful close uses the returned
messages followed by the old queue's rejection notices. -/
inductive State.ServiceResult (s : State β σ μ ε ρ) (b : Service β σ μ ε)
    (i : Pump.Input (Update σ μ ε)) (next : State β σ μ ε ρ) : Prop where
  | lost (e : Error) (reason :
      (i = .eof ∧ b.pump.write?.isSome = true ∧ b.hooks.protectedWrite b.pump.model = true ∧
        e = .protocol "D-Bus" "peer closed during dispatch") ∨
      Pump.step b.pump i = .error e ∨
      (∃ o, Pump.step b.pump i = .ok o ∧
        let count := s.notices.length + (if o.state.closed then
            o.messages ++ b.queue.filterMap fun item => b.hooks.unserved item <|> b.hooks.rejected item.1
          else o.messages).size
        count > Limits.default.eventQueue ∧
        e = .limitExceeded .eventQueue count Limits.default.eventQueue))
      (result : next = s.failed e) : State.ServiceResult s b i next
  | closed {o} (step : Pump.step b.pump i = .ok o) (closed : o.state.closed = true)
      (retired : next.service = none)
      (notices : next.notices = s.notices ++ (o.messages ++
        b.queue.filterMap fun item => b.hooks.unserved item <|> b.hooks.rejected item.1).toList) :
      State.ServiceResult s b i next
  | active {o service} (step : Pump.step b.pump i = .ok o) (live : o.state.closed = false)
      (link : next.service = some service) (kept : Service.Kept b service i o)
      (notices : next.notices = s.notices ++ o.messages.toList) : State.ServiceResult s b i next

private theorem State.ServiceResult.branch {s y z : State β σ μ ε ρ}
    {b : Service β σ μ ε} {i : Pump.Input (Update σ μ ε)} {q : Prop} [Decidable q]
    (yes : q → s.ServiceResult b i y) (no : ¬q → s.ServiceResult b i z) :
    s.ServiceResult b i (if q then y else z) := by
  split <;> first | apply yes; assumption | apply no; assumption

theorem State.serviceStep_result {b : Service β σ μ ε} (link : s.service = some b) (i : Pump.Input (Update σ μ ε))
    (t : Instant) : State.ServiceResult s b i (s.serviceStep i t) := by
  simp only [State.serviceStep,Id.run,pure,link]
  apply ServiceResult.branch
  · intro lost
    simp only [Bool.and_eq_true] at lost
    have eof : i = .eof := by cases i <;> simp_all
    exact .lost _ (.inl ⟨eof,lost.1.2,lost.2,rfl⟩) rfl
  intro _
  cases step : Pump.step b.pump i with
  | error err => exact .lost err (.inr (.inl step)) rfl
  | ok o =>
    dsimp only
    apply ServiceResult.branch
    · intro overflow
      exact .lost _ (.inr (.inr ⟨o,step,overflow,rfl⟩)) rfl
    intro _
    cases closed : o.state.closed <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    · apply State.ServiceResult.active step closed rfl
      · cases i <;> try exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        case application u _ =>
          cases src : u.source.isSome <;> constructor <;> simp [supplied,src]
      · rfl
    · exact .closed step closed rfl rfl

/-! ## Room for the messages to the program (review/PLAN.md §3c)

The service and the collected output give messages that wait here until the display runtime runs. Each
place that adds some looks at the limit first. So no loop state of a run is ever over it. -/

/-- There are at most as many waiting messages as one queue of events may hold. -/
def State.Room (s : State β σ μ ε ρ) : Prop := s.notices.length ≤ Limits.default.eventQueue

/-- Losing the service keeps the room. If its last answers do not fit, they are dropped with an error. -/
theorem State.Room.failed {s : State β σ μ ε ρ} (h : s.Room) (e : Error) : (s.failed e).Room := by
  unfold Room at *
  cases link : s.service with
  | none => simpa [State.failed,link] using h
  | some b =>
    have q := (State.failed_queue (err := e) link).2
    split at q
    · rename_i fits
      rw [q.1,List.length_append,Array.length_toList]; omega
    · rw [q.1]; exact h

/-- Collecting the commands of an output takes only as many answers as fit. -/
theorem State.Room.sent {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n stop t critical}
    (h : s.Room) (ok : s.sent out n stop t critical = .ok next) : next.Room := by
  unfold Room at *
  have q := (State.sent_service ok).2.2
  split at q
  · rw [q.2]; exact h
  · rw [q.2,List.length_append]
    unfold State.orphans
    split
    · simpa using h
    · rw [List.length_take]; omega

/-- A step of the service whose messages do not fit ends the connection instead. -/
theorem State.Room.serviceStep {s : State β σ μ ε ρ} (h : s.Room) (i : DBus.Pump.Input (Update σ μ ε))
    (t : Instant) : (s.serviceStep i t).Room := by
  unfold Room at *
  cases link : s.service with
  | none => simp only [State.serviceStep,link,Id.run]; exact h
  | some b =>
    have core : ∀ (q : Bool) (f : DBus.Pump.Output β (Update σ μ ε) (Notice μ) .default → State β σ μ ε ρ)
        (g : DBus.Pump.Output β (Update σ μ ε) (Notice μ) .default → Nat) (e : Error)
        (e' : DBus.Pump.Output β (Update σ μ ε) (Notice μ) .default → Error),
        (∀ o, ¬ g o > Limits.default.eventQueue → (f o).Room) →
        State.Room (if q then s.failed e else match DBus.Pump.step b.pump i with
          | .error e => s.failed e
          | .ok o => if g o > Limits.default.eventQueue then s.failed (e' o) else f o) := by
      intro q f g e e' good
      split
      · exact State.Room.failed h _
      split
      · exact State.Room.failed h _
      split
      · exact State.Room.failed h _
      · exact good _ ‹_›
    simp only [State.serviceStep,link,Id.run]
    refine core _ _ _ _ _ ?_
    intro o fits
    rw [Nat.not_lt] at fits
    unfold Room
    cases closed : o.state.closed <;> simp only [closed,ite_true,ite_false,Bool.false_eq_true] at fits ⊢
    all_goals
      show List.length _ ≤ _
      split <;> simp only [pure,List.length_append,Array.length_toList] <;> omega

private theorem State.localInput_notices (s : State β σ μ ε ρ) (running : Bool) :
    (s.localInput running).notices.length ≤ s.notices.length := by
  simp only [State.localInput,Id.run,pure]
  split
  · split
    · rename_i eq; simp [eq]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Choosing the next input takes at most one message away. -/
theorem State.Room.next {s : State β σ μ ε ρ} (h : s.Room) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) : (s.next x out t).1.Room := by
  have same : (s.tally x).notices = s.notices := by
    unfold State.tally
    dsimp only
    split <;> rfl
  unfold Room at *
  rw [← same] at h
  simp only [State.next,Id.run,pure]
  repeat' split
  all_goals first
    | exact h
    | exact Nat.le_trans (State.localInput_notices _ _) h

end Loop
end LeanGtk.Driver
