import LeanGtk.App.Runtime
import LeanGtk.App.Restricted

/-! # Embedding a single window in a host effect system (Plan.md §3.3, §4.11 C-0, §5.8)

Each call runs one message budget. The host owns display presentation,
scheduling and interpretation of operations. See docs/embedding.md.

A session keeps the commands that wait and the user activations between two calls. So `Session.step` and
`startChecked` ask `Runtime.permit` before they keep a turn (§4.1 S-7, review/PLAN.md §7b).
-/

namespace LeanGtk.Embed

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Only external work leaves the adapter. An application effect remains
a host value paired with its runtime completion identifier. -/
inductive Op (μ ε : Type) where
  /-- Carry out an application effect. Answer with `Input.effectDone`, or with `Input.acknowledge`
  if there is no reply. -/
  | app (id : EffectId) (effect : ε)
  /-- Run a computation in the background and return its message with `Input.taskDone`. -/
  | task (id : TaskId) (job : Task μ)
  /-- An operation with a user action that the runtime has just checked. Check it again before a
  delayed start. -/
  | privileged (token : UserActivation) (action : Privileged)
  /-- Read text from the clipboard. Send `reply text` back with `Input.clipboardReply`. -/
  | clipboardRead (reply : String → μ)
  /-- The user pressed the paste key in a text field. Read text from the clipboard and send it back with
  `Input.pasteReply` and this ticket. A host that ignores this loses nothing but the paste: an
  unanswered one is in nobody's way, and the next press asks again with another ticket. -/
  | fieldPaste (ticket : Nat)
  /-- Have a screen reader speak this text. -/
  | announce (text : String)

/-- Inspect only the execution decision. Denials are already in the output
diagnostics. The runtime handles scheduling, navigation and shutdown. -/
def operation : Commands.Request μ ε → Option (Op μ ε)
  | .app id e => some (.app id e)
  | .task id job => some (.task id job)
  | .privileged token action => some (.privileged token action)
  | .clipboardRead reply => some (.clipboardRead reply)
  | .announce text => some (.announce text)
  | .fieldPaste ticket => some (.fieldPaste ticket)
  | .denied _ | .scheduled _ | .focus _ | .scrollTo _ | .closeWindow | .quit => none

/-- One delivery channel per operation, with publication, diagnostics,
task cancellation and scheduling separate from the ordered requests. -/
structure Batch (μ ε : Type) where
  /-- Pixels to copy to the window, in order. -/
  present : Array PresentOp
  /-- Work for the host, in the order in which the program asked for it. -/
  ops : List (Op μ ε)
  /-- Background tasks whose result is no longer wanted. -/
  cancelTasks : List TaskId
  /-- What went wrong in this step, refused commands included. -/
  errors : List Error
  /-- Positions in the subscription list of the `.every` timers that found no room. The runtime
  tries them again. -/
  blockedSlots : List Nat
  /-- A new frame was made in this step. It may have no changed pixels. -/
  published : Bool
  /-- More drawing is wanted. `wakeAt` says when. -/
  frame : Bool
  /-- When to send the next `Input.clock` at the latest, on the clock of those inputs. `none` waits
  for other input. -/
  wakeAt : Option Instant
  /-- The exit code once the program has ended. -/
  exit : Option UInt32

/-- Project a native output exactly once. Retry suffixes stay in the session. -/
def batch (out : HostOutput μ ε) : Batch μ ε :=
  ⟨out.present,out.records.filterMap (fun r => operation r.request),
   out.cancelTasks,out.errors,out.blockedSlots,out.published,out.frame,out.wakeAt,out.exit⟩

/-- The host can resume pending work or submit a fresh external event.
A message reply is for a validated clipboard callback. -/
inductive Input (μ ρ : Type) where
  /-- Go on with unfinished work. Allowed exactly while `Session.more` is true. -/
  | resume
  /-- A key, pointer, text or window event. -/
  | native (event : RawEvent)
  /-- The current time in nanoseconds on a clock that never goes back. -/
  | clock (now : Instant)
  /-- The result of a background task. -/
  | taskDone (id : TaskId) (message : μ)
  /-- The reply to an application effect, for `Program.onEffect`. -/
  | effectDone (id : EffectId) (response : ρ)
  /-- An application effect is finished and has no reply. -/
  | acknowledge (id : EffectId)
  /-- The message made from the clipboard text. -/
  | clipboardReply (message : μ)
  /-- The text of the clipboard for `Op.fieldPaste ticket`. Decode foreign bytes with `Clipboard.decode`
  first. A late or second answer, or one with another ticket, does nothing (`field_paste_stale`). A
  text that is too long is refused as a whole and reported in `Batch.errors`. -/
  | pasteReply (ticket : Nat) (text : String)
  /-- The desktop's appearance settings changed. -/
  | appearance (value : Appearance)
  /-- The window's device pixels per logical pixel changed. -/
  | scale (value : Scale)

/-- Keep exactly the latest session. The host cannot construct a continuation
or supply pending commands through the input interface. -/
structure Session (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  /-- The program that runs in this session. -/
  program : Program σ μ ε ρ
  /-- The runtime's state, with the model. -/
  state : Runtime.State σ μ lim
  /-- Commands that found no room yet. They are tried again in every step. -/
  deferred : List (Cmd μ ε)
  /-- Work left from the last input. While there is some, only `Input.resume` is accepted. -/
  pending : Option (HostInput μ ρ)
  /-- The host has got the exit code, or it has said that the window or its connection is gone. No turn is
  refused for a limit then. -/
  private over : Bool := false
  /-- The number and the text bytes of `deferred`. Only what is added or decided is counted. -/
  private weight : Runtime.Weight deferred := .count _

/-- The program has given its exit code, or the host has submitted `closed` or `disconnected` for the window.
The limits hold until then. -/
def Session.ended (s : Session σ μ ε ρ lim) : Bool := s.over

/-- True precisely when the next input must be a resume. -/
def Session.more (s : Session σ μ ε ρ lim) : Bool := s.pending.isSome

/-- The messages that found no room in the queue. The next turn brings them back. -/
def Session.leftover (s : Session σ μ ε ρ lim) : List (Host.Pending μ) := HostInput.leftover s.pending

/-- Reject out-of-order calls before changing the runtime. The caller keeps
the original input on error and may resubmit it after draining. -/
def Session.select (s : Session σ μ ε ρ lim) (input : Input μ ρ) : Result (HostInput μ ρ) :=
  match s.pending, input with
  | some next,.resume => .ok next
  | some _,_ => .error (.invalidArgument "resume pending GUI work before fresh input")
  | none,.resume => .error (.invalidArgument "no GUI continuation")
  | none,.native event => .ok (.native event)
  | none,.clock now => .ok (.clock now)
  | none,.taskDone id m => .ok (.taskDone id m)
  | none,.effectDone id r => .ok (.effectDone id r)
  | none,.acknowledge id => .ok (.acknowledge id)
  | none,.clipboardReply m => .ok (.retry [{message := m}])
  | none,.pasteReply ticket text => .ok (.pasted ticket text)
  | none,.appearance value => .ok (.appearance value)
  | none,.scale value => .ok (.scale value)

private def pack (program : Program σ μ ε ρ) (over : Bool) (state : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (weight : Runtime.Weight out.retryCommands) : Session σ μ ε ρ lim × Batch μ ε :=
  ({program,state,deferred := out.retryCommands,pending := Runtime.continuation state out,over,weight},
    batch out)

/-- Transfer a fresh model and initial commands to an ordinary single-window
session. This entry point deliberately never evaluates program.init.

It has no way to refuse, so it does not check how much the commands ask for. If they are over a limit, every
later step is refused until the end. `startChecked` says so at once. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (commands : List (Cmd μ ε) := []) : Session σ μ ε ρ lim × Batch μ ε :=
  let result := Runtime.startOwned p cfg model commands
  pack p result.2.exit.isSome result.1 result.2 (.count _)

/-- `start`, if the commands stay within the limits, and otherwise the limit error of `Session.step`. Then there
is no session, and nothing was handed to the host. -/
def startChecked (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (commands : List (Cmd μ ε) := []) : Result (Session σ μ ε ρ lim × Batch μ ε) :=
  let result := Runtime.startOwned p cfg model commands
  let weight := .count _
  match Runtime.permit false result.1 result.2 weight with
  | .error e => .error e
  | .ok () => .ok (pack p result.2.exit.isSome result.1 result.2 weight)

/-- Embedding refuses a restricted application, whatever the profile grants. In a session the host answers
`Op.clipboardRead` with a message of its own, and nothing ties this message to a grant or to the text that was
read. So there is no session that takes a profile and ignores it. A restricted application needs
`Driver.runRestricted`. -/
def startRestricted (_profile : Windows.Restricted.Profile) (_p : Program σ μ ε ρ)
    (_cfg : Runtime.Config μ lim) (_model : σ) (_commands : List (Cmd μ ε) := []) :
    Result (Session σ μ ε ρ lim × Batch μ ε) :=
  .error (.unsupported "a restricted application cannot be embedded")

/-- What the limits say to the turn for this input. `Session.step` asks once and keeps the result of the turn.
This is the same question for a statement. -/
def Session.verdict (s : Session σ μ ε ρ lim) (next : HostInput μ ρ) : Result Unit :=
  let result := Runtime.step s.program s.state next s.deferred
  Runtime.permit (s.ended || next.lost) result.1 result.2

/-- Process one input or continuation and return the next host transaction.
A command blocked on capacity is retried on every subsequent step.

A turn over a limit is an error: its commands and those that wait are more than `Limits.commands` or have more
than `Limits.commandBytes` bytes of text, or the window has more than `Limits.activations` live user actions.
Or more than `Limits.nodes` messages found no room in the queue, or the subscriptions count more than that
(`Sub.total`). Nothing of such a turn is kept or handed out, and the host still has the old session. The turn with the exit
code is never refused, and neither is any turn after that or once the window is gone. -/
def Session.step (s : Session σ μ ε ρ lim) (input : Input μ ρ) :
    Result (Session σ μ ε ρ lim × Batch μ ε) :=
  match s.select input with
  | .error e => .error e
  | .ok next =>
    let result := Runtime.step s.program s.state next s.deferred
    let over := s.over || next.lost
    let weight := s.weight.next (Runtime.step_balanced .ordinary s.program s.state next s.deferred)
    match Runtime.permit over result.1 result.2 weight with
    | .error e => .error e
    | .ok () => .ok (pack s.program (over || result.2.exit.isSome) result.1 result.2 weight)

/-- `Session.step` in three questions: the order of the calls, the limits, and then the turn. -/
theorem Session.step_eq (s : Session σ μ ε ρ lim) (input : Input μ ρ) :
    s.step input = (s.select input).bind fun next => (s.verdict next).bind fun _ =>
      let result := Runtime.step s.program s.state next s.deferred
      .ok ({
        program := s.program,state := result.1,deferred := result.2.retryCommands
        pending := Runtime.continuation result.1 result.2
        over := s.ended || next.lost || result.2.exit.isSome}, batch result.2) := by
  unfold step
  cases s.select input with
  | error => rfl
  | ok next =>
    dsimp only [Except.bind,verdict,ended,pack,Runtime.step]
    rw [Subsingleton.elim (s.weight.next _) (.count _)]
    generalize Runtime.permit (s.over || next.lost) _ _ (.count _) = answer
    cases answer <;> rfl

/-- `startChecked` is `start` with the same question. -/
theorem startChecked_eq (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (commands : List (Cmd μ ε)) :
    startChecked p cfg model commands =
      (Runtime.permit false (Runtime.startOwned p cfg model commands).1
        (Runtime.startOwned p cfg model commands).2).bind fun _ => .ok (start p cfg model commands) := by
  unfold startChecked start
  dsimp only
  generalize Runtime.permit false _ _ (.count _) = answer
  cases answer <;> rfl

end LeanGtk.Embed
