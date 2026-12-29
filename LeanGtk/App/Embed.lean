import LeanGtk.App.Runtime
import LeanGtk.App.Restricted

/-! # Embedding a single window in a host effect system (Plan.md §3.3, §4.11 C-0, §5.8)

Each call runs one message budget. The host owns display presentation,
scheduling and interpretation of operations. See docs/embedding.md.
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

/-- True precisely when the next input must be a resume. -/
def Session.more (s : Session σ μ ε ρ lim) : Bool := s.pending.isSome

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

private def pack (program : Program σ μ ε ρ)
    (result : Runtime.State σ μ lim × HostOutput μ ε) : Session σ μ ε ρ lim × Batch μ ε :=
  let (state,out) := result
  (⟨program,state,out.retryCommands,Runtime.continuation state out⟩, batch out)

/-- Transfer a fresh model and initial commands to an ordinary single-window
session. This entry point deliberately never evaluates program.init. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (model : σ)
    (commands : List (Cmd μ ε) := []) : Session σ μ ε ρ lim × Batch μ ε :=
  pack p (Runtime.startOwned p cfg model commands)

/-- Embedding refuses a restricted application, whatever the profile grants. In a session the host answers
`Op.clipboardRead` with a message of its own, and nothing ties this message to a grant or to the text that was
read. So there is no session that takes a profile and ignores it. A restricted application needs
`Driver.runRestricted`. -/
def startRestricted (_profile : Windows.Restricted.Profile) (_p : Program σ μ ε ρ)
    (_cfg : Runtime.Config μ lim) (_model : σ) (_commands : List (Cmd μ ε) := []) :
    Result (Session σ μ ε ρ lim × Batch μ ε) :=
  .error (.unsupported "a restricted application cannot be embedded")

/-- Process one input or continuation and return the next host transaction.
A command blocked on capacity is retried on every subsequent step. -/
def Session.step (s : Session σ μ ε ρ lim) (input : Input μ ρ) :
    Result (Session σ μ ε ρ lim × Batch μ ε) :=
  match s.select input with
  | .error e => .error e
  | .ok next => .ok (pack s.program (Runtime.step s.program s.state next s.deferred))

end LeanGtk.Embed
