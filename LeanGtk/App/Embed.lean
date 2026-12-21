import LeanGtk.App.Runtime

/-! # Embedding a single window in a host effect system (Plan.md §3.3, §4.11 C-0, §5.8)

Each call runs one message budget. The host owns display presentation,
scheduling and interpretation of operations. See docs/embedding.md.
-/

namespace LeanGtk.Embed

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Only external work leaves the adapter. An application effect remains
a host value paired with its runtime completion identifier. -/
inductive Op (μ ε : Type) where
  | app (id : EffectId) (effect : ε)
  | task (id : TaskId) (job : Task μ)
  | privileged (token : UserActivation) (action : Privileged)
  | clipboardRead (reply : String → μ)
  | announce (text : String)

/-- Inspect only the execution decision. Denials are already in the output
diagnostics. The runtime handles scheduling, navigation and shutdown. -/
def operation : Commands.Request μ ε → Option (Op μ ε)
  | .app id e => some (.app id e)
  | .task id job => some (.task id job)
  | .privileged token action => some (.privileged token action)
  | .clipboardRead reply => some (.clipboardRead reply)
  | .announce text => some (.announce text)
  | .denied _ | .scheduled _ | .focus _ | .scrollTo _ | .closeWindow | .quit => none

/-- One delivery channel per operation, with publication, diagnostics,
task cancellation and scheduling separate from the ordered requests. -/
structure Batch (μ ε : Type) where
  present : Array PresentOp
  ops : List (Op μ ε)
  cancelTasks : List TaskId
  errors : List Error
  blockedSlots : List Nat
  published : Bool
  frame : Bool
  wakeAt : Option Instant
  exit : Option UInt32

/-- Project a native output exactly once. Retry suffixes stay in the session. -/
def batch (out : HostOutput μ ε) : Batch μ ε :=
  ⟨out.present,out.records.filterMap (fun r => operation r.request),
   out.cancelTasks,out.errors,out.blockedSlots,out.published,out.frame,out.wakeAt,out.exit⟩

/-- The host can resume pending work or submit a fresh external event.
A message reply is for a validated clipboard callback. -/
inductive Input (μ ρ : Type) where
  | resume
  | native (event : RawEvent)
  | clock (now : Instant)
  | taskDone (id : TaskId) (message : μ)
  | effectDone (id : EffectId) (response : ρ)
  | acknowledge (id : EffectId)
  | clipboardReply (message : μ)
  | appearance (value : Appearance)
  | scale (value : Scale)

/-- Keep exactly the latest session. The host cannot construct a continuation
or supply pending commands through the input interface. -/
structure Session (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  program : Program σ μ ε ρ
  state : Runtime.State σ μ lim
  deferred : List (Cmd μ ε)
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

/-- Process one input or continuation and return the next host transaction.
A command blocked on capacity is retried on every subsequent step. -/
def Session.step (s : Session σ μ ε ρ lim) (input : Input μ ρ) :
    Result (Session σ μ ε ρ lim × Batch μ ε) :=
  match s.select input with
  | .error e => .error e
  | .ok next => .ok (pack s.program (Runtime.step s.program s.state next s.deferred))

end LeanGtk.Embed
