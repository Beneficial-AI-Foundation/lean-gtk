import LeanGtk.App.Runtime

/-! # Host effect replies and cancellable tasks (Plan.md §3.3–4, §4.11 C-2)

Use Unit as the owner for one window, or a window lifetime for shared
connections. Keep handles opaque. Each action exposes only its own typed
continuation, so a task cannot answer an application effect. Inspect the
registry once per poll cycle and take at most one finished task.
-/

namespace LeanGtk.Backend.Jobs
variable {κ μ ε ρ τ α : Type} {lim : Limits}

/-- The asynchronous part of an ordered host transcript. -/
inductive Command (κ μ ε : Type) where
  | effect (owner : κ) (id : EffectId) (payload : ε)
  | launch (owner : κ) (id : TaskId) (job : Task μ)
  | cancel (owner : κ) (id : TaskId)

/-- Collect exactly the task and effect decisions from a runtime budget.
Cancellations follow issuance, including jobs retired in the same budget. -/
def commands (owner : κ) (out : HostOutput μ ε) : List (Command κ μ ε) :=
  (out.records.filterMap fun r => match r.request with
    | .app id e => some (.effect owner id e)
    | .task id job => some (.launch owner id job)
    | _ => none) ++ out.cancelTasks.map (.cancel owner ·)

/-- An addressed local completion, with separate task and effect IDs. -/
inductive Reply (κ μ ρ : Type) where
  | effect (owner : κ) (id : EffectId) (reply : Option ρ)
  | task (owner : κ) (id : TaskId) (message : μ)

/-- Convert single-window replies without exposing a general input channel. -/
def Reply.single : Reply Unit μ ρ → HostInput μ ρ
  | .effect _ id none => .acknowledge id
  | .effect _ id (some response) => .effectDone id response
  | .task _ id msg => .taskDone id msg

/-- A pending host interaction and the result to continue with. -/
inductive Work (κ μ ε ρ τ α : Type) where
  | ready (value : α)
  | effect (payload : ε) (resume : Option ρ → α)
  | launch (job : Task μ) (resume : τ → α)
  | cancel (handle : τ) (next : α)
  | probe (active : List ((κ × TaskId) × τ)) (resume : Option ((κ × TaskId) × μ) → α)

/-- Opaque task handles and FIFO replies. Issued effects and tasks each
have an independent eventQueue budget, including completed replies. -/
structure State (κ μ ρ τ : Type) (lim : Limits) where
  private active : List ((κ × TaskId) × τ) := []
  private replies : List (Reply κ μ ρ) := []

/-- The driver should bound its sleep while the registry has live jobs. -/
def State.running (s : State κ μ ρ τ lim) := !s.active.isEmpty

/-- A reply can be consumed immediately, without a blocking poll. -/
def State.pending (s : State κ μ ρ τ lim) := !s.replies.isEmpty

/-- Consume the oldest local reply once. -/
def State.pop (s : State κ μ ρ τ lim) : Option (Reply κ μ ρ × State κ μ ρ τ lim) := do
  let r::rs := s.replies | none
  return (r,{s with replies := rs})

private def taskKey : Reply κ μ ρ → Option (κ × TaskId)
  | .task owner id _ => some (owner,id)
  | .effect .. => none

/-- Check capacity before launching work. Cancellation revokes both a
running task and a result awaiting delivery under that exact lifetime. -/
def State.issue [BEq κ] (s : State κ μ ρ τ lim) (cmd : Command κ μ ε)
    (resume : State κ μ ρ τ lim → α) : Result (Work κ μ ε ρ τ α) := do
  match cmd with
  | .effect o id payload =>
    lim.check .eventQueue (1 + s.replies.countP fun r => (taskKey r).isNone)
    return .effect payload fun response =>
      resume {s with replies := s.replies ++ [.effect o id response]}
  | .launch o id job =>
    let waiting := s.replies.filterMap taskKey
    if (s.active.lookup (o,id)).isSome || waiting.contains (o,id) then
      throw (.invalidArgument "duplicate active task")
    lim.check .eventQueue (1+s.active.length+waiting.length)
    return .launch job fun handle => resume {s with active := s.active ++ [((o,id),handle)]}
  | .cancel o id =>
    let next := {s with
      active := s.active.eraseP (·.1 == (o,id))
      replies := s.replies.filter fun r => taskKey r != some (o,id)}
    match s.active.lookup (o,id) with
    | none => return .ready (resume next)
    | some handle => return .cancel handle (resume next)

/-- Poll the current registry without accepting a completion for an unknown
or previously retired handle. Completed jobs leave the active set once. -/
def State.probe [BEq κ] (s : State κ μ ρ τ lim) (resume : State κ μ ρ τ lim → α) :
    Work κ μ ε ρ τ α :=
  .probe s.active fun result => Id.run do
    let some (key,msg) := result | return resume s
    if (s.active.lookup key).isNone then return resume s
    return resume {s with
      active := s.active.eraseP (·.1 == key)
      replies := s.replies ++ [.task key.1 key.2 msg]}

/-- The host supplies task lifetime operations and an application handler.
Check returns immediately with none while a task is still running. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  effect : ε → m (Option ρ)
  launch : (Unit → μ) → m τ
  check : τ → m (Option μ)
  cancel : τ → m Unit

variable {m : Type → Type} [Monad m]

/-- Interpret a single action with the caller's task and effect handlers. -/
def perform (ops : Ops m μ ε ρ τ) (work : Work κ μ ε ρ τ α) : m α := do
  match work with
  | .ready value => return value
  | .effect e resume => return resume (← ops.effect e)
  | .launch job resume => return resume (← ops.launch job.run)
  | .cancel handle next => ops.cancel handle; return next
  | .probe active resume =>
    for (key,handle) in active do
      if let some msg ← ops.check handle then return resume (some (key,msg))
    return resume none

/-- Cancel remaining handles when the host scope unwinds. -/
def State.cleanup (s : State κ μ ρ τ lim) (ops : Ops m μ ε ρ τ) : m Unit := do
  for (_,handle) in s.active do ops.cancel handle

/-- `cleanup` as a loop over the running tasks, for proofs outside this file. -/
theorem State.cleanup_eq (s : State κ μ ρ τ lim) (ops : Ops m μ ε ρ τ) :
    ∃ active : List ((κ × TaskId) × τ),
      s.cleanup ops = (do for (_,handle) in active do ops.cancel handle) := ⟨s.active,rfl⟩

end LeanGtk.Backend.Jobs
