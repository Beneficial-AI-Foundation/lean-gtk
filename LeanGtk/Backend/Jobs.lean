import LeanGtk.App.Runtime

/-! # Host effect replies and cancellable tasks (Plan.md §3.3–4, §4.11 C-2)

Use Unit as the owner for one window, or a window lifetime for shared
connections. Keep handles opaque. Each action exposes only its own typed
continuation, so a task cannot answer an application effect. Inspect the
registry once per poll cycle and take at most one finished task.

**Late answers.** A host that fills `Ops.defer` may answer `.later` to an effect. The id then waits
in the registry until `Ops.arrived` returns its reply. What a loop has to do, besides carrying out
the `Work` of `issue` with `perform` as before:

1. *When it wakes*, also at a wake-up without any input, do the work `s.arrive resume`. `resume`
   gets the next registry and whether the host had a reply. If it had one, do the same work again
   before the next blocking wait: a single wake-up can stand for several replies. If it had none,
   the registry is unchanged and the loop may wait.
2. *Before it waits*, look at `pending` as before: an accepted late reply is in the same queue as
   the other replies and comes out of `pop`. Nothing else shortens the wait. `awaiting` says
   that some effect has no answer yet, so the wait must be one that the host can end. `running`
   does not count these effects, so they cause no polling.
3. *When a window of several is gone*, call `forget` with its owner. Its effects then leave the
   budget at once, and a late reply for it is refused here. After `cleanup` nobody asks for replies
   any more, and the ids go away with the registry.
4. *At the end of the run*, add `refused` and `refusal` to the statistics. Both count from the start
   of the run.

A reply for an id that does not wait (unknown, answered before, or forgotten) is counted there and
changes nothing else. The waiting ids and the undelivered effect replies share one budget of
`Limits.eventQueue`. Once a host has answered `.later`, an effect over the budget is not handed to
it: the effect is counted as refused and finished without a reply, so that the runtime does not
wait for it. This is no error of the loop, as long as the queue of effect replies has fewer than
`Limits.eventQueue` entries. At that size the loop no longer keeps up with its own refusals, and the
next one is an error. So waiting ids and effect replies together never exceed twice the limit. Before the first `.later` a full queue is an error, as it
always was. Effect ids are unique in a run, also across windows, so a reply needs no owner.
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

/-- The task that a result belongs to. -/
def Reply.task? : Reply κ μ ρ → Option (κ × TaskId)
  | .task owner id _ => some (owner,id)
  | .effect .. => none

/-- The effect that a reply finishes, with the reply. -/
def Reply.effect? : Reply κ μ ρ → Option (EffectId × Option ρ)
  | .task .. => none
  | .effect _ id reply => some (id,reply)

/-- What a handler says to an effect: finished, with or without a reply, or not finished yet.
After `later` the host owes exactly one reply under the same id, through `Ops.arrived`. -/
inductive Answer (ρ : Type) where
  | now (reply : Option ρ)
  | later

/-- A pending host interaction and the result to continue with. -/
inductive Work (κ μ ε ρ τ α : Type) where
  | ready (value : α)
  /-- Ask the host. `late` has the id and how to go on if the host answers later. It is implicit, so
  a match on the payload and `resume` alone still covers the case. -/
  | effect {late : Option (EffectId × (Unit → α))} (payload : ε) (resume : Option ρ → α)
  | launch (job : Task μ) (resume : τ → α)
  | cancel (handle : τ) (next : α)
  | probe (active : List ((κ × TaskId) × τ)) (resume : Option ((κ × TaskId) × μ) → α)
  /-- Fetch one finished late reply, without waiting for one. -/
  | arrived (resume : Option (EffectId × Option ρ) → α)

/-- Opaque task handles and FIFO replies. Issued effects and tasks each
have an independent eventQueue budget, including completed replies. The effects
that wait for a late answer count in the budget of the effects. -/
structure State (κ μ ρ τ : Type) (lim : Limits) where
  private active : List ((κ × TaskId) × τ) := []
  private replies : List (Reply κ μ ρ) := []
  private parked : List (κ × EffectId) := []
  private late : Bool := false
  /-- Late replies that no effect waited for, and effects over the limit. -/
  refused : Nat := 0
  /-- Why the first of them was refused. -/
  refusal : Option Error := none

/-- The driver should bound its sleep while the registry has live jobs. -/
def State.running (s : State κ μ ρ τ lim) := !s.active.isEmpty

/-- A reply can be consumed immediately, without a blocking poll. -/
def State.pending (s : State κ μ ρ τ lim) := !s.replies.isEmpty

/-- Some effect waits for a late answer, so the host must be able to end the wait of the loop. -/
def State.awaiting (s : State κ μ ρ τ lim) := !s.parked.isEmpty

/-- The effects that wait for a late answer, oldest first. -/
def State.waiting (s : State κ μ ρ τ lim) : List (κ × EffectId) := s.parked

/-- The replies that wait for delivery, in the order in which `pop` gives them out. -/
def State.queued (s : State κ μ ρ τ lim) : List (Reply κ μ ρ) := s.replies

/-- The running tasks, oldest first. -/
def State.handles (s : State κ μ ρ τ lim) : List ((κ × TaskId) × τ) := s.active

/-- The host has answered `later` at least once in this run. -/
def State.deferred (s : State κ μ ρ τ lim) : Bool := s.late

/-- Count something refused and keep the first reason. -/
def State.refuse (s : State κ μ ρ τ lim) (reason : Error) : State κ μ ρ τ lim :=
  {s with refused := s.refused+1,refusal := s.refusal.or (some reason)}

/-- Consume the oldest local reply once. -/
def State.pop (s : State κ μ ρ τ lim) : Option (Reply κ μ ρ × State κ μ ρ τ lim) := do
  let r::rs := s.replies | none
  return (r,{s with replies := rs})

/-- Record what the host said to an effect: its reply joins the queue, or its id starts to wait. -/
def State.answer (s : State κ μ ρ τ lim) (owner : κ) (id : EffectId) :
    Answer ρ → State κ μ ρ τ lim
  | .now reply => {s with replies := s.replies ++ [.effect owner id reply]}
  | .later => {s with parked := s.parked ++ [(owner,id)],late := true}

/-- Check capacity before launching work. Cancellation revokes both a
running task and a result awaiting delivery under that exact lifetime.
An effect over the budget is an error only in a run without late answers;
otherwise it is refused, counted, and finished without a reply. Those empty replies have the same
limit, so a full queue of them is an error again. -/
def State.issue [BEq κ] (s : State κ μ ρ τ lim) (cmd : Command κ μ ε)
    (resume : State κ μ ρ τ lim → α) : Result (Work κ μ ε ρ τ α) := do
  match cmd with
  | .effect o id payload =>
    match lim.check .eventQueue (1 + s.parked.length + s.replies.countP fun r => r.effect?.isSome) with
    | .error e =>
      if !s.late then throw e
      lim.check .eventQueue (1 + s.replies.countP fun r => r.effect?.isSome)
      return .ready (resume ((s.refuse e).answer o id (.now none)))
    | .ok _ =>
      return .effect (late := some (id,fun _ => resume (s.answer o id .later))) payload
        fun reply => resume (s.answer o id (.now reply))
  | .launch o id job =>
    let waiting := s.replies.filterMap Reply.task?
    if (s.active.lookup (o,id)).isSome || waiting.contains (o,id) then
      throw (.invalidArgument "duplicate active task")
    lim.check .eventQueue (1+s.active.length+waiting.length)
    return .launch job fun handle => resume {s with active := s.active ++ [((o,id),handle)]}
  | .cancel o id =>
    let next := {s with
      active := s.active.eraseP (·.1 == (o,id))
      replies := s.replies.filter fun r => r.task? != some (o,id)}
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

/-- Take one late reply. If an effect with this id waits, the reply joins the queue behind all
others and the effect waits no longer. Otherwise the reply is refused and counted. -/
def State.deliver (s : State κ μ ρ τ lim) (id : EffectId) (reply : Option ρ) :
    State κ μ ρ τ lim :=
  match s.parked.find? (·.2 == id) with
  | none => s.refuse (.notFound "effect waiting for this late reply")
  | some (o,_) => {s with
      parked := s.parked.eraseP (·.2 == id)
      replies := s.replies ++ [.effect o id reply]}

/-- Ask the host for one late reply. The flag says that there was one, accepted or refused: then
ask again before a blocking wait. -/
def State.arrive (s : State κ μ ρ τ lim) (resume : State κ μ ρ τ lim → Bool → α) :
    Work κ μ ε ρ τ α :=
  .arrived fun
    | none => resume s false
    | some (id,reply) => resume (s.deliver id reply) true

/-- Stop waiting for the effects of these owners. Their replies will be refused. -/
def State.forget (s : State κ μ ρ τ lim) (gone : κ → Bool) : State κ μ ρ τ lim :=
  {s with parked := s.parked.filter fun x => !gone x.1}

/-- The host supplies task lifetime operations and an application handler.
Check returns immediately with none while a task is still running. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  effect : ε → m (Option ρ)
  launch : (Unit → μ) → m τ
  check : τ → m (Option μ)
  cancel : τ → m Unit
  /-- When it is there, it is called in place of `effect` and may answer `later`. A host whose
  loop never does the work of `State.arrive` must leave it out: its late replies are not fetched. -/
  defer : Option (EffectId → ε → m (Answer ρ)) := none
  /-- One finished late reply, or none. Returns immediately and gives each reply once. -/
  arrived : Option (m (Option (EffectId × Option ρ))) := none

variable {m : Type → Type} [Monad m]

/-- Interpret a single action with the caller's task and effect handlers. -/
def perform (ops : Ops m μ ε ρ τ) (work : Work κ μ ε ρ τ α) : m α := do
  match work with
  | .ready value => return value
  | .effect (late := late) e resume => match ops.defer,late with
    | some handler,some (id,wait) => match ← handler id e with
      | .now reply => return resume reply
      | .later => return wait ()
    | _,_ => return resume (← ops.effect e)
  | .launch job resume => return resume (← ops.launch job.run)
  | .cancel handle next => ops.cancel handle; return next
  | .probe active resume =>
    for (key,handle) in active do
      if let some msg ← ops.check handle then return resume (some (key,msg))
    return resume none
  | .arrived resume => match ops.arrived with
    | none => return resume none
    | some fetch => return resume (← fetch)

/-- Cancel remaining handles when the host scope unwinds. Effects that still wait need no call. -/
def State.cleanup (s : State κ μ ρ τ lim) (ops : Ops m μ ε ρ τ) : m Unit := do
  for (_,handle) in s.active do ops.cancel handle

/-- `cleanup` as a loop over the running tasks, for proofs outside this file. -/
theorem State.cleanup_eq (s : State κ μ ρ τ lim) (ops : Ops m μ ε ρ τ) :
    ∃ active : List ((κ × TaskId) × τ),
      s.cleanup ops = (do for (_,handle) in active do ops.cancel handle) := ⟨s.active,rfl⟩

end LeanGtk.Backend.Jobs
