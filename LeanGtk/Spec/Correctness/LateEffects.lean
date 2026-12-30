import LeanGtk.Backend.Jobs

/-! # Effects that the host answers later (Plan.md §3.3–4, §4.11 C-2; docs/requests-plan.md §5.6)

The statements are about the registry `Jobs.State` that every native loop keeps, and about
`Jobs.perform`, which carries out its work on the operations of the host. The host is arbitrary: it
says what it likes to each effect and hands in any reply under any id at any time. That a loop asks
for late replies when it wakes, and that the host can wake it, is the business of each loop.

`Before` is the registry as it was without late answers, copied from commit `23e2020`.
-/

namespace LeanGtk.Spec
open Backend.Jobs

namespace LateEffects

/-- The answered effects among the replies that wait for delivery, oldest first. -/
def answers {κ μ ρ τ : Type} {lim : Limits} (s : State κ μ ρ τ lim) : List (EffectId × Option ρ) :=
  s.queued.filterMap Reply.effect?

/-- One thing that happens to the registry, with what the host does in it. -/
inductive Step (κ μ ε ρ : Type) where
  /-- Issue a command. The handler gives this answer if it is asked. -/
  | issue (cmd : Command κ μ ε) (answer : Answer ρ)
  /-- Ask for a late reply. The host has this one. -/
  | arrive (found : Option (EffectId × Option ρ))
  /-- Look for a finished task. -/
  | probe (result : Option μ)
  /-- Take the oldest reply for delivery. -/
  | pop
  /-- Windows are gone. -/
  | forget (gone : κ → Bool)

/-- The registry with a record of what happened so far. -/
structure Run (κ μ ρ τ : Type) (lim : Limits) where
  jobs : State κ μ ρ τ lim := {}
  /-- Effects that were issued without an error, once for each time. -/
  issued : List EffectId := []
  /-- Effects to which the handler answered `later`. The handler itself writes this down. -/
  later : List EffectId := []
  /-- Late replies that made the queue longer. -/
  taken : List EffectId := []
  /-- Effects that waited when their window was gone. -/
  forgotten : List EffectId := []
  /-- Effects whose reply was taken for delivery. -/
  delivered : List EffectId := []

/-- A host for one step. Its state is the list of the effects that it answered with `later`. -/
def host {μ ε ρ τ : Type} (handle : τ) (answer : Answer ρ := .now none)
    (result : Option μ := none) (found : Option (EffectId × Option ρ) := none) :
    Ops (StateM (List EffectId)) μ ε ρ τ where
  effect _ := pure none
  launch _ := pure handle
  check _ := pure result
  cancel _ := pure ()
  defer := some fun id _ => do
    if answer matches .later then modify (id :: ·)
    return answer
  arrived := some (pure found)

variable {κ μ ε ρ τ : Type} {lim : Limits}

/-- Do one step with the functions that the loops use. A command that ends in an error changes
nothing. Every new task gets the same handle. -/
def Run.step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) : Step κ μ ε ρ → Run κ μ ρ τ lim
  | .issue cmd answer =>
    match r.jobs.issue cmd id with
    | .error _ => r
    | .ok work =>
      let (jobs,later) := (perform (host handle (answer := answer)) work).run r.later
      {r with
        jobs,later
        issued := match cmd with
          | .effect _ id _ => id :: r.issued
          | _ => r.issued}
  | .arrive found =>
    let work : Work κ μ ε ρ τ (State κ μ ρ τ lim) := r.jobs.arrive fun next _ => next
    let jobs := ((perform (host handle (found := found)) work).run r.later).1
    {r with
      jobs
      taken := match found with
        | some (id,_) => if r.jobs.queued.length < jobs.queued.length then id :: r.taken else r.taken
        | none => r.taken}
  | .probe result =>
    let work : Work κ μ ε ρ τ (State κ μ ρ τ lim) := r.jobs.probe id
    {r with jobs := ((perform (host handle (result := result)) work).run r.later).1}
  | .pop => match r.jobs.pop with
    | none => r
    | some (reply,jobs) => {r with
        jobs
        delivered := match reply with
          | .effect _ id _ => id :: r.delivered
          | .task .. => r.delivered}
  | .forget gone => {r with
      jobs := r.jobs.forget gone
      forgotten := ((r.jobs.waiting.filter (gone ·.1)).map Prod.snd) ++ r.forgotten}

/-- Any steps in any order, from the empty registry. -/
def run [BEq κ] (lim : Limits) (handle : τ) (steps : List (Step κ μ ε ρ)) : Run κ μ ρ τ lim :=
  steps.foldl (Run.step handle) {}

/-! ## The registry before late answers -/

namespace Before

/-- `Jobs.Work` without what late answers added. -/
inductive Work (κ μ ε ρ τ α : Type) where
  | ready (value : α)
  | effect (payload : ε) (resume : Option ρ → α)
  | launch (job : Task μ) (resume : τ → α)
  | cancel (handle : τ) (next : α)
  | probe (active : List ((κ × TaskId) × τ)) (resume : Option ((κ × TaskId) × μ) → α)

/-- The old registry. -/
structure State (κ μ ρ τ : Type) (lim : Limits) where
  active : List ((κ × TaskId) × τ) := []
  replies : List (Reply κ μ ρ) := []

variable {α : Type}

/-- The old `State.running`. -/
def State.running (s : State κ μ ρ τ lim) := !s.active.isEmpty

/-- The old `State.pending`. -/
def State.pending (s : State κ μ ρ τ lim) := !s.replies.isEmpty

/-- The old `State.pop`. -/
def State.pop (s : State κ μ ρ τ lim) : Option (Reply κ μ ρ × State κ μ ρ τ lim) := do
  let r::rs := s.replies | none
  return (r,{s with replies := rs})

/-- The task of a reply. -/
def taskKey : Reply κ μ ρ → Option (κ × TaskId)
  | .task owner id _ => some (owner,id)
  | .effect .. => none

/-- The old `State.issue`. -/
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

/-- The old `State.probe`. -/
def State.probe [BEq κ] (s : State κ μ ρ τ lim) (resume : State κ μ ρ τ lim → α) :
    Work κ μ ε ρ τ α :=
  .probe s.active fun result => Id.run do
    let some (key,msg) := result | return resume s
    if (s.active.lookup key).isNone then return resume s
    return resume {s with
      active := s.active.eraseP (·.1 == key)
      replies := s.replies ++ [.task key.1 key.2 msg]}

/-- The old `Jobs.perform`. -/
def perform {m : Type → Type} [Monad m] (ops : Ops m μ ε ρ τ) (work : Work κ μ ε ρ τ α) : m α := do
  match work with
  | .ready value => return value
  | .effect e resume => return resume (← ops.effect e)
  | .launch job resume => return resume (← ops.launch job.run)
  | .cancel handle next => ops.cancel handle; return next
  | .probe active resume =>
    for (key,handle) in active do
      if let some msg ← ops.check handle then return resume (some (key,msg))
    return resume none

/-- The old `State.cleanup`. -/
def State.cleanup {m : Type → Type} [Monad m] (s : State κ μ ρ τ lim) (ops : Ops m μ ε ρ τ) :
    m Unit := do
  for (_,handle) in s.active do ops.cancel handle

end Before

/-- The registry as the old one saw it. There is none if the state shows any trace of late answers:
a waiting effect, an earlier `later`, or something counted as refused. -/
def plain (s : State κ μ ρ τ lim) : Option (Before.State κ μ ρ τ lim) :=
  if s.waiting.isEmpty && !s.deferred && s.refused == 0 && s.refusal.isNone then
    some ⟨s.handles,s.queued⟩
  else none

end LateEffects
open LateEffects

/-- PRIMARY SPEC
C-2. Every effect is answered exactly once or still waits, and nothing vanishes. Whatever commands
are issued and whatever the host answers, at once or late, under known, unknown or repeated ids:
for each id, the replies delivered, the replies in the queue, the effects that wait and those that
were given up with their window are together as many as the times that it was issued. And the late
replies that the registry took are never more than the `later` answers for the same id; the
difference is what still waits or was given up. So an id that is issued once gets at most one reply.
That the runtime never issues an id twice in a run is not part of this statement; `commands_channels`
says it for one batch of commands. -/
def late_effect_once : Prop :=
  ∀ (κ μ ε ρ τ : Type) [BEq κ] [LawfulBEq κ] (lim : Limits) (handle : τ)
    (steps : List (Step κ μ ε ρ)) (i : EffectId),
    let r := run lim handle steps
    let rest := (r.jobs.waiting.map Prod.snd).count i + r.forgotten.count i
    r.delivered.count i + ((answers r.jobs).map Prod.fst).count i + rest = r.issued.count i ∧
    r.taken.count i + rest = r.later.count i

/-- PRIMARY SPEC
C-2. Never more effects wait for the host than `Limits.eventQueue`. Together with the effect
replies that are not delivered yet they stay within the same limit, except for one empty reply for
each refusal that was counted: with it the runtime learns that a refused effect is finished. However
many refusals there are, both together never exceed twice the limit. -/
def late_effect_bounded : Prop :=
  ∀ (κ μ ε ρ τ : Type) [BEq κ] (lim : Limits) (handle : τ) (steps : List (Step κ μ ε ρ)),
    let s := (run lim handle steps).jobs
    s.waiting.length ≤ lim.eventQueue ∧
    s.waiting.length + (answers s).length ≤ lim.eventQueue + s.refused ∧
    s.waiting.length + (answers s).length ≤ 2 * lim.eventQueue

/-- PRIMARY SPEC
S-7, C-2. In every run of the registry, with any commands and any behaviour of the host, the tasks that
run and the results that wait for delivery are together at most `eventQueue`. A task over the limit is
an error before it is launched. A cancelled task leaves the registry at once; its thread may go on until
it looks at its cancellation, and this statement does not count it. -/
def task_registry_bounded : Prop :=
  ∀ (κ μ ε ρ τ : Type) [BEq κ] [LawfulBEq κ] (lim : Limits) (handle : τ) (steps : List (Step κ μ ε ρ)),
    let s := (run lim handle steps).jobs
    s.handles.length + (s.queued.filterMap Reply.task?).length ≤ lim.eventQueue

/-- PRIMARY SPEC
C-2. What happens to an effect. If there is room, the host is asked, and an answer at once goes to
the end of the queue, while `later` only adds the id to those that wait. If there is no room and the
host has used `later` before, issuing is no error while fewer effect replies than the limit are
queued: without asking the host, the effect gets an empty reply at the end of the queue and is counted
as refused, with the limit as the reason if it is the first. With a full queue of effect replies the
command is an error and nothing is added. Waiting effects never make the registry look busy, so they cause no polling. -/
def late_effect_issue : Prop :=
  ∀ (κ μ ε ρ τ α : Type) [BEq κ] (lim : Limits) (s : State κ μ ρ τ lim) (o : κ) (i : EffectId)
    (e : ε) (resume : State κ μ ρ τ lim → α),
    let size := 1 + s.waiting.length + (answers s).length
    (size ≤ lim.eventQueue → ∃ next : Answer ρ → State κ μ ρ τ lim,
      s.issue (.effect o i e) resume = .ok (.effect
        (late := some (i,fun _ => resume (next .later))) e fun reply => resume (next (.now reply))) ∧
      (∀ reply, (next (.now reply)).queued = s.queued ++ [.effect o i reply] ∧
        (next (.now reply)).waiting = s.waiting) ∧
      (next .later).queued = s.queued ∧ (next .later).waiting = s.waiting ++ [(o,i)] ∧
      (next .later).deferred = true ∧
      ∀ a, (next a).refused = s.refused ∧ (next a).refusal = s.refusal ∧
        (next a).handles = s.handles ∧ (next a).running = s.running) ∧
    (lim.eventQueue ≤ (answers s).length → s.deferred = true →
      s.issue (.effect o i e) resume =
        .error (.limitExceeded .eventQueue (1 + (answers s).length) lim.eventQueue)) ∧
    (lim.eventQueue < size → (answers s).length < lim.eventQueue → s.deferred = true →
      ∃ next : State κ μ ρ τ lim,
      s.issue (.effect o i e) resume = .ok (.ready (resume next)) ∧
      next.queued = s.queued ++ [.effect o i none] ∧ next.waiting = s.waiting ∧
      next.refused = s.refused + 1 ∧
      next.refusal =
        s.refusal.or (some (.limitExceeded .eventQueue size lim.eventQueue)) ∧
      next.deferred = true ∧ next.handles = s.handles)

/-- PRIMARY SPEC
C-2. What happens to a late reply. If an effect with its id waits, the reply goes to the end of the
queue, addressed to the window of that effect, which then waits no longer. If none waits, because
the id is unknown, was answered before or was given up, only the count of refusals changes, and the
reason is kept if it is the first. It is never an error. A host without `arrived` or with nothing to
hand in leaves the registry as it is, and the loop is told so. -/
def late_effect_arrival : Prop :=
  ∀ (κ μ ε ρ τ α : Type) (m : Type → Type) [Monad m] (lim : Limits) (s : State κ μ ρ τ lim)
    (ops : Ops m μ ε ρ τ) (resume : State κ μ ρ τ lim → Bool → α),
    let work : Work κ μ ε ρ τ α := s.arrive resume
    (ops.arrived = none → perform ops work = pure (resume s false)) ∧
    (∀ fetch, ops.arrived = some fetch → perform ops work = do
      match ← fetch with
      | none => return resume s false
      | some (i,reply) => return resume (s.deliver i reply) true) ∧
    ∀ i reply, let next := s.deliver i reply
      next.handles = s.handles ∧ next.deferred = s.deferred ∧
      ((∃ (before after : List (κ × EffectId)) (o : κ), s.waiting = before ++ (o,i) :: after ∧
          (∀ x ∈ before, x.2 ≠ i) ∧
          next.waiting = before ++ after ∧ next.queued = s.queued ++ [.effect o i reply] ∧
          next.refused = s.refused ∧ next.refusal = s.refusal) ∨
        ((∀ x ∈ s.waiting, x.snd ≠ i) ∧ next.waiting = s.waiting ∧ next.queued = s.queued ∧
          next.refused = s.refused + 1 ∧
          next.refusal = s.refusal.or (some (.notFound "effect waiting for this late reply"))))

/-- PRIMARY SPEC
C-2. Replies are delivered in the order in which they came. `pop` takes the first reply of the
queue and leaves the rest as it is, the result of a task goes to the end, and a cancellation only
takes out results of the cancelled task. That late and immediate replies go to the end too is said
by `late_effect_issue` and `late_effect_arrival`. -/
def late_effect_order : Prop :=
  ∀ (κ μ ε ρ τ : Type) [BEq κ] [LawfulBEq κ] (lim : Limits) (s : State κ μ ρ τ lim) (handle : τ),
    (s.queued = [] → s.pop = none) ∧
    (∀ first rest, s.queued = first :: rest → ∃ next, s.pop = some (first,next) ∧
      next.queued = rest ∧ next.waiting = s.waiting) ∧
    (∀ result, let r := Run.step (ε := ε) handle {jobs := s} (.probe result)
      r.jobs.waiting = s.waiting ∧
      (r.jobs.queued = s.queued ∨ ∃ o i x, r.jobs.queued = s.queued ++ [.task o i x])) ∧
    ∀ o i answer, let r := Run.step (ε := ε) handle {jobs := s} (.issue (.cancel o i) answer)
      r.jobs.waiting = s.waiting ∧
      r.jobs.queued = s.queued.filter fun x => !(x matches .task ..) || x.task? != some (o,i)

/-- PRIMARY SPEC
C-2. After the windows of some owners are gone, their effects do not wait any more, and all others
do. With all owners gone nothing waits, so by `late_effect_arrival` every later reply is refused and
no program gets it. The end of a run makes no call for a waiting effect and fetches no reply: it
cancels exactly the running tasks, as before, whatever the host offers. -/
def late_effect_end : Prop :=
  ∀ (κ μ ε ρ τ : Type) (lim : Limits) (s : State κ μ ρ τ lim) (gone : κ → Bool),
    (s.forget gone).waiting = s.waiting.filter (fun x => !gone x.1) ∧
    (s.forget gone).queued = s.queued ∧ (s.forget gone).handles = s.handles ∧
    (s.forget fun _ => true).awaiting = false ∧
    ∀ (m : Type → Type) [Monad m] (ops : Ops m μ ε ρ τ),
      s.cleanup ops = Before.State.cleanup (lim := lim) ⟨s.handles,s.queued⟩ ops

/-- PRIMARY SPEC
C-2. A host without `defer` gets exactly what it got before late answers existed. The registry
starts without a trace of them, and from such a state every function does the same as its old copy:
the same questions and replies to the loop, the same errors, the same calls of the host in the same
order, and a next state that again has no trace and is the old next state. -/
def late_effect_unused : Prop :=
  ∀ (κ μ ε ρ τ α : Type) [BEq κ] (m : Type → Type) [Monad m] (lim : Limits)
    (ops : Ops m μ ε ρ τ), ops.defer = none →
    plain ({} : State κ μ ρ τ lim) = some {} ∧
    ∀ (s : State κ μ ρ τ lim) (old : Before.State κ μ ρ τ lim), plain s = some old →
      s.running = old.running ∧ s.pending = old.pending ∧ s.awaiting = false ∧
      s.pop.map (fun x => (x.1,plain x.2)) = old.pop.map (fun x => (x.1,some x.2)) ∧
      s.cleanup ops = old.cleanup ops ∧
      ∀ resume : Option (Before.State κ μ ρ τ lim) → α,
        (∀ cmd : Command κ μ ε, (s.issue cmd (resume <| plain ·)).map (perform ops) =
          (old.issue cmd (resume <| some ·)).map (Before.perform ops)) ∧
        perform ops (s.probe (ε := ε) (resume <| plain ·)) =
          Before.perform ops (old.probe (ε := ε) (resume <| some ·))

end LeanGtk.Spec
