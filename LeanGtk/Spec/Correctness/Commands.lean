import LeanGtk.App.Commands

/-! # Ordered command admission and completion (Plan.md §4.7 V-2, V-10, §4.11 C-1, C-2) -/

namespace LeanGtk.Spec

open Commands

/-- PRIMARY SPEC
Retain every input in order, with an actual execution decision for each accepted
or denied command. Backpressure leaves a suffix starting at a blocked command
and preserves its task ownership context for retry (V-10). -/
def commands_batch : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (a : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner) (s : Commands.State μ lim) (cs : List (Cmd μ ε)),
    let out := Commands.run a session s cs owner
    out.commands = cs ∧ out.owner = owner ∧
    (∀ r ∈ out.records, ∃ u v : Commands.State μ lim,
      issue a session owner u r.command = some (v,r.request)) ∧
    (out.retry = [] ∨ ∃ c rest, out.retry = c :: rest ∧ issue a session owner out.state c = none)

/-- PRIMARY SPEC
Host tasks and effects receive separate consecutive identifiers. Forwarded app
effects followed by the still deferred payloads exactly reconstruct the ordered
application subsequence of all commands (V-10, C-2). -/
def commands_channels : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (a : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner) (s : Commands.State μ lim) (cs : List (Cmd μ ε)),
    let out := Commands.run a session s cs owner
    Numbered s.nextTask out.state.nextTask out.tasks ∧
    Numbered s.nextEffect out.state.nextEffect out.effects ∧
    out.effects.map Prod.snd ++ out.retry.filterMap appEffect = cs.filterMap appEffect

/-- PRIMARY SPEC
Every privileged host output comes from the same command payload and a genuine
earlier input in this trace within its activation window (C-1). -/
def commands_authority : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (history : List (Activation.Action μ ε))
    (session : Lifecycle.Session μ) (owner : Option Lifecycle.Owner) (s : Commands.State μ lim)
    (cs : List (Cmd μ ε)) (token : UserActivation) (op : Privileged),
    let a := Activation.replay lim history
    (token,op) ∈ (Commands.run a session s cs owner).guarded →
      Cmd.guarded token op ∈ cs ∧ ∃ t, Activation.Issued lim history token t ∧
        t ≤ a.now ∧ a.now ≤ t + lim.activationWindow

/-- PRIMARY SPEC
Completions consume task identifiers. A stale scoped task can never deliver,
and cancellation reports exactly the stale tasks to the host (V-2). -/
def commands_tasks : Prop :=
  ∀ (μ : Type) (lim : Limits) (session : Lifecycle.Session μ) (s : Commands.State μ lim),
    (∀ id msg reply, (taskDone session s id msg).2 = some reply →
      reply = msg ∧ (∃ j ∈ s.jobs, j.id = id ∧ live session j.owner) ∧
        ∀ j ∈ (taskDone session s id msg).1.jobs, j.id ≠ id) ∧
    (∀ j, j ∈ (cancelDead session s).1.jobs ↔ j ∈ s.jobs ∧ live session j.owner) ∧
    ∀ id, id ∈ (cancelDead session s).2 ↔ ∃ j ∈ s.jobs, ¬live session j.owner ∧ j.id = id

/-- SECONDARY SPEC
A delay is measured from the runtime clock at execution. Full timer queues
defer the command. An acknowledgment retires its pending effect permanently
without resetting the counter (V-10). -/
def commands_pending : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (a : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner) (s : Commands.State μ lim) (d : Duration) (msg : μ)
    (id : EffectId),
    (issue a session owner s (.after d msg : Cmd μ ε) =
      match s.timers.after a.now d msg with
      | (timers,none) => some ({s with timers},.scheduled (a.now+d))
      | (_,some _) => none) ∧
    ((acknowledge s id).2 = true ↔ id ∈ s.effects) ∧
    id ∉ (acknowledge s id).1.effects ∧ (acknowledge s id).1.nextEffect = s.nextEffect

end LeanGtk.Spec
