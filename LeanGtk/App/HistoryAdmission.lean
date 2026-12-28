import LeanGtk.App.HistoryInput

/-! # Admission before a window budget (Plan.md §4.11 C-1, review/PLAN.md §3b)

The shared scheduler samples time here. Per-window ledgers only see the
queued samples later, when their turns run. The low-level `accept` function
does not enforce an empty work queue. Both input adapters check it before
calling `accept`. Assistive actions are requests about a presentation, not
native input. A stale assist can be ignored while a stale address fails.
-/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}
  {m t next : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error}

/-- A successful assist keeps the global scheduler unchanged and never
queues an input event. An ineligible lifetime cannot even request focus.
`accept_assist` exposes the exact generation, node, action and description checks. -/
theorem assist_history {o : Owner} {a : Assist} (ok : accept m (.assist o a) = .ok (t,errors)) :
    t.state.global = m.state.global ∧
    (m.state.roster.live o = false → t = m) ∧
    (t.todo = m.todo ∨ ∃ msg token anim, t.todo = [(o,.retry [⟨msg,some token,anim⟩])]) := by
  rcases (accept_assist ok).2 with rfl | ⟨_,live,_,_,_,reply,anim,_,_,_,_,_,_,_,_,edit⟩
  · exact ⟨rfl,fun _ => rfl,.inl rfl⟩
  cases reply <;> rw [edit]
  · exact ⟨rfl,fun stale => absurd live (by simp [stale]),.inr ⟨_,_,_,rfl⟩⟩
  · exact ⟨rfl,fun stale => absurd live (by simp [stale]),.inl rfl⟩

/-- A broadcast installs a turn for every owner in declaration order. The
first owner receives any callbacks after the entire broadcast. -/
def broadcast (owners : List Owner) (first : Owner) (event : HostInput μ ρ)
    (callbacks : List (Host.Pending μ)) : List (Owner × HostInput μ ρ) :=
  let events := owners.map (·,event)
  if callbacks.isEmpty then events else events ++ [(first,.retry callbacks)]

/-- Exact shared clock update and owner queue. The original sample is
retained for the per-window clocks, even on rollback. -/
theorem clock_history {sample : Instant} (ok : accept m (.clock sample) = .ok (t,errors)) :
    let s := m.state
    let g := Host.clock s.cfg.host s.subscriptions s.global sample m.drive
    ∃ first, s.roster.owners.head? = some first ∧
      t.state.global = {g.state with queue := {}} ∧ errors = g.errors ∧
      t.state.global.clock.now = max s.global.clock.now sample ∧
      t.todo = broadcast s.roster.owners first (.clock sample) (g.state.queue.items.toList ++ g.retry) := by
  simp only [accept,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i first found
  cases ok
  exact ⟨first,found,rfl,rfl,Host.clock_now ..,rfl⟩

/-- Appearance installs the new environment for later windows and queues
only appearance notifications and their ordinary callback suffix. -/
theorem appearance_history {a : Appearance} (ok : accept m (.appearance a) = .ok (t,errors)) :
    let s := m.state
    let callbacks := (Route.appearance s.subscriptions a).map fun x => Host.Pending.mk x none none
    ∃ first, s.roster.owners.head? = some first ∧
      t.state.global = s.global ∧ t.state.appearance = a ∧
      t.state.cfg.context.env = a.install s.cfg.context.env ∧
      t.todo = broadcast s.roster.owners first (.appearance a) callbacks := by
  simp only [accept,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i first found
  cases ok
  exact ⟨first,found,rfl,rfl,rfl,rfl⟩

/-- Explicit admission time. Window clocks have not processed a broadcast yet. -/
def admissionTime (now : Instant) : Input μ ρ → Instant
  | .clock sample => max now sample
  | _ => now

/-- No admission changes the allocator or any stored ledger. This includes
pending departure sessions and all assistive focus edits. The scheduler
accepts only a forward sample, and addressed work has a live recipient. -/
theorem admit_history (ok : accept m i = .ok (t,errors)) :
    t.state.serial = m.state.serial ∧ t.state.roster = m.state.roster ∧
    (∀ o, ledger? t o = ledger? m o) ∧
    (∀ o e, i.addressed? = some (o,e) → m.state.roster.live o = true ∧ t.todo = [(o,e)]) ∧
    t.state.global.clock.now = admissionTime m.state.global.clock.now i ∧
    m.state.global.clock.now ≤ t.state.global.clock.now := by
  have same := accept_admitted ok
  refine ⟨same.serial,same.roster,fun o => ?_,fun _ _ h =>
    ⟨(accept_target ok h).1,(accept_addressed ok h).1⟩,?_⟩
  · have h := congrArg (Option.map fun (s : Host.State μ lim) => s.route.activation) (same.host o)
    simpa only [Option.map_map,Function.comp_def,ledger?] using h
  have time : t.state.global.clock.now = admissionTime m.state.global.clock.now i := by
    cases i with
    | clock sample => exact (clock_history ok).choose_spec.2.2.2.1
    | appearance a => rw [(appearance_history ok).choose_spec.2.1]; rfl
    | assist o a => rw [(assist_history ok).1]; rfl
    | reopen | pump | quit =>
      simp only [accept,pure,Except.pure] at ok
      repeat' split at ok
      all_goals first | contradiction | cases ok; rfl
    | _ => rw [(accept_target ok rfl).2]; rfl
  refine ⟨time,?_⟩
  rw [time]
  cases i <;> first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

/-- A successful input adapter was idle, passed ordinary admission and ran
the matching continuation. A restricted denial cannot install a replacement
machine, even for a caller supplying a matching field ticket. -/
theorem advance_accepted {profile : Option Restricted.Profile} {p : Program σ μ ε ρ}
    {mode : Runtime.Mode μ} {out : Output μ ε}
    (ok : advance profile p m i mode = .ok (next,out)) :
    m.busy = false ∧ ∃ middle diagnostics report,
      accept m i = .ok (middle,diagnostics) ∧
      proceed profile p middle mode = (next,report) ∧
      out = {report with errors := diagnostics.toArray ++ report.errors} := by
  cases profile with
  | none =>
    obtain ⟨idle,u,es,accepted,rfl,reported⟩ := step_ok ok
    exact ⟨idle,u,es,_,accepted,rfl,reported⟩
  | some cfg =>
    obtain ⟨u,es,a,accepted,_,done,reported⟩ := Restricted.stepMachine_resume ok
    refine ⟨?_,u,es,a,accepted,done,reported⟩
    cases busy : m.busy with
    | false => rfl
    | true =>
      simp only [advance,Restricted.stepMachine,Restricted.step,busy,↓reduceIte,bind,Except.bind,
        throw,throwThe,MonadExceptOf.throw] at ok
      split at ok <;> try contradiction
      rename_i denied
      split at denied <;> contradiction

/-- The two production adapters cannot overwrite pending work or deliver an
addressed input to a retired owner. A stale assist is handled separately. -/
theorem advance_rejected (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (i : Input μ ρ) (mode : Runtime.Mode μ)
    (bad : m.busy = true ∨ ∃ o e, i.addressed? = some (o,e) ∧ m.state.roster.live o = false) :
    ∃ error, advance profile p m i mode = .error error := by
  cases result : advance profile p m i mode with
  | error e => exact ⟨e,rfl⟩
  | ok output =>
    obtain ⟨next,out⟩ := output
    obtain ⟨idle,_,_,_,accepted,_⟩ := advance_accepted result
    rcases bad with busy | ⟨o,e,address,stale⟩
    · simp [idle] at busy
    · simp [(accept_target accepted address).1] at stale

/-- Native input in the admitted queue came from the corresponding native
action. Account for the low-level function being called on a busy machine
by distinguishing an already pending input. -/
theorem native_origin (ok : accept m i = .ok (t,errors)) {o : Owner} {raw : RawEvent}
    (inside : (o,HostInput.native raw) ∈ t.todo) :
    (o,HostInput.native raw) ∈ m.todo ∨ i = .native o raw := by
  cases i with
  | clock sample =>
    obtain ⟨_,_,_,_,_,todo⟩ := clock_history ok
    unfold broadcast at todo
    split at todo <;> simp [todo] at inside
  | appearance a =>
    obtain ⟨_,_,_,_,_,todo⟩ := appearance_history ok
    unfold broadcast at todo
    split at todo <;> simp [todo] at inside
  | assist owner a =>
    rcases (assist_history ok).2.2 with same | ⟨_,_,_,todo⟩
    · exact .inl (same ▸ inside)
    · simp [todo] at inside
  | reopen | pump | quit =>
    simp only [accept,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | cases ok; simp at inside <;> exact .inl inside
  | native owner event =>
    have todo := (accept_addressed ok rfl).1
    simp only [todo,List.mem_singleton,Prod.mk.injEq,HostInput.native.injEq] at inside
    exact .inr (by rw [inside.1,inside.2])
  | _ =>
    have todo := (accept_addressed ok rfl).1
    simp [todo] at inside

/-- The history delta for the first staged budget acts on the *pre-admission*
ledgers. Every event in it comes from the validated batch of that exact,
live, newly supplied owner. Neither a clock broadcast nor an assistive
callback can substitute for the originating native action. -/
theorem admission_stage (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (ok : accept m i = .ok (t,errors)) (idle : m.busy = false) :
    let after := (staged profile mode p t).1
    m.state.serial ≤ after.state.serial ∧
    (∀ o, ledger? after o = (ledger? m o).map
      (fun s => (stageActions t o).foldl (Activation.Trace.advance lim) s)) ∧
    ∀ o e, Activation.Trace.Action.input e ∈ stageActions t o →
      ∃ raw w, i = .native o raw ∧ m.state.roster.live o = true ∧
        m.state.windows[o]? = some w ∧ e ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  intro after
  obtain ⟨serial,_,ledgers,_⟩ := admit_history ok
  obtain ⟨mono,stored⟩ := stage_ledgers profile mode p t
  refine ⟨serial ▸ mono,fun o => (stored o).trans (by rw [ledgers]),?_⟩
  intro o e inside
  obtain ⟨raw,w,_,turn,old,_,_,_,mem,_⟩ := stage_input_valid profile mode p t o e inside
  obtain ⟨⟨owner,event⟩,head,hit⟩ := Option.bind_eq_some_iff.mp turn
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  have pending := List.mem_of_mem_head? head
  rcases native_origin ok pending with previous | input
  · have empty : m.todo = [] := by simpa [Machine.busy] using idle
    simp [empty] at previous
  · subst i
    exact ⟨raw,w,rfl,(accept_target ok rfl).1,(accept_addressed ok rfl).2.1 ▸ old,mem⟩

end LeanGtk.Windows.History
