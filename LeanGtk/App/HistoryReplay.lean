import LeanGtk.App.HistoryAdmission
import LeanGtk.App.HistoryIssue
import LeanGtk.App.HistoryOwners

/-! # Replay of a real window budget (Plan.md §4.11 C-1, review/PLAN.md §3b)

The delta is computed without reading the result machine. Keep the serviced
owner's actions even on a turn that retires it. The storage flag determines
whether a later lookup can observe the resulting ledger. A new full address
starts from the empty ledger, never from another window with the same key.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The exact per-generation changes, global allocator and scheduler sample
for one call. The action list remains meaningful after storage disappears. -/
structure Contribution where
  actions : Owner → List Action
  stores : Owner → Bool
  serial : Nat
  time : Instant

/-- A replay equation against the actual input ledger. No replay hypothesis
about the input is necessary. The generation bound also covers a retired
window with departure callbacks. -/
structure BudgetEffect (m n : Machine σ μ ε ρ lim) (c : Contribution) : Prop where
  born : Born n.state
  serial : n.state.serial = c.serial
  time : n.state.global.clock.now = c.time
  serialMono : m.state.serial ≤ n.state.serial
  timeMono : m.state.global.clock.now ≤ n.state.global.clock.now
  retired : ∀ o : Owner, m.state.roster.live o = false → o.birth ≤ m.state.roster.generation →
    n.state.roster.live o = false ∧ o.birth ≤ n.state.roster.generation
  ledgers : ∀ o, ledger? n o =
    if c.stores o then some ((c.actions o).foldl (Activation.Trace.advance lim)
      ((ledger? m o).getD Activation.State.initial)) else none

/-- A busy budget stops after staging. Otherwise the policy-specific
command drain can change the publication decision before repaint. -/
def budget (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Contribution :=
  let portion := staged profile mode p m
  if portion.1.busy then
    ⟨stageActions m,fun o => (ledger? m o).isSome,portion.1.state.serial,m.state.global.clock.now⟩
  else
    let t := (flushCommands profile portion.1 portion.2).1
    ⟨fun o => stageActions m o ++ publicationActions mode p t o,
      publicationStores p t,portion.1.state.serial,m.state.global.clock.now⟩

private theorem stage_missing (m : Machine σ μ ε ρ lim) (o : Owner)
    (absent : ledger? m o = none) : stageActions m o = [] := by
  simp only [ledger?,Option.map_eq_none_iff] at absent
  unfold stageActions
  split
  · rfl
  rename_i owner input w turn
  split
  · rename_i same
    subst owner
    obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp turn
    obtain ⟨_,held,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rw [held] at absent
    contradiction
  · rfl

private theorem stage_default (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) :
    (ledger? (staged profile mode p m).1 o).getD Activation.State.initial =
      (stageActions m o).foldl (Activation.Trace.advance lim) ((ledger? m o).getD Activation.State.initial) := by
  rw [(stage_ledgers profile mode p m).2 o]
  cases found : ledger? m o with
  | none => rw [stage_missing m o found]; rfl
  | some w => rfl

/-- Staging, issuing commands, publication and all output scheduling in
the two production continuations. Stale queue heads and busy returns are
included. The global clock does not advance on a continuation. -/
theorem resume_effect (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) :
    BudgetEffect m (proceed profile p m mode).1 (budget profile mode p m) := by
  let portion := staged profile mode p m
  have schedule := (proceed_state profile p m mode).state
  obtain ⟨roster,global,_⟩ := stage_actions profile mode p m
  obtain ⟨mono,ledgers⟩ := stage_ledgers profile mode p m
  have kept : Born portion.1.state := born.transfer roster fun o miss => by
    rw [ledgers,miss]; rfl
  change (proceed profile p m mode).1.state = (beforeOutput profile mode p portion).1.state at schedule
  change portion.1.state.roster = m.state.roster at roster
  change portion.1.state.global = m.state.global at global
  simp only [beforeOutput] at schedule
  unfold budget
  change BudgetEffect _ _ (if portion.1.busy then _ else _)
  split
  · rename_i busy
    rw [ite_eq_left busy] at schedule
    refine ⟨by rw [schedule]; exact kept,by rw [schedule],by rw [schedule,global],
      by rw [schedule]; exact mono,by rw [schedule,global]; exact Nat.le_refl _,?_,?_⟩
    · intro o dead old
      rw [schedule,roster]
      exact ⟨dead,old⟩
    · intro o
      have eq : ledger? (proceed profile p m mode).1 o = ledger? portion.1 o := by
        unfold ledger?; rw [schedule]
      rw [eq,ledgers o]
      have helper (x : Option Activation.State) :
          x.map (fun s => (stageActions m o).foldl (Activation.Trace.advance lim) s) =
            if x.isSome then some ((stageActions m o).foldl (Activation.Trace.advance lim)
              (x.getD Activation.State.initial)) else none := by cases x <;> rfl
      exact helper _
  · rename_i done
    rw [ite_eq_right done] at schedule
    let b := flushCommands profile portion.1 portion.2
    have ran := issue_history profile portion.1 portion.2
    have still : Born b.1.state := kept.transfer ran.roster fun o miss => (ran.ledgers o).trans miss
    have closed := publication_ledgers profile mode p b.1 b.2 still
    obtain ⟨serial,time,bound,all⟩ := closed
    change (proceed profile p m mode).1.state = (publication profile mode p b.1 b.2).1.state at schedule
    have nextSerial : (proceed profile p m mode).1.state.serial = portion.1.state.serial := by
      rw [schedule,serial]; exact ran.serial
    have now : (proceed profile p m mode).1.state.global.clock.now = m.state.global.clock.now := by
      rw [schedule,time,show b.1.state.global = _ from ran.global,global]
    refine ⟨by rw [schedule]; exact bound,nextSerial,now,
      by rw [nextSerial]; exact mono,Nat.le_of_eq now.symm,?_,?_⟩
    · intro o dead old
      have same : b.1.state.roster = m.state.roster := ran.roster.trans roster
      rw [schedule]
      exact (publication_retired profile mode p b.1 b.2 o
        (by rw [same]; exact dead) (by rw [same]; exact old)).2
    · intro o
      have eq : ledger? (proceed profile p m mode).1 o =
          ledger? (publication profile mode p b.1 b.2).1 o := by unfold ledger?; rw [schedule]
      rw [eq,all o,show ledger? b.1 o = _ from ran.ledgers o,
        show (ledger? portion.1 o).getD Activation.State.initial = _ from stage_default profile mode p m o]
      simp only [List.foldl_append]
      rfl

/-- No action is recorded for an unsuccessful attempt or a host-only edit. -/
def silentContribution (m : Machine σ μ ε ρ lim) : Contribution :=
  ⟨fun _ => [],fun o => (ledger? m o).isSome,m.state.serial,m.state.global.clock.now⟩

/-- Reconstruct a successful entry from its call arguments. The admission
projection is used only for successful step entries. Failures are separate
constructors, so a restricted refusal cannot become a successful step. At
startup add a clock sample for every initially opened full address before
the first budget, including windows retired by an init command. -/
def Entry.contribution (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (entry : Entry σ μ ε ρ lim) : Contribution :=
  match entry.prior,entry.stage with
  | none,.start _ =>
    match seed p cfg serialize with
    | .error _ => ⟨fun _ => [],fun _ => false,0,0⟩
    | .ok m =>
      let c := budget profile mode p m
      {c with actions := fun o =>
        (if (ledger? m o).isSome then [.clock 0] else []) ++ c.actions o}
  | some m,.step i _ =>
    match accept m i with
    | .error _ => silentContribution m
    | .ok (t,_) => budget profile mode p t
  | some m,.resume _ => budget profile mode p m
  | some m,_ => silentContribution m
  | none,_ => ⟨fun _ => [],fun _ => false,0,0⟩

/-- Reconstruct the per-address chronological trace. No action depends on
the observed result ledger. -/
def traceActions (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) : List Action :=
  entries.flatMap fun e => (e.contribution profile mode p cfg serialize).actions o

/-- Publication contributes only clocks. An input in an entry's replay
must have come from the validator at the staging boundary. -/
theorem budget_input (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (e : Event)
    (inside : Action.input e ∈ (budget profile mode p m).actions o) :
    Action.input e ∈ stageActions m o := by
  simp only [budget] at inside
  split at inside
  · exact inside
  dsimp only at inside
  rcases List.mem_append.mp inside with seen | impossible
  · exact seen
  obtain ⟨samples,_,eq⟩ := publication_clocks mode p
    (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).1 o
  rw [eq] at impossible
  simp at impossible

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ}
  {p : Program σ μ ε ρ} {m n : Machine σ μ ε ρ lim} {out : Output μ ε} {i : Input μ ρ}

/-- The actual resume constructor consumes its recorded contribution,
including busy turns and callbacks arriving after shutdown. -/
theorem resume_entry (cfg : Runtime.Config μ lim) (serialize : Bool) (born : Born m.state)
    (ok : proceed profile p m mode = (n,out)) :
    BudgetEffect m n (Entry.contribution profile mode p cfg serialize ⟨some m,.resume out,n⟩) := by
  have h := resume_effect profile mode p m born
  rw [ok] at h
  exact h

/-- Both step adapters use the pre-admission ledger, update global time
by the admitted sample, and process only their own validated native batch.
The output can include additional diagnostics from admission. -/
theorem step_entry (cfg : Runtime.Config μ lim) (serialize : Bool) (born : Born m.state)
    (ok : advance profile p m i mode = .ok (n,out)) :
    let c := Entry.contribution profile mode p cfg serialize ⟨some m,.step i out,n⟩
    BudgetEffect m n c ∧ n.state.global.clock.now = admissionTime m.state.global.clock.now i ∧
    ∀ o e, Action.input e ∈ c.actions o →
      ∃ raw w, i = .native o raw ∧ m.state.roster.live o = true ∧
        m.state.windows[o]? = some w ∧ e ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  obtain ⟨idle,t,_,report,accepted,turn,_⟩ := advance_accepted ok
  obtain ⟨serial,roster,ledgers,_,clock,later⟩ := admit_history accepted
  have mid : Born t.state := born.transfer roster fun o h => (ledgers o).trans h
  have effect := resume_effect profile mode p t mid
  rw [turn] at effect
  have same : n.state.global.clock.now = t.state.global.clock.now := by
    rw [effect.time]
    simp only [budget]
    split <;> rfl
  simp only [Entry.contribution,accepted]
  refine ⟨⟨effect.born,effect.serial,effect.time,?_,Nat.le_trans later effect.timeMono,?_,?_⟩,
    same.trans clock,?_⟩
  · rw [← serial]; exact effect.serialMono
  · intro o dead old
    exact effect.retired o (by rw [roster]; exact dead) (by rw [roster]; exact old)
  · intro o
    rw [← ledgers o]
    exact effect.ledgers o
  · intro o e hit
    exact (admission_stage profile mode p accepted idle).2.2 o e
      (budget_input profile mode p t o e hit)

/-- Time and issuance never regress within a stored lifetime. No relation
between two different generations sharing a key is used. -/
theorem BudgetEffect.progress {c : Contribution} (h : BudgetEffect m n c) {o : Owner}
    {before after : Activation.State} (old : ledger? m o = some before)
    (next : ledger? n o = some after) :
    before.now ≤ after.now ∧ before.issued ≤ after.issued := by
  rw [h.ledgers,old] at next
  split at next <;> try contradiction
  cases next
  exact fold_mono lim before (c.actions o)

/-- All later command, publication and scheduling stages leave the event
batch in its original validation order, including the final close. -/
theorem resume_events (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (proceed profile p m mode).2.events = (staged profile mode p m).2.events := by
  rw [(proceed_state profile p m mode).events]
  simp only [beforeOutput]
  split
  · rfl
  · let t := staged profile mode p m
    let b := flushCommands profile t.1 t.2
    exact (publication_map profile mode p b.1 b.2).1.events.trans
      (issue_history profile t.1 t.2).events

/-- Every input action in a continuation has the complete ordered validator
batch as its actual report. A stored departure can receive queued work,
so this result uses the precise stored generation and queue head. -/
theorem resume_input (ok : proceed profile p m mode = (n,out)) (o : Owner) (e : Event)
    (inside : Action.input e ∈ (budget profile mode p m).actions o) :
    ∃ raw w, m.turn? = some (o,.native raw,w) ∧ m.state.windows[o]? = some w ∧
      out.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·) ∧
      e ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  have stagedInput := budget_input profile mode p m o e inside
  obtain ⟨raw,w,_,turn,hit,_,_,batch,mem,_⟩ := stage_input_valid profile mode p m o e stagedInput
  have events := resume_events profile mode p m
  rw [ok] at events
  exact ⟨raw,w,turn,hit,events.trans batch,mem⟩

/-- On the first budget, the validated stream and all its generated repairs
are from the addressed live window before admission. Appended diagnostics
cannot substitute a different event list. -/
theorem step_input (cfg : Runtime.Config μ lim) (serialize : Bool)
    (ok : advance profile p m i mode = .ok (n,out)) (o : Owner) (e : Event)
    (inside : Action.input e ∈
      (Entry.contribution profile mode p cfg serialize ⟨some m,.step i out,n⟩).actions o) :
    ∃ raw w, i = .native o raw ∧ m.state.roster.live o = true ∧ m.state.windows[o]? = some w ∧
      out.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·) ∧
      e ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  obtain ⟨idle,t,_,report,accepted,turn,reported⟩ := advance_accepted ok
  simp only [Entry.contribution,accepted] at inside
  obtain ⟨raw,w,address,live,old,mem⟩ := (admission_stage profile mode p accepted idle).2.2 o e
    (budget_input profile mode p t o e inside)
  obtain ⟨other,prev,head,stored,batch,_⟩ := resume_input turn o e inside
  subst i
  obtain ⟨todo,windows,_⟩ := accept_addressed accepted rfl
  rw [windows,old] at stored
  cases stored
  simp only [Machine.turn?,todo,List.head?_cons,Option.bind_some,windows,old,Option.map_some] at head
  cases head
  exact ⟨raw,w,rfl,live,old,by rw [reported]; exact batch,mem⟩

end LeanGtk.Windows.History
