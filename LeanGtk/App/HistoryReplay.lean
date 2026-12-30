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

/-- What one budget contributes, from its first part. A busy budget stops there. Otherwise the
policy-specific command drain can change the publication decision before repaint. -/
def budgetFrom (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (portion : Machine σ μ ε ρ lim × Output μ ε) : Contribution :=
  if portion.1.busy then
    ⟨stageActions m,fun o => (ledger? m o).isSome,portion.1.state.serial,m.state.global.clock.now⟩
  else
    let t := (flushCommands profile portion.1 portion.2).1
    ⟨fun o => stageActions m o ++ publicationActions mode p t o,
      publicationStores p t,portion.1.state.serial,m.state.global.clock.now⟩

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

/-- An absent address cannot have a serviced input or reserve a serial. -/
theorem stage_missing (m : Machine σ μ ε ρ lim) (o : Owner)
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

variable {part : Machine σ μ ε ρ lim × Output μ ε}

private theorem portion_default {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim}
    (h : Restricted.Scoped.Staged p m part) (o : Owner) :
    (ledger? part.1 o).getD Activation.State.initial =
      (stageActions m o).foldl (Activation.Trace.advance lim) ((ledger? m o).getD Activation.State.initial) := by
  rw [(portion_ledgers h).2 o]
  cases found : ledger? m o with
  | none => rw [stage_missing m o found]; rfl
  | some w => rfl

/-- Staging, issuing commands, publication and all output scheduling in
each launch, after any first part that is `Staged`. Stale queue heads and busy returns are
included. The global clock does not advance on a continuation. -/
theorem portion_effect (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim} (staged : Restricted.Scoped.Staged p m part)
    (born : Born m.state) :
    BudgetEffect m (afterStage profile mode p part).1 (budgetFrom profile mode p m part) := by
  let portion := part
  have schedule := (output_history profile mode p part).state
  have roster := staged.roster
  have global := staged.global
  obtain ⟨mono,ledgers⟩ := portion_ledgers staged
  have kept : Born portion.1.state := born.transfer roster fun o miss => by
    rw [ledgers,miss]; rfl
  change (afterStage profile mode p part).1.state = (beforeOutput profile mode p portion).1.state at schedule
  change portion.1.state.roster = m.state.roster at roster
  change portion.1.state.global = m.state.global at global
  simp only [beforeOutput] at schedule
  unfold budgetFrom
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
      have eq : ledger? (afterStage profile mode p part).1 o = ledger? portion.1 o := by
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
    change (afterStage profile mode p part).1.state = (publication profile mode p b.1 b.2).1.state at schedule
    have nextSerial : (afterStage profile mode p part).1.state.serial = portion.1.state.serial := by
      rw [schedule,serial]; exact ran.serial
    have now : (afterStage profile mode p part).1.state.global.clock.now = m.state.global.clock.now := by
      rw [schedule,time,show b.1.state.global = _ from ran.global,global]
    refine ⟨by rw [schedule]; exact bound,nextSerial,now,
      by rw [nextSerial]; exact mono,Nat.le_of_eq now.symm,?_,?_⟩
    · intro o dead old
      have same : b.1.state.roster = m.state.roster := ran.roster.trans roster
      rw [schedule]
      exact (publication_retired profile mode p b.1 b.2 o
        (by rw [same]; exact dead) (by rw [same]; exact old)).2
    · intro o
      have eq : ledger? (afterStage profile mode p part).1 o =
          ledger? (publication profile mode p b.1 b.2).1 o := by unfold ledger?; rw [schedule]
      rw [eq,all o,show ledger? b.1 o = _ from ran.ledgers o,
        show (ledger? portion.1 o).getD Activation.State.initial = _ from portion_default staged o]
      simp only [List.foldl_append]
      rfl

/-- Staging, issuing commands, publication and all output scheduling in
the two production continuations. Stale queue heads and busy returns are
included. The global clock does not advance on a continuation. -/
theorem resume_effect (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) :
    BudgetEffect m (proceed profile p m mode).1 (budget profile mode p m) := by
  rw [proceed_eq]
  exact portion_effect profile mode (staged_portion profile mode p m) born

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
theorem portion_action {profile : Option Restricted.Profile} {mode : Runtime.Mode μ}
    {p : Program σ μ ε ρ} {m : Machine σ μ ε ρ lim} {o : Owner} {e : Event}
    (inside : Action.input e ∈ (budgetFrom profile mode p m part).actions o) :
    Action.input e ∈ stageActions m o := by
  simp only [budgetFrom] at inside
  split at inside
  · exact inside
  dsimp only at inside
  rcases List.mem_append.mp inside with seen | impossible
  · exact seen
  obtain ⟨samples,_,eq⟩ := publication_clocks mode p
    (flushCommands profile part.1 part.2).1 o
  rw [eq] at impossible
  simp at impossible

/-- `portion_action` for the ordinary and the class-only budget. -/
theorem budget_input (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (e : Event)
    (inside : Action.input e ∈ (budget profile mode p m).actions o) :
    Action.input e ∈ stageActions m o := portion_action (part := staged profile mode p m) inside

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
theorem portion_events (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (part : Machine σ μ ε ρ lim × Output μ ε) :
    (afterStage profile mode p part).2.events = part.2.events := by
  rw [(output_history profile mode p part).events]
  simp only [beforeOutput]
  split
  · rfl
  · let b := flushCommands profile part.1 part.2
    exact (publication_map profile mode p b.1 b.2).1.events.trans
      (issue_history profile part.1 part.2).events

/-- `portion_events` for the ordinary and the class-only budget. -/
theorem resume_events (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (proceed profile p m mode).2.events = (staged profile mode p m).2.events := by
  rw [proceed_eq]
  exact portion_events ..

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

variable {cfg : Runtime.Config μ lim} {serialize : Bool}

private theorem empty_stage (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (opened : Opened m) :
    staged profile mode p m = (m,{}) := by
  cases profile <;> simp [staged,serve,Restricted.stage,opened.todo]

private theorem first_budget (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (opened : Opened m) :
    let b := flushCommands profile m {}
    budget profile mode p m =
      ⟨publicationActions mode p b.1,publicationStores p b.1,m.state.serial,m.state.global.clock.now⟩ := by
  have idle : m.busy = false := by simp [Machine.busy,opened.todo]
  simp [budget,empty_stage profile mode p opened,idle,stageActions,Machine.turn?,opened.todo]

private theorem opening_samples (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (opened : Opened m) (o : Owner) :
    ∀ a ∈ (budget profile mode p m).actions o, a = .clock 0 := by
  rw [first_budget profile mode p opened]
  let b := flushCommands profile m {}
  have ran := issue_history profile m {}
  have zero : b.1.state.global.clock.now = 0 := by
    rw [show b.1.state.global = _ from ran.global,opened.now]
  have old (w : WindowState μ lim) (found : b.1.state.windows[o]? = some w) :
      w.host.clock.now = 0 := by
    have eq : (b.1.state.windows[o]?).map (·.host.clock) =
        (m.state.windows[o]?).map (·.host.clock) := ran.clocks o
    rw [found,Option.map_some] at eq
    obtain ⟨v,hit,clock⟩ := Option.map_eq_some_iff.mp eq.symm
    rw [← clock]
    exact (opened.fresh o v hit).2.1
  change ∀ a ∈ publicationActions mode p b.1 o, a = .clock 0
  simp only [publicationActions]
  split
  · simp
  simp only [postActions]
  split
  · simp
  rename_i x slot
  obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
  have time : x.2.host.clock.now = 0 := by
    rcases (decide_owners p b.1).lookup x mem with hit | ⟨_,_,clock,_⟩
    · exact old _ hit
    · exact clock.trans zero
  unfold paintActions
  split <;> split <;> simp [zero,time]

private theorem replay_zero (lim : Limits) (xs : List Action) (samples : ∀ a ∈ xs, a = .clock 0) :
    replay lim xs = Activation.State.initial := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨rfl,rest⟩ := List.forall_mem_cons.mp samples
    exact ih rest

/-- Initial dispatch checks the first owner's original queue. Neither
serialized placement nor a normal record can carry a privileged request
before the first input. This does not prevent unguarded init commands. -/
theorem seed_issue (profile : Option Restricted.Profile)
    (ok : seed p cfg serialize = .ok m) :
    let b := flushCommands profile m {}
    Issued profile m b.1 {} b.2 ∧
    ∀ x ∈ b.2.records.toList ++ b.1.clipboard.toList,
      ∀ token op, x.2.request ≠ .privileged token op := by
  intro b
  have ran := issue_history profile m {}
  refine ⟨ran,?_⟩
  obtain ⟨⟨rs,order,records⟩,slot⟩ := ran.authority
  have empty : b.2.records.toList = rs := by simpa using order
  intro x mem token op privileged
  have checked : Checked profile m x := by
    rw [empty] at mem
    rcases List.mem_append.mp mem with record | held
    · exact records x record
    · exact slot (seed_commands ok).2.2.1 x held
  obtain ⟨w,hit,accepts⟩ := (checked token op privileged).2.2.2.2
  rw [((seed_opened ok).fresh _ w hit).2.2] at accepts
  contradiction

/-- Both serialized and ordinary launches run this exact first issue
and publication sequence. Opening history remains visible for an owner
that an init command retires before the first backend announcement. -/
structure InitialBudget (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (n : Machine σ μ ε ρ lim) (out : Output μ ε) (history : Owner → List Action) : Prop where
  source : ∃ m first, seed p cfg serialize = .ok m ∧ Opened m ∧
    m.added.head? = some first ∧ m.waiting = p.init.2.map (first,·) ∧
    proceed profile p m mode = (n,out) ∧
    (let b := flushCommands profile m {}
     Issued profile m b.1 {} b.2 ∧
     Scheduled (publication profile mode p b.1 b.2) (n,out)) ∧
    ∀ (o : Owner) w, m.state.windows[o]? = some w →
      o.birth ≤ n.state.roster.generation ∧
      history o = .clock 0 :: (budget profile mode p m).actions o
  born : Born n.state
  serial : n.state.serial = 0
  now : n.state.global.clock.now = 0
  events : out.events = []
  samples : ∀ o, ∀ a ∈ history o, a = .clock 0
  empty : ∀ o, replay lim (history o) = Activation.State.initial
  ledger : ∀ o, ledger? n o =
    if (Entry.contribution profile mode p cfg serialize ⟨none,.start out,n⟩).stores o then
      some (replay lim (history o)) else none
  future : ∀ o, n.state.roster.generation < o.birth → history o = []

/-- Exact base case for prefix induction. A launch can run commands,
retire owners and publish frames, but cannot issue an activation. This
covers every owner, including absent or still-stored departures. -/
theorem windows_initial_history (ok : launch profile p cfg mode serialize = .ok (n,out)) :
    InitialBudget profile mode p cfg serialize n out
      (traceActions profile mode p cfg serialize [⟨none,.start out,n⟩]) := by
  rw [launch_seed] at ok
  cases found : seed p cfg serialize with
  | error err => rw [found] at ok; contradiction
  | ok m =>
    rw [found] at ok
    have turn : proceed profile p m mode = (n,out) := Except.ok.inj ok
    have opened := seed_opened found
    have effect := resume_effect profile mode p m opened.born
    have schedule := proceed_state profile p m mode
    have events := resume_events profile mode p m
    rw [turn] at effect schedule events
    have idle : m.busy = false := by simp [Machine.busy,opened.todo]
    rw [empty_stage profile mode p opened] at events schedule
    simp only [beforeOutput,idle,Bool.false_eq_true,ite_false] at schedule
    let b := flushCommands profile m {}
    have ran := (seed_issue profile found).1
    have bound : Born b.1.state := opened.born.transfer ran.roster fun o miss =>
      (ran.ledgers o).trans miss
    have state : n.state = (publication profile mode p b.1 b.2).1.state := schedule.state
    have generation : m.state.roster.generation ≤ n.state.roster.generation := by
      have same : b.1.state.roster = m.state.roster := ran.roster
      rw [state,← same]
      rcases (publication_owners profile mode p b.1 b.2).2.2 with quiet | installed
      · rw [quiet]; exact Nat.le_refl _
      · rw [installed,(decide_owners p b.1).generation]
        exact Nat.le_succ _
    let history := traceActions profile mode p cfg serialize [⟨none,.start out,n⟩]
    have action (o : Owner) : history o =
        (if (ledger? m o).isSome then [.clock 0] else []) ++
          (budget profile mode p m).actions o := by
      simp only [history,traceActions,List.flatMap_singleton,Entry.contribution,found]
    have clocks (o : Owner) : ∀ a ∈ history o, a = .clock 0 := by
      rw [action]
      intro a ha
      rcases List.mem_append.mp ha with first | rest
      · split at first
        · exact List.mem_singleton.mp first
        · contradiction
      · exact opening_samples profile mode p opened o a rest
    have clean (o : Owner) : replay lim (history o) = Activation.State.initial :=
      replay_zero lim _ (clocks o)
    refine ⟨?_,effect.born,?_,?_,events,clocks,clean,?_,?_⟩
    · obtain ⟨_,_,_,_,first,head,commands⟩ := seed_commands found
      refine ⟨m,first,found,opened,head,commands,turn,⟨ran,schedule⟩,?_⟩
      intro o w hit
      refine ⟨Nat.le_trans (opened.born o w hit) generation,?_⟩
      change history o = .clock 0 :: (budget profile mode p m).actions o
      rw [action,(opened.replay o w hit).1]
      rfl
    · exact effect.serial.trans (by rw [first_budget profile mode p opened]; exact opened.serial)
    · exact effect.time.trans (by rw [first_budget profile mode p opened]; exact opened.now)
    · intro o
      have seedLedger : (ledger? m o).getD Activation.State.initial =
          replay lim (if (ledger? m o).isSome then [.clock 0] else []) := by
        cases hit : m.state.windows[o]? with
        | none => simp [ledger?,hit,replay]
        | some w => rw [(opened.replay o w hit).1]; rfl
      change ledger? n o = if _ then some (replay lim (history o)) else none
      rw [effect.ledgers,seedLedger,action,Activation.Trace.append]
      simp only [Entry.contribution,found]
    · intro o future
      have absent : ledger? m o = none := by
        unfold ledger?
        cases hit : m.state.windows[o]? with
        | none => rfl
        | some w => exact (Nat.not_lt_of_ge (Nat.le_trans (opened.born o w hit) generation) future).elim
      have gone : n.state.windows[o]? = none := by
        cases hit : n.state.windows[o]? with
        | none => rfl
        | some w => exact (Nat.not_lt_of_ge (effect.born o w hit) future).elim
      rw [state] at gone
      have silent := (publication_history profile mode p b.1 b.2 bound o).2.1 gone
      change history o = []
      rw [action,absent,first_budget profile mode p opened]
      exact silent

end LeanGtk.Windows.History
