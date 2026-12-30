import LeanGtk.App.HistoryFresh

/-! # Ledger replay for initialized window histories (Plan.md §4.11 C-1, review/PLAN.md §3b)

Each full key and birth generation has its own action stream. Storage is
allowed to outlive the right to receive input. When storage is released,
the action stream still describes the old ledger and its issuances. The
induction below distinguishes such a dead address from one yet to open.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}
  {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m n : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {o : Owner}
  {s : Activation.State} {token : UserActivation} {time : Instant}
  {c : Entry σ μ ε ρ lim → Contribution}

private structure Aligned (m : Machine σ μ ε ρ lim) (history : Owner → List Action) : Prop where
  stored : ∀ o s, ledger? m o = some s → s = replay lim (history o)
  absent : ∀ o, ledger? m o = none → replay lim (history o) = Activation.State.initial ∨
    (m.state.roster.live o = false ∧ o.birth ≤ m.state.roster.generation)

private theorem Aligned.next {history : Owner → List Action} {c : Contribution}
    (prior : Aligned m history) (born : Born m.state) (step : Growth m n c) :
    Aligned n (fun o => history o ++ c.actions o) := by
  constructor
  · intro owner now hit
    have prev : (ledger? m owner).getD Activation.State.initial = replay lim (history owner) := by
      cases old : ledger? m owner with
      | some w => exact prior.stored owner w old
      | none =>
        rcases prior.absent owner old with empty | ⟨dead,bound⟩
        · exact empty.symm
        have gone := (step.missing owner old).1 (step.retired owner dead bound).1
        rw [gone] at hit
        contradiction
    rw [step.ledgers,prev] at hit
    split at hit <;> try contradiction
    rw [Activation.Trace.append]
    exact (Option.some.inj hit).symm
  · intro owner gone
    cases old : ledger? m owner with
    | none =>
      rw [(step.missing owner old).2 gone,List.append_nil]
      rcases prior.absent owner old with empty | ⟨dead,bound⟩
      · exact .inl empty
      · exact .inr (step.retired owner dead bound)
    | some w =>
      obtain ⟨window,stored,_⟩ := Option.map_eq_some_iff.mp old
      refine .inr ⟨?_,Nat.le_trans (born owner window stored) step.generation⟩
      cases live : n.state.roster.live owner with
      | false => rfl
      | true =>
        have kept := step.retained owner (by simp [old]) live
        simp [gone] at kept

private theorem aligned (run : Calls c m entries) : Aligned m (traceBy c entries) := by
  induction run with
  | @start e init =>
    have one (o : Owner) : traceBy c [e] o = (c e).actions o := List.flatMap_singleton ..
    refine ⟨?_,fun owner _ => .inl (one owner ▸ init.empty owner)⟩
    intro owner state hit
    rw [init.ledger] at hit
    split at hit <;> try contradiction
    rw [one]
    exact (Option.some.inj hit).symm
  | @call m entries e prior sound ih =>
    have eq : traceBy c (entries ++ [e]) = fun o => traceBy c entries o ++ (c e).actions o := by
      funext owner
      rw [traceBy,List.flatMap_append,List.flatMap_singleton]; rfl
    rw [eq]
    exact ih.next prior.fresh.born sound.growth
  | quiet _ same ih =>
    have ledgers := same.ledgers
    refine ⟨fun o s hit => ih.stored o s ((ledgers o).symm.trans hit),fun o gone => ?_⟩
    rw [same.roster]
    exact ih.absent o ((ledgers o).symm.trans gone)

/-- `Run.ledger_eq` for every launch. -/
theorem Calls.ledger_eq (run : Calls c m entries) (stored : ledger? m o = some s) :
    s = replay lim (traceBy c entries o) := (aligned run).stored o s stored

/-- `Run.absent_ledger` for every launch. -/
theorem Calls.absent_ledger (run : Calls c m entries) (missing : ledger? m o = none) :
    replay lim (traceBy c entries o) = Activation.State.initial ∨
      (m.state.roster.live o = false ∧ o.birth ≤ m.state.roster.generation) :=
  (aligned run).absent o missing

/-- At every reachable prefix, even a retained departure has the exact
ledger obtained by replaying the actions for that full address. -/
theorem Run.ledger_eq (run : Run profile p cfg mode serialize m entries)
    (stored : ledger? m o = some s) :
    s = replay lim (traceActions profile mode p cfg serialize entries o) :=
  run.calls.ledger_eq stored

/-- An absent address with nonempty authority history is already retired.
It cannot become eligible again by reopening the same key. -/
theorem Run.absent_ledger (run : Run profile p cfg mode serialize m entries)
    (missing : ledger? m o = none) :
    replay lim (traceActions profile mode p cfg serialize entries o) = Activation.State.initial ∨
      (m.state.roster.live o = false ∧ o.birth ≤ m.state.roster.generation) :=
  run.calls.absent_ledger missing

/-- A ledger check succeeds precisely during the inclusive validity
interval of a mint in that lifetime. Eligibility for routing and the
application profile are additional checks. -/
theorem Run.accepts_iff_mint (run : Run profile p cfg mode serialize m entries)
    (stored : ledger? m o = some s) (token : UserActivation) :
    s.accepts lim token = true ↔
      ∃ t, Mint lim (traceActions profile mode p cfg serialize entries o) token t ∧
        t ≤ s.now ∧ s.now ≤ t + lim.activationWindow := by
  rw [run.ledger_eq stored]
  exact Activation.Trace.accepts_iff_mint _ _ _

/-- An actual report and its validator input. The step adapter checks
the addressed lifetime. For a resumed budget use the original queued
head and stored stream, without assuming all pending owners are live. -/
def ValidatedInput (entry : Entry σ μ ε ρ lim) (owner : Owner) (event : Event) : Prop :=
  ∃ prior raw w out, entry.prior = some prior ∧ entry.report? = some out ∧
    prior.state.windows[owner]? = some w ∧
    ((entry.stage = .step (.native owner raw) out ∧ prior.state.roster.live owner = true) ∨
     (entry.stage = .resume out ∧ prior.turn? = some (owner,.native raw,w))) ∧
    out.events = (Validator.run lim w.host.route.stream [raw]).events.map (owner,·) ∧
    event ∈ (Validator.run lim w.host.route.stream [raw]).events

/-- A reported batch is a validator input for each of its events. -/
theorem Reported.validated {entry : Entry σ μ ε ρ lim} {actions : List Action} {event : Event}
    (h : Reported entry o actions) (inside : Action.input event ∈ actions) : ValidatedInput entry o event := by
  obtain ⟨prior,raw,w,out,source,stored,report,address,batch,events⟩ := h
  exact ⟨prior,raw,w,out,source,report,stored,address,events,
    batch ▸ List.mem_filterMap.mpr ⟨_,inside,rfl⟩⟩

/-- Startup contains only time samples. Host-only and failed attempts
contain no input actions. All other inputs have an actual validator batch. -/
theorem Run.entry_validated (run : Run profile p cfg mode serialize m entries)
    {entry : Entry σ μ ε ρ lim} (member : entry ∈ entries) {event : Event}
    (inside : Action.input event ∈ (entry.contribution profile mode p cfg serialize).actions o) :
    ValidatedInput entry o event := (run.calls.reported member inside).validated inside

/-- `ValidatedMint` for the contributions `c` of any launch. -/
def ValidatedMintBy (c : Entry σ μ ε ρ lim → Contribution) (entries : List (Entry σ μ ε ρ lim))
    (o : Owner) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre entry post left event right, entries = pre ++ entry :: post ∧
    (c entry).actions o = left ++ .input event :: right ∧
    ValidatedInput entry o event ∧ Activation.genuine event = true ∧
    let before := replay lim (traceBy c pre o ++ left)
    (before.observe event).2 = some token ∧ before.now = time

/-- An issuance at one specific action of one specific reported budget.
The prefix used to obtain the token includes all older budgets for this
generation and the earlier actions in the issuing budget. The event is a
modeled gesture, not evidence of physical origin or action-specific consent. -/
def ValidatedMint (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre entry post left event right, entries = pre ++ entry :: post ∧
    (entry.contribution profile mode p cfg serialize).actions o = left ++ .input event :: right ∧
    ValidatedInput entry o event ∧ Activation.genuine event = true ∧
    let before := replay lim (traceActions profile mode p cfg serialize pre o ++ left)
    (before.observe event).2 = some token ∧ before.now = time

/-- Each abstract mint of a reachable prefix comes from a real budget
at the corresponding action position, even after the owner retires. -/
theorem Calls.mint_validated (run : Calls c m entries)
    (mint : Mint lim (traceBy c entries o) token time) :
    ValidatedMintBy c entries o token time := by
  obtain ⟨left,event,right,whole,genuine,hit,stamp⟩ := mint
  obtain ⟨pre,entry,post,front,back,split,localEq,before,_⟩ :=
    split_occurrence (fun e : Entry σ μ ε ρ lim => (c e).actions o)
      entries left right (.input event) whole
  have inside : Action.input event ∈ (c entry).actions o := by rw [localEq]; simp
  have valid : ValidatedInput entry o event := (run.reported (by rw [split]; simp) inside).validated inside
  rw [before] at hit stamp
  exact ⟨pre,entry,post,front,event,back,split,localEq,valid,genuine,hit,stamp⟩

/-- A validated issuance is a mint in exactly that generation's replay. -/
theorem ValidatedMintBy.mint
    (h : ValidatedMintBy c entries o token time) :
    Mint lim (traceBy c entries o) token time := by
  obtain ⟨pre,entry,post,left,event,right,rfl,localEq,_,genuine,hit,stamp⟩ := h
  refine ⟨traceBy c pre o ++ left,event,
    right ++ traceBy c post o,?_,genuine,hit,stamp⟩
  simp only [traceBy,List.flatMap_append,List.flatMap_cons,localEq,List.append_assoc,
    List.cons_append]

/-- Necessary and sufficient provenance for a successful stored ledger
check, with the inclusive deadline measured on that ledger's clock. -/
theorem Calls.accepts_iff_validated (run : Calls c m entries)
    (stored : ledger? m o = some s) (token : UserActivation) :
    s.accepts lim token = true ↔
      ∃ t, ValidatedMintBy c entries o token t ∧
        t ≤ s.now ∧ s.now ≤ t + lim.activationWindow := by
  rw [run.ledger_eq stored,Activation.Trace.accepts_iff_mint]
  exact ⟨fun ⟨t,h,bounds⟩ => ⟨t,run.mint_validated h,bounds⟩,
    fun ⟨t,h,bounds⟩ => ⟨t,h.mint,bounds⟩⟩

/-- `Calls.mint_validated` for an ordinary and a class-only application. -/
theorem Run.mint_validated (run : Run profile p cfg mode serialize m entries)
    (mint : Mint lim (traceActions profile mode p cfg serialize entries o) token time) :
    ValidatedMint profile mode p cfg serialize entries o token time := run.calls.mint_validated mint

/-- A validated issuance is a mint in exactly that generation's replay. -/
theorem ValidatedMint.mint
    (h : ValidatedMint profile mode p cfg serialize entries o token time) :
    Mint lim (traceActions profile mode p cfg serialize entries o) token time :=
  ValidatedMintBy.mint (c := Entry.contribution profile mode p cfg serialize) h

/-- `Calls.accepts_iff_validated` for an ordinary and a class-only application. -/
theorem Run.accepts_iff_validated (run : Run profile p cfg mode serialize m entries)
    (stored : ledger? m o = some s) (token : UserActivation) :
    s.accepts lim token = true ↔
      ∃ t, ValidatedMint profile mode p cfg serialize entries o token t ∧
        t ≤ s.now ∧ s.now ≤ t + lim.activationWindow := run.calls.accepts_iff_validated stored token

/-- Read the production activation field directly. No live-roster premise
is needed for this stronger statement covering shutdown callbacks. -/
theorem Run.stored_activation (run : Run profile p cfg mode serialize m entries)
    {w : WindowState μ lim} (stored : m.state.windows[o]? = some w) :
    w.host.route.activation = replay lim (traceActions profile mode p cfg serialize entries o) :=
  run.ledger_eq (by rw [ledger?,stored]; rfl)

/-- An actual mint remains usable at the exact deadline. Once the local
clock passes that deadline, a later gesture cannot revive this token. -/
theorem Run.valid_until (run : Run profile p cfg mode serialize m entries)
    {w : WindowState μ lim} (stored : m.state.windows[o]? = some w)
    (mint : ValidatedMint profile mode p cfg serialize entries o token time) :
    w.host.route.activation.accepts lim token = true ↔
      w.host.route.activation.now ≤ time + lim.activationWindow := by
  rw [run.stored_activation stored]
  exact mint.mint.accepts_iff

end LeanGtk.Windows.History
