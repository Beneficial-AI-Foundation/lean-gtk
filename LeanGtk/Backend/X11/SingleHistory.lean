import LeanGtk.Backend.X11.Backend

/-! # Single-window X11 authorization history (review/PLAN.md §3c)

Include every successful turn's visible reports, regardless of whether
the turn was driven by transport data, a clock or a pump. The bridge
itself performs no application IO. Delayed execution by an external host
requires a separate check and the driver must obey the polling contract.
-/

namespace LeanGtk.X11.Backend

open LeanGtk.Backend Runtime.History

variable {σ μ ε ρ : Type} {lim : Limits}
  {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {cfg : Config μ lim}
  {s t : State σ μ ε ρ lim} {out : Output μ ε} {i : HostInput μ ρ}
  {reports : List (HostOutput μ ε)}

/-- The report stream of a real initialized prefix. Failed calls return
neither new reports nor a successor. Retaining the previous immutable
state even after an error allows the safety argument to cover retries.
This does not recommend continuing after a fatal protocol error. -/
inductive Calls (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) :
    State σ μ ε ρ lim → List (HostOutput μ ε) → Prop where
  | start {name data now s out : _} : Backend.start p cfg name data mode now = .ok (s,out) →
      Calls p cfg mode s out.outputs.toList
  | step {s reports i t out : _} : Calls p cfg mode s reports →
      Backend.step s i = .ok (t,out) → Calls p cfg mode t (reports ++ out.outputs.toList)
  | failed {s reports i e : _} : Calls p cfg mode s reports → Backend.step s i = .error e →
      Calls p cfg mode s reports

theorem Calls.consistent (calls : Calls p cfg mode s reports) : Consistent p mode cfg.host s reports := by
  induction calls with
  | start ok => exact start_consistent ok
  | step _ ok ih => exact ih.step ok
  | failed _ _ ih => exact ih

/-- No runtime can report during discovery. After launch every report
comes from the same initialized runtime in the selected mode, started with
the options of the host that the driver gave, with exact replay and command conservation including the remaining retry suffix. -/
theorem single_x11_history (calls : Calls p cfg mode s reports) :
    (s.runtime = none ∧ reports = []) ∨
    ∃ config rt last entries, config.host = cfg.host ∧ s.runtime = some rt ∧
      Run p config mode p.init.1 p.init.2 rt last entries ∧
      entries.map reported = reports ∧ Aligned rt (entries.flatMap Entry.actions) ∧
      entries.flatMap Entry.decided ++ last.retryCommands =
        p.init.2 ++ entries.flatMap (Entry.created mode p) := by
  rcases calls.consistent.history with empty | ⟨conf,rt,last,entries,given,stored,run,seen⟩
  · exact .inl empty
  exact .inr ⟨conf,rt,last,entries,given,stored,run,seen,run.aligned,run.ordered⟩

variable {front rest : List (HostOutput μ ε)} {report : HostOutput μ ε}

/-- Recover a particular occurrence, including duplicate reports and
internal budgets within the same external step. -/
theorem Calls.position (calls : Calls p cfg mode s (front ++ report :: rest)) :
    ∃ config : Runtime.Config μ lim, ∃ pre entry, Run p config mode p.init.1 p.init.2 entry.result entry.output
      (pre ++ [entry]) ∧ pre.map reported = front ∧ reported entry = report := by
  rcases calls.consistent.history with ⟨_,empty⟩ | ⟨conf,_,_,entries,_,_,run,seen⟩
  · simp at empty
  obtain ⟨pre,tail,split,earlier,later⟩ := List.map_eq_append_iff.mp seen
  obtain ⟨entry,post,cons,here,_⟩ := List.map_eq_cons_iff.mp later
  exact ⟨conf,pre,entry,run.prefix ⟨post,by rw [split,cons,List.append_assoc,List.singleton_append]⟩,
    earlier,here⟩

/-- Recover authorization from the exact outward receipt, keeping the
guarded payload and position among the initial and generated commands.
The deadline is checked at the producing budget.
Later budgets in the same turn could already have advanced the clock. -/
theorem single_x11_handoff (calls : Calls p cfg mode s (front ++ report :: rest))
    {before after : List (Commands.Receipt μ ε)} {r : Commands.Receipt μ ε}
    {token : UserActivation} {op : Privileged}
    (position : report.records = before ++ r :: after) (req : r.request = .privileged token op) :
    ∃ config : Runtime.Config μ lim, ∃ pre entry, Run p config mode p.init.1 p.init.2 entry.result entry.output
      (pre ++ [entry]) ∧ pre.map reported = front ∧ reported entry = report ∧
      entry.output.records = before ++ r :: after ∧
      r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
      p.init.2 ++ (pre ++ [entry]).flatMap (Entry.created mode p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token op ::
          ((Commands.commanded after).map Commands.Receipt.command ++ entry.output.retryCommands) ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ∃ time, ValidatedMint p (pre ++ [entry]) token time ∧ time ≤ entry.result.host.clock.now ∧
        entry.result.host.clock.now ≤ time + lim.activationWindow := by
  obtain ⟨conf,pre,entry,run,earlier,here⟩ := calls.position
  rw [← here,reported_records] at position
  obtain ⟨cmd,checked,_,live,mint⟩ := run.privileged (r := r) (by rw [position]; simp) req
  have order := run.receipt_position (pre := pre) (entry := entry) (post := []) rfl position req
  exact ⟨conf,pre,entry,run,earlier,here,position,cmd,checked,by simpa using order,live,mint⟩


/-- A qualifying event in a visible report issues a live token in that
very budget. A continuation or a startup cannot supply such an event. -/
theorem single_x11_native (calls : Calls p cfg mode s (front ++ report :: rest))
    {before after : List Event} {event : Event}
    (pos : report.events = before ++ event :: after) (g : Activation.genuine event = true) :
    ∃ config : Runtime.Config μ lim, ∃ pre entry raw token,
      Run p config mode p.init.1 p.init.2 entry.result entry.output (pre ++ [entry]) ∧
      pre.map reported = front ∧ reported entry = report ∧ entry.input = .native raw ∧
      entry.prior.host.route.activation.issued ≤ token.serial ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ValidatedMint p (pre ++ [entry]) token entry.prior.host.clock.now := by
  obtain ⟨conf,pre,entry,run,earlier,here⟩ := calls.position
  rw [← here] at pos
  change entry.output.events = _ at pos
  have actual := run.actual (entry := entry) (by simp)
  unfold Entry.Actual at actual
  have eq := step_actions mode p entry.prior entry.input entry.commands
  rw [actual] at eq
  have events := eq.2.1.symm.trans pos
  have native : ∃ raw, entry.input = .native raw := by
    cases h : entry.input <;> rw [h] at events <;> first
      | exact ⟨_,rfl⟩
      | simp [inputEvents] at events
  obtain ⟨raw,native⟩ := native
  refine ⟨conf,pre,entry,raw,?_⟩
  suffices witness : ∃ token, entry.prior.host.route.activation.issued ≤ token.serial ∧
      entry.result.host.route.activation.accepts lim token = true ∧
      ValidatedMint p (pre ++ [entry]) token entry.prior.host.clock.now by
    obtain ⟨token,w⟩ := witness
    exact ⟨token,run,earlier,here,native,w⟩
  generalize entry.result = final at run
  generalize entry.output = last at run
  generalize h : pre ++ [entry] = entries at run
  cases run with
  | start =>
    obtain ⟨_,rfl⟩ := List.append_singleton_inj.mp (show pre ++ [entry] = [] ++ [_] from h)
    contradiction
  | @step state last prior i _ _ parent allowed ok =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp h
    change i = _ at native
    subst i
    rcases allowed with idle | more
    · exact (parent.native idle raw ok pos g).2
    · rcases continuation_cases _ _ _ more with ⟨_,bad⟩ | ⟨_,bad,_⟩ <;> contradiction

end LeanGtk.X11.Backend
