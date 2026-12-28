import LeanGtk.App.HistoryReplay

/-! # Global counters and lifetime bounds (Plan.md §4.11 C-1, review/PLAN.md §3b)

Each serviced input reserves the shared serial before any validated event.
Even a trace for a generation that later disappears must be bounded by the
application allocator. This argument does not assume ledger replay.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}
  {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m n : Machine σ μ ε ρ lim}

/-- A live survivor cannot lose storage, even in the declaration-error
fallback. The exact slot required by reconciliation is still selected. -/
theorem publication_retained (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (out : Output μ ε) (o : Owner)
    (old : (ledger? m o).isSome) (live : (publication profile mode p m out).1.state.roster.live o) :
    (ledger? (publication profile mode p m out).1 o).isSome := by
  have result := (publication_map profile mode p m out).2
  split at result
  · rw [result]; exact old
  obtain ⟨roster,a,windows⟩ := result
  rw [roster] at live
  have selected := decide_owners p m
  obtain ⟨ws,changes,eq⟩ := selected.source
  rw [eq] at live
  obtain ⟨slot,mem,key⟩ := advance_live_slot _ _ _ _ live
  rw [← eq] at mem
  obtain ⟨w,stored⟩ := Option.isSome_iff_exists.mp (show (m.state.windows[o]?).isSome from by
    simpa [ledger?] using old)
  obtain ⟨x,inSlots,owner⟩ := List.mem_map.mp
    (selected.retained slot mem w (by rw [key]; exact stored))
  unfold ledger?
  rw [windows,posted_lookup]
  split
  · rfl
  · rename_i none
    exact (List.find?_eq_none.mp none x (List.mem_reverse.mpr inSlots)
      (beq_iff_eq.mpr ((congrArg Slot.owner owner).trans key))).elim

private theorem issued_fold (lim : Limits) (xs : List Action) (a b : Activation.State)
    (h : a.issued ≤ b.issued) :
    (xs.foldl (Activation.Trace.advance lim) a).issued ≤
      (xs.foldl (Activation.Trace.advance lim) b).issued := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    cases x with
    | clock => exact h
    | reserve => exact Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _),Nat.le_max_right _ _⟩
    | input e =>
      cases g : Activation.genuine e <;>
        simp [Activation.Trace.advance,Activation.State.observe,g,h]
      exact Nat.succ_le_succ h

private theorem sample_serial (lim : Limits) (xs : List Instant) (s : Activation.State) :
    ((xs.map Action.clock).foldl (Activation.Trace.advance lim) s).issued = s.issued := by
  induction xs generalizing s with
  | nil => rfl
  | cons t rest ih => exact ih (s.tick lim t)

/-- A serviced lifetime cannot overshoot the allocator even if the replay
begins below the incoming window's serial, or if no stored ledger survives.
Idle addresses make no reservation at all. -/
theorem budget_ceiling (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (s : Activation.State)
    (bound : s.issued ≤ m.state.serial) :
    let c := budget profile mode p m
    ((c.actions o).foldl (Activation.Trace.advance lim) s).issued ≤ c.serial := by
  have stagedBound : ((stageActions m o).foldl (Activation.Trace.advance lim) s).issued ≤
      (staged profile mode p m).1.state.serial := by
    have mono := Nat.le_trans bound (stage_ledgers profile mode p m).1
    have actual := (stage_actions profile mode p m).2.2
    unfold stageActions
    cases turn : m.turn? with
    | none => exact mono
    | some x =>
      obtain ⟨owner,input,w⟩ := x
      rw [turn] at actual
      obtain ⟨updated,_,serial,_,_,ledger⟩ := actual
      dsimp only
      split
      · rw [serial,ledger]
        apply issued_fold lim (inputActions (m.single w) input)
        exact Nat.max_le.mpr ⟨Nat.le_trans bound (Nat.le_max_right _ _),Nat.le_max_right _ _⟩
      · exact mono
  simp only [budget]
  split
  · exact stagedBound
  · dsimp only
    let t := staged profile mode p m
    obtain ⟨samples,_,eq⟩ := publication_clocks mode p (flushCommands profile t.1 t.2).1 o
    rw [List.foldl_append,eq,sample_serial]
    exact stagedBound

private theorem no_departure (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (born : Born m.state) (o : Owner) (absent : ledger? m o = none) :
    let next := (publication profile mode p m a).1
    (next.state.roster.live o = false → ledger? next o = none) ∧
    (ledger? next o = none → publicationActions mode p m o = []) := by
  intro next
  obtain ⟨_,silent,source⟩ := publication_history profile mode p m a born o
  simp only [ledger?,Option.map_eq_none_iff] at absent ⊢
  refine ⟨?_,silent⟩
  intro dead
  cases hit : next.state.windows[o]? with
  | none => rfl
  | some w =>
    rcases source w hit with ⟨eq,_⟩ | ⟨roster,posted⟩
    · rw [← eq] at absent; rw [absent] at hit; contradiction
    · rw [roster] at dead
      obtain ⟨_,stored,_⟩ := posted.departure dead
      obtain ⟨old,was,_⟩ := departure_ledger _ _ _ stored
      rw [absent] at was; contradiction

/-- One step of allocator accounting. Retirements can erase storage, but
a surviving generation keeps its ledger and a dead one cannot be reused. -/
structure Growth (m n : Machine σ μ ε ρ lim) (c : Contribution) : Prop extends BudgetEffect m n c where
  generation : m.state.roster.generation ≤ n.state.roster.generation
  retained : ∀ o, (ledger? m o).isSome → n.state.roster.live o → (ledger? n o).isSome
  missing : ∀ o, ledger? m o = none →
    (n.state.roster.live o = false → ledger? n o = none) ∧
    (ledger? n o = none → c.actions o = [])
  ceiling : ∀ o (s : Activation.State), s.issued ≤ m.state.serial →
    ((c.actions o).foldl (Activation.Trace.advance lim) s).issued ≤ n.state.serial

/-- The busy path skips publication altogether. On the settled path the
two command drains leave the generation and storage observations intact. -/
theorem resume_growth (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) :
    Growth m (proceed profile p m mode).1 (budget profile mode p m) := by
  have effect := resume_effect profile mode p m born
  refine { toBudgetEffect := effect
           ceiling := fun o s h => Nat.le_trans (budget_ceiling profile mode p m o s h)
             (Nat.le_of_eq effect.serial.symm)
           generation := ?_
           retained := ?_
           missing := ?_ }
  all_goals
    let part := staged profile mode p m
    have roster : part.1.state.roster = m.state.roster := (stage_actions profile mode p m).1
    have stored (o : Owner) : (ledger? part.1 o).isSome = (ledger? m o).isSome := by
      simp [part,(stage_ledgers profile mode p m).2]
    have state := (proceed_state profile p m mode).state
    change (proceed profile p m mode).1.state = (beforeOutput profile mode p part).1.state at state
    simp only [beforeOutput] at state
    let b := flushCommands profile part.1 part.2
    have ran := issue_history profile part.1 part.2
    have same : b.1.state.roster = m.state.roster := ran.roster.trans roster
  · split at state
    · rw [state,roster]; exact Nat.le_refl _
    rw [state,← same]
    rcases (publication_owners profile mode p b.1 b.2).2.2 with quiet | installed
    · rw [quiet]; exact Nat.le_refl _
    · rw [installed,(decide_owners p b.1).generation]
      exact Nat.le_succ _
  · intro o old live
    rw [← stored] at old
    unfold ledger?
    rw [state] at live ⊢
    split
    · exact old
    · apply publication_retained profile mode p b.1 b.2 o
      · rw [show ledger? b.1 o = _ from ran.ledgers o]; exact old
      · split at live
        · contradiction
        · exact live

  · intro o absent
    have mid : ledger? part.1 o = none := by
      rw [show ledger? part.1 o = _ from (stage_ledgers profile mode p m).2 o,absent]; rfl
    have missing : ledger? b.1 o = none := (ran.ledgers o).trans mid
    have still : Born b.1.state := born.transfer same fun q miss => by
      rw [show ledger? b.1 q = _ from ran.ledgers q,
        show ledger? part.1 q = _ from (stage_ledgers profile mode p m).2 q,miss]; rfl
    have noTurn := stage_missing m o absent
    unfold ledger?
    rw [state]
    simp only [budget]
    split
    · exact ⟨fun _ => mid,fun _ => noTurn⟩
    · simp only [noTurn,List.nil_append]
      exact no_departure profile mode p b.1 b.2 still o missing

/-- A successful input admission changes neither the allocator nor the
stored addresses, then runs exactly the selected continuation. -/
theorem step_growth (cfg : Runtime.Config μ lim) (serialize : Bool) (born : Born m.state)
    {i : Input μ ρ} {out : Output μ ε}
    (ok : advance profile p m i mode = .ok (n,out)) :
    Growth m n (Entry.contribution profile mode p cfg serialize ⟨some m,.step i out,n⟩) := by
  obtain ⟨_,t,_,_,accepted,turn,_⟩ := advance_accepted ok
  obtain ⟨serial,roster,ledgers,_⟩ := admit_history accepted
  have mid : Born t.state := born.transfer roster fun q miss => (ledgers q).trans miss
  have after := resume_growth profile mode p t mid
  rw [turn] at after
  refine { toBudgetEffect := (step_entry cfg serialize born ok).1
           generation := by rw [← roster]; exact after.generation
           retained := fun o h => after.retained o (by rw [ledgers]; exact h)
           missing := ?_
           ceiling := ?_ }
  · intro o h
    simp only [Entry.contribution,accepted]
    exact after.missing o ((ledgers o).trans h)
  · intro o s h
    simp only [Entry.contribution,accepted]
    exact after.ceiling o s (by rw [serial]; exact h)

/-- Silent host calls and rejected attempts leave no replay suffix. -/
theorem silent_growth (born : Born m.state) (serial : n.state.serial = m.state.serial)
    (clock : n.state.global.clock = m.state.global.clock) (roster : n.state.roster = m.state.roster)
    (ledgers : ∀ o, ledger? n o = ledger? m o) : Growth m n (silentContribution m) := by
  have time := congrArg Scheduler.Clock.now clock
  refine {
    born := born.transfer roster fun o h => (ledgers o).trans h
    serial := serial
    time := time
    serialMono := Nat.le_of_eq serial.symm
    timeMono := Nat.le_of_eq time.symm
    generation := Nat.le_of_eq (congrArg WindowRoster.State.generation roster.symm)
    retired := fun o dead old => by rw [roster]; exact ⟨dead,old⟩
    retained := fun o h _ => by rw [ledgers]; exact h
    missing := fun o h => ⟨fun _ => (ledgers o).trans h,fun _ => rfl⟩
    ceiling := fun _ _ h => Nat.le_trans h (Nat.le_of_eq serial.symm)
    ledgers := ?_ }
  intro o
  rw [ledgers]
  simp only [silentContribution,List.foldl_nil]
  exact (show ∀ x : Option Activation.State, x = if x.isSome then
    some (x.getD Activation.State.initial) else none from by intro x; cases x <;> rfl) _

/-- The allocator, scheduler and generation advance together. A retired
owner stays dead after every later transition, including a reopen. -/
structure Progress (m n : Machine σ μ ε ρ lim) : Prop where
  serial : m.state.serial ≤ n.state.serial
  time : m.state.global.clock.now ≤ n.state.global.clock.now
  generation : m.state.roster.generation ≤ n.state.roster.generation
  retired : ∀ o : Owner, m.state.roster.live o = false → o.birth ≤ m.state.roster.generation →
    n.state.roster.live o = false ∧ o.birth ≤ n.state.roster.generation

  absent : ∀ o : Owner, o.birth ≤ m.state.roster.generation → m.state.roster.live o = false →
    ledger? m o = none → ledger? n o = none
  retained : ∀ o, (ledger? m o).isSome → n.state.roster.live o → (ledger? n o).isSome
  lifetime : ∀ o a b, ledger? m o = some a → ledger? n o = some b →
    a.now ≤ b.now ∧ a.issued ≤ b.issued

private theorem Progress.refl (m : Machine σ μ ε ρ lim) : Progress m m := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ dead old => ⟨dead,old⟩,
    fun _ _ _ h => h,fun _ h _ => h,?_⟩
  intro o a b left right
  cases Option.some.inj (left.symm.trans right)
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

private theorem Progress.trans {t : Machine σ μ ε ρ lim} (a : Progress m n) (b : Progress n t)
    (born : Born m.state) : Progress m t := by
  have middle (o : Owner) (stored : (ledger? m o).isSome) (last : (ledger? t o).isSome) :
      (ledger? n o).isSome := by
    cases mid : ledger? n o with
    | some => rfl
    | none =>
      have dead : n.state.roster.live o = false := by
        cases live : n.state.roster.live o with
        | false => rfl
        | true => have h := a.retained o stored live; simp [mid] at h
      obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (show (m.state.windows[o]?).isSome from by
        simpa [ledger?] using stored)
      have gone := b.absent o (Nat.le_trans (born o w hit) a.generation) dead mid
      simp [gone] at last
  refine ⟨Nat.le_trans a.serial b.serial,Nat.le_trans a.time b.time,
    Nat.le_trans a.generation b.generation,?_,?_,?_,?_⟩
  · intro o dead old
    obtain ⟨gone,bound⟩ := a.retired o dead old
    exact b.retired o gone bound
  · intro o old dead miss
    exact b.absent o (Nat.le_trans old a.generation) (a.retired o dead old).1 (a.absent o old dead miss)
  · intro o stored live
    by_cases kept : n.state.roster.live o = true
    · exact b.retained o (a.retained o stored kept) live
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (show (m.state.windows[o]?).isSome from by
      simpa [ledger?] using stored)
    have := (b.retired o (by simp [kept]) (Nat.le_trans (born o w hit) a.generation)).1
    rw [this] at live; contradiction
  · intro o x z left right
    obtain ⟨y,mid⟩ := Option.isSome_iff_exists.mp (middle o (by simp [left]) (by simp [right]))
    have h := a.lifetime o x y left mid
    have k := b.lifetime o y z mid right
    exact ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2 k.2⟩

/-- The serial bounds cover the entire trace, even when storage no longer
contains the address. The chronology compares every earlier result with
every later one, not just adjacent calls. -/
structure Fresh (m : Machine σ μ ε ρ lim) (entries : List (Entry σ μ ε ρ lim))
    (history : Owner → List Action) : Prop where
  born : Born m.state
  stored : ∀ o s, ledger? m o = some s → s.issued ≤ m.state.serial
  replayed : ∀ o, (replay lim (history o)).issued ≤ m.state.serial
  bounded : ∀ e ∈ entries, Born e.result.state
  ordered : entries.Pairwise (fun a b => Progress a.result b.result)
  prior : ∀ e ∈ entries, Progress e.result m

variable {entries : List (Entry σ μ ε ρ lim)}

/-- Inductive step for the serial bounds with no hypothesis equating a
trace to a ledger. The two bounds are advanced independently. -/
theorem Fresh.step {e : Entry σ μ ε ρ lim}
    (prior : Fresh m entries (traceActions profile mode p cfg serialize entries))
    (step : Growth m e.result (e.contribution profile mode p cfg serialize)) :
    Fresh e.result (entries ++ [e]) (traceActions profile mode p cfg serialize (entries ++ [e])) := by
  have now : Progress m e.result := ⟨step.serialMono,step.timeMono,step.generation,step.retired,
    fun o old dead miss => (step.missing o miss).1 (step.retired o dead old).1,
    step.retained,fun _ _ _ h k => step.toBudgetEffect.progress h k⟩
  have all (earlier) (mem : earlier ∈ entries) := (prior.prior _ mem).trans now (prior.bounded _ mem)
  refine ⟨step.born,?_,?_,List.forall_mem_append.mpr ⟨prior.bounded,by simpa using step.born⟩,?_,
    List.forall_mem_append.mpr ⟨all,by simp [Progress.refl]⟩⟩
  · intro o s hit
    rw [step.ledgers] at hit
    split at hit <;> try contradiction
    cases hit
    apply step.ceiling
    cases old : ledger? m o with
    | none => exact Nat.zero_le _
    | some before => exact prior.stored o _ old
  · intro o
    have eq : traceActions profile mode p cfg serialize (entries ++ [e]) o =
        traceActions profile mode p cfg serialize entries o ++
          (e.contribution profile mode p cfg serialize).actions o := by
      rw [traceActions,List.flatMap_append,List.flatMap_singleton]; rfl
    rw [eq,Activation.Trace.append]
    exact step.ceiling o _ (prior.replayed o)
  · rw [List.pairwise_append]
    exact ⟨prior.ordered,by simp,fun earlier mem b h => by
      cases List.mem_singleton.mp h; exact all earlier mem⟩

/-- Explicit evidence for every constructor of real initialized histories,
including a failed input attempt and every host-only state change. -/
theorem Run.fresh (run : Run profile p cfg mode serialize m entries) :
    Fresh m entries (traceActions profile mode p cfg serialize entries) := by
  induction run with
  | start ok =>
    have start := windows_initial_history ok
    refine ⟨start.born,?_,?_,by simpa using start.born,by simp,by simp [Progress.refl]⟩
    · intro o s hit
      rw [start.ledger,start.empty] at hit
      split at hit <;> try contradiction
      cases hit
      exact Nat.zero_le _
    · intro o
      rw [start.empty]
      exact Nat.zero_le _
  | @step m _ i next out _ ok ih =>
    exact ih.step (e := ⟨some m,.step i out,next⟩) (step_growth cfg serialize ih.born ok)
  | @resume m _ next out _ ok ih =>
    have step := resume_growth profile mode p _ ih.born
    rw [ok] at step
    exact ih.step (e := ⟨some m,.resume out,next⟩) step
  | @host m _ change next _ ok ih =>
    obtain ⟨serial,clock,roster,ledgers⟩ := ok.keeps
    exact ih.step (e := ⟨some m,.host change,next⟩) (silent_growth ih.born serial clock roster ledgers)
  | @rejected m _ failure _ _ ih =>
    exact ih.step (e := ⟨some m,.rejected failure,m⟩) (silent_growth ih.born rfl rfl rfl fun _ => rfl)

/-- No historical mint, including an expired one from a retired address,
can use the next global serial. -/
theorem Run.minted_below (run : Run profile p cfg mode serialize m entries)
    {o : Owner} {token : UserActivation} {t : Instant}
    (mint : Mint lim (traceActions profile mode p cfg serialize entries o) token t) :
    token.serial < m.state.serial := Nat.lt_of_lt_of_le mint.bounds.1 (run.fresh.replayed o)

end LeanGtk.Windows.History
