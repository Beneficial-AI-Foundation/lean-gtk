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
theorem portion_ceiling (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    {part : Machine σ μ ε ρ lim × Output μ ε} (h : Restricted.Scoped.Staged p m part)
    (o : Owner) (s : Activation.State) (bound : s.issued ≤ m.state.serial) :
    let c := budgetFrom profile mode p m part
    ((c.actions o).foldl (Activation.Trace.advance lim) s).issued ≤ c.serial := by
  have stagedBound : ((stageActions m o).foldl (Activation.Trace.advance lim) s).issued ≤
      part.1.state.serial := by
    have mono := Nat.le_trans bound (portion_ledgers h).1
    unfold stageActions
    cases turn : m.turn? with
    | none => exact mono
    | some x =>
      obtain ⟨owner,input,w⟩ := x
      obtain ⟨updated,_,serial,_,ledger⟩ := h.turn _ _ _ turn
      rw [drain_actions] at ledger
      dsimp only
      split
      · rw [serial,ledger]
        apply issued_fold lim (inputActions (m.single w) input)
        exact Nat.max_le.mpr ⟨Nat.le_trans bound (Nat.le_max_right _ _),Nat.le_max_right _ _⟩
      · exact mono
  simp only [budgetFrom]
  split
  · exact stagedBound
  · dsimp only
    let t := part
    obtain ⟨samples,_,eq⟩ := publication_clocks mode p (flushCommands profile t.1 t.2).1 o
    rw [List.foldl_append,eq,sample_serial]
    exact stagedBound

/-- `portion_ceiling` for the ordinary and the class-only budget. -/
theorem budget_ceiling (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) (s : Activation.State)
    (bound : s.issued ≤ m.state.serial) :
    let c := budget profile mode p m
    ((c.actions o).foldl (Activation.Trace.advance lim) s).issued ≤ c.serial := by
  exact portion_ceiling profile mode (staged_portion profile mode p m) o s bound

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
theorem portion_growth (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    {part : Machine σ μ ε ρ lim × Output μ ε} (staged : Restricted.Scoped.Staged p m part)
    (born : Born m.state) :
    Growth m (afterStage profile mode p part).1 (budgetFrom profile mode p m part) := by
  have effect := portion_effect profile mode staged born
  refine { toBudgetEffect := effect
           ceiling := fun o s h => Nat.le_trans (portion_ceiling profile mode staged o s h)
             (Nat.le_of_eq effect.serial.symm)
           generation := ?_
           retained := ?_
           missing := ?_ }
  all_goals
    have roster : part.1.state.roster = m.state.roster := staged.roster
    have stored (o : Owner) : (ledger? part.1 o).isSome = (ledger? m o).isSome := by
      simp [(portion_ledgers staged).2]
    have state := (output_history profile mode p part).state
    change (afterStage profile mode p part).1.state = (beforeOutput profile mode p part).1.state at state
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
      rw [show ledger? part.1 o = _ from (portion_ledgers staged).2 o,absent]; rfl
    have missing : ledger? b.1 o = none := (ran.ledgers o).trans mid
    have still : Born b.1.state := born.transfer same fun q miss => by
      rw [show ledger? b.1 q = _ from ran.ledgers q,
        show ledger? part.1 q = _ from (portion_ledgers staged).2 q,miss]; rfl
    have noTurn := stage_missing m o absent
    unfold ledger?
    rw [state]
    simp only [budgetFrom]
    split
    · exact ⟨fun _ => mid,fun _ => noTurn⟩
    · simp only [noTurn,List.nil_append]
      exact no_departure profile mode p b.1 b.2 still o missing

/-- `portion_growth` for the ordinary and the class-only budget. -/
theorem resume_growth (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) :
    Growth m (proceed profile p m mode).1 (budget profile mode p m) := by
  rw [proceed_eq]
  exact portion_growth profile mode (staged_portion profile mode p m) born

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

/-- The actions of one lifetime, when `c` says what each call contributes. `traceActions` is this for
the contributions of an ordinary and of a class-only application. -/
def traceBy (c : Entry σ μ ε ρ lim → Contribution) (entries : List (Entry σ μ ε ρ lim)) (o : Owner) :
    List Action := entries.flatMap fun e => (c e).actions o

/-- Inductive step for the serial bounds with no hypothesis equating a
trace to a ledger. The two bounds are advanced independently. -/
theorem Fresh.stepBy {c : Entry σ μ ε ρ lim → Contribution} {e : Entry σ μ ε ρ lim}
    (prior : Fresh m entries (traceBy c entries)) (step : Growth m e.result (c e)) :
    Fresh e.result (entries ++ [e]) (traceBy c (entries ++ [e])) := by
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
    have eq : traceBy c (entries ++ [e]) o =
        traceBy c entries o ++
          (c e).actions o := by
      rw [traceBy,List.flatMap_append,List.flatMap_singleton]; rfl
    rw [eq,Activation.Trace.append]
    exact step.ceiling o _ (prior.replayed o)
  · rw [List.pairwise_append]
    exact ⟨prior.ordered,by simp,fun earlier mem b h => by
      cases List.mem_singleton.mp h; exact all earlier mem⟩

/-- `Fresh.stepBy` for the contributions of an ordinary and of a class-only application. -/
theorem Fresh.step {e : Entry σ μ ε ρ lim}
    (prior : Fresh m entries (traceActions profile mode p cfg serialize entries))
    (step : Growth m e.result (e.contribution profile mode p cfg serialize)) :
    Fresh e.result (entries ++ [e]) (traceActions profile mode p cfg serialize (entries ++ [e])) :=
  Fresh.stepBy (c := Entry.contribution profile mode p cfg serialize) prior step

/-! ### One relation for every launch

`Calls c m entries` says that `m` was reached by `entries`, where every call is `Sound`: its contribution
`c` explains the ledgers, reserves its own serials and has only the events that the validator made of
its native input. The history of an ordinary and of a class-only application is one (`Run.calls`), and
so is that of a scoped application (`Restricted.Scoped.Trail.calls`). What follows from it is
proved once, here and in `HistoryLedger` and `HistoryUnique`. -/

/-- The event of an input action. Reservations and clock samples have none. -/
def eventOf? : Action → Option Event
  | .input e => some e
  | _ => none

/-- Only one lifetime gets inputs in a call, and its actions begin with the reservation of `n`. -/
def Reserved (n : Nat) (c : Contribution) : Prop :=
  ∀ o e, Action.input e ∈ c.actions o →
    (∃ rest, c.actions o = .reserve n :: rest) ∧
    ∀ q f, Action.input f ∈ c.actions q → o = q

/-- The events of these actions are the whole batch that the validator made of the native input of this
call for this window, in order, and the call reports this batch. -/
def Reported (entry : Entry σ μ ε ρ lim) (o : Owner) (actions : List Action) : Prop :=
  ∃ prior raw w out, entry.prior = some prior ∧ prior.state.windows[o]? = some w ∧
    entry.report? = some out ∧
    ((entry.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
     (entry.stage = .resume out ∧ prior.turn? = some (o,.native raw,w))) ∧
    actions.filterMap eventOf? = (Validator.run lim w.host.route.stream [raw]).events ∧
    out.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·)

/-- What a call from `m` has to satisfy. -/
structure Sound (m : Machine σ μ ε ρ lim) (e : Entry σ μ ε ρ lim) (c : Contribution) : Prop where
  growth : Growth m e.result c
  reserved : Reserved m.state.serial c
  reported : ∀ o x, Action.input x ∈ c.actions o → Reported e o (c.actions o)

/-- What the launch has to satisfy: it issued nothing. -/
structure Initial (m : Machine σ μ ε ρ lim) (c : Contribution) : Prop where
  born : Born m.state
  serial : m.state.serial = 0
  samples : ∀ o, ∀ a ∈ c.actions o, a = .clock 0
  empty : ∀ o, replay lim (c.actions o) = Activation.State.initial
  ledger : ∀ o, ledger? m o = if c.stores o then some (replay lim (c.actions o)) else none

/-- A launch, sound calls, and changes that are not recorded because they touch no ledger. -/
inductive Calls (c : Entry σ μ ε ρ lim → Contribution) :
    Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Prop where
  | start {e : Entry σ μ ε ρ lim} : Initial e.result (c e) → Calls c e.result [e]
  | call {m : Machine σ μ ε ρ lim} {entries} {e : Entry σ μ ε ρ lim} : Calls c m entries →
      Sound m e (c e) → Calls c e.result (entries ++ [e])
  | quiet {m n : Machine σ μ ε ρ lim} {entries} : Calls c m entries → Restricted.Scoped.Keeps m n →
      Calls c n entries

private theorem Progress.of_keeps (same : Restricted.Scoped.Keeps m n) : Progress m n := by
  have ledgers : ∀ o, ledger? n o = ledger? m o := same.ledgers
  refine ⟨Nat.le_of_eq same.serial.symm,Nat.le_of_eq (by rw [same.clock]),
    Nat.le_of_eq (by rw [same.roster]),fun _ dead old => by rw [same.roster]; exact ⟨dead,old⟩,
    fun o _ _ h => (ledgers o).trans h,fun o h _ => by rw [ledgers]; exact h,fun o a b left right => ?_⟩
  cases Option.some.inj (left.symm.trans ((ledgers o).symm.trans right))
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

/-- The serial bounds and the chronology hold after every launch. -/
theorem Calls.fresh {c : Entry σ μ ε ρ lim → Contribution} (run : Calls c m entries) :
    Fresh m entries (traceBy c entries) := by
  induction run with
  | @start e start =>
    have one (o : Owner) : traceBy c [e] o = (c e).actions o := List.flatMap_singleton ..
    refine ⟨start.born,?_,?_,by simpa using start.born,by simp,by simp [Progress.refl]⟩
    · intro o s hit
      rw [start.ledger,start.empty] at hit
      split at hit <;> try contradiction
      cases hit
      exact Nat.zero_le _
    · intro o
      rw [one,start.empty]
      exact Nat.zero_le _
  | call _ sound ih => exact ih.stepBy sound.growth
  | quiet _ same ih =>
    have ledgers := same.ledgers
    refine ⟨ih.born.transfer same.roster fun o miss => (ledgers o).trans miss,fun o s hit => ?_,
      fun o => by rw [same.serial]; exact ih.replayed o,ih.bounded,ih.ordered,
      fun e mem => (ih.prior e mem).trans (.of_keeps same) (ih.bounded e mem)⟩
    rw [same.serial]
    exact ih.stored o s ((ledgers o).symm.trans hit)

/-- No mint of the history, also an expired one of a retired address, has the next serial. -/
theorem Calls.minted_below {c : Entry σ μ ε ρ lim → Contribution} (run : Calls c m entries)
    {o : Owner} {token : UserActivation} {t : Instant} (mint : Mint lim (traceBy c entries o) token t) :
    token.serial < m.state.serial := Nat.lt_of_lt_of_le mint.bounds.1 (run.fresh.replayed o)

/-- Every input among the contributions was reported by its call. -/
theorem Calls.reported {c : Entry σ μ ε ρ lim → Contribution} (run : Calls c m entries)
    {o : Owner} {entry : Entry σ μ ε ρ lim} (member : entry ∈ entries)
    {event : Event} (inside : Action.input event ∈ (c entry).actions o) :
    Reported entry o ((c entry).actions o) := by
  induction run with
  | start init =>
    cases List.mem_singleton.mp member
    exact nomatch init.samples o _ inside
  | call _ sound ih =>
    rcases List.mem_append.mp member with old | last
    · exact ih old
    cases List.mem_singleton.mp last
    exact sound.reported o event inside
  | quiet _ _ ih => exact ih member

/-- A change that no ledger, clock or counter sees is a sound call without actions. -/
theorem silent_sound {stage : Stage μ ε ρ lim} (born : Born m.state) (serial : n.state.serial = m.state.serial)
    (clock : n.state.global.clock = m.state.global.clock) (roster : n.state.roster = m.state.roster)
    (ledgers : ∀ o, ledger? n o = ledger? m o) : Sound m ⟨some m,stage,n⟩ (silentContribution m) :=
  ⟨silent_growth born serial clock roster ledgers,fun _ _ h => (List.not_mem_nil h).elim,
    fun _ _ h => (List.not_mem_nil h).elim⟩

private theorem Growth.keeps {t : Machine σ μ ε ρ lim} {c : Contribution} (h : Growth m n c)
    (same : Restricted.Scoped.Keeps n t) : Growth m t c := by
  have ledgers : ∀ o, ledger? t o = ledger? n o := same.ledgers
  have time : t.state.global.clock.now = n.state.global.clock.now := by rw [same.clock]
  refine { born := h.born.transfer same.roster fun o miss => (ledgers o).trans miss
           serial := same.serial.trans h.serial
           time := time.trans h.time
           serialMono := by rw [same.serial]; exact h.serialMono
           timeMono := by rw [time]; exact h.timeMono
           retired := by rw [same.roster]; exact h.retired
           ledgers := fun o => (ledgers o).trans (h.ledgers o)
           generation := by rw [same.roster]; exact h.generation
           retained := fun o old live => by rw [ledgers]; exact h.retained o old (by rwa [same.roster] at live)
           missing := fun o miss => by rw [ledgers,same.roster]; exact h.missing o miss
           ceiling := by rw [same.serial]; exact h.ceiling }

private theorem portion_reserved {part : Machine σ μ ε ρ lim × Output μ ε}
    (staged : Restricted.Scoped.Staged p m part) :
    Reserved m.state.serial (budgetFrom profile mode p m part) := by
  intro o e inside
  obtain ⟨raw,w,turn,_⟩ := portion_input staged (portion_action inside)
  constructor
  · have head : stageActions m o = .reserve m.state.serial ::
        inputActions (ρ := ρ) (m.single w) (.native raw) := by
      simp [stageActions,turn,drainActions]
    simp only [budgetFrom]
    split <;> simp [head]
  · intro q f other
    obtain ⟨_,_,same,_⟩ := portion_input staged (portion_action other)
    rw [turn] at same
    cases same
    rfl

private theorem portion_batch {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner} {raw : RawEvent}
    {w : WindowState μ lim} (turn : m.turn? = some (o,.native raw,w)) :
    ((budgetFrom profile mode p m part).actions o).filterMap eventOf? =
      (Validator.run lim w.host.route.stream [raw]).events := by
  have batch : (stageActions m o).filterMap eventOf? =
      (Validator.run lim w.host.route.stream [raw]).events := by
    simp [stageActions,turn,drainActions,inputActions,eventOf?,Machine.single,
      List.filterMap_cons,List.filterMap_map,Function.comp_def]
  simp only [budgetFrom]
  split
  · exact batch
  obtain ⟨samples,_,eq⟩ := publication_clocks mode p (flushCommands profile part.1 part.2).1 o
  simp [eq,batch,List.filterMap_map,Function.comp_def,eventOf?]

/-- The rest of an input is a sound call. The last part of the budget may be anything that changes no
ledger, as the reservation of a clipboard transfer. -/
theorem resume_sound {part : Machine σ μ ε ρ lim × Output μ ε} {out : Output μ ε}
    (staged : Restricted.Scoped.Staged p m part) (born : Born m.state)
    (same : Restricted.Scoped.Keeps (afterStage profile mode p part).1 n)
    (events : out.events = (afterStage profile mode p part).2.events) :
    Sound m ⟨some m,.resume out,n⟩ (budgetFrom profile mode p m part) := by
  refine ⟨(portion_growth profile mode staged born).keeps same,portion_reserved staged,fun o e inside => ?_⟩
  obtain ⟨raw,w,turn,stored,batch,_⟩ := portion_input staged (portion_action inside)
  exact ⟨m,raw,w,out,rfl,stored,rfl,.inr ⟨rfl,turn⟩,portion_batch turn,
    events.trans ((portion_events profile mode p part).trans batch)⟩

/-- So is a new input. It is admitted, and then its first budget runs. -/
theorem step_sound {part : Machine σ μ ε ρ lim × Output μ ε} {out : Output μ ε} {i : Input μ ρ}
    {t : Machine σ μ ε ρ lim} {errors} (idle : m.busy = false) (accepted : accept m i = .ok (t,errors))
    (staged : Restricted.Scoped.Staged p t part) (born : Born m.state)
    (same : Restricted.Scoped.Keeps (afterStage profile mode p part).1 n)
    (events : out.events = (afterStage profile mode p part).2.events) :
    Sound m ⟨some m,.step i out,n⟩ (budgetFrom profile mode p t part) := by
  obtain ⟨serial,roster,ledgers,_,_,later⟩ := admit_history accepted
  have after := resume_sound (out := out) staged
    (born.transfer roster fun q miss => (ledgers q).trans miss) same events
  have grown := after.growth
  refine ⟨?_,by rw [← serial]; exact after.reserved,fun o e inside => ?_⟩
  · refine { born := grown.born
             serial := grown.serial
             time := grown.time
             serialMono := by rw [← serial]; exact grown.serialMono
             timeMono := Nat.le_trans later grown.timeMono
             retired := by rw [← roster]; exact grown.retired
             ledgers := fun o => by rw [← ledgers o]; exact grown.ledgers o
             generation := by rw [← roster]; exact grown.generation
             retained := fun o h => grown.retained o (by rw [ledgers]; exact h)
             missing := fun o h => grown.missing o ((ledgers o).trans h)
             ceiling := fun o s h => grown.ceiling o s (by rw [serial]; exact h) }
  · obtain ⟨_,raw,w,_,prior,stored,report,address,batch,reported⟩ := after.reported o e inside
    cases prior
    cases report
    rcases address with ⟨no,_⟩ | ⟨_,turn⟩
    · exact nomatch no
    obtain ⟨⟨owner,event⟩,head,hit⟩ := Option.bind_eq_some_iff.mp turn
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rcases native_origin accepted (List.mem_of_mem_head? head) with previous | rfl
    · have empty : m.todo = [] := by simpa [Machine.busy] using idle
      simp [empty] at previous
    · exact ⟨m,raw,w,out,rfl,(accept_addressed accepted rfl).2.1 ▸ stored,rfl,
        .inl ⟨rfl,(accept_target accepted rfl).1⟩,batch,reported⟩

/-- The history of an ordinary and of a class-only application. -/
theorem Run.calls (run : Run profile p cfg mode serialize m entries) :
    Calls (Entry.contribution profile mode p cfg serialize) m entries := by
  induction run with
  | @start m out ok =>
    have init := windows_initial_history ok
    have one (o : Owner) : traceActions profile mode p cfg serialize [⟨none,.start out,m⟩] o =
        (Entry.contribution profile mode p cfg serialize ⟨none,.start out,m⟩).actions o :=
      List.flatMap_singleton ..
    exact .start (e := ⟨none,.start out,m⟩) ⟨init.born,init.serial,fun o => one o ▸ init.samples o,
      fun o => one o ▸ init.empty o,fun o => one o ▸ init.ledger o⟩
  | @step m entries i next out _ ok ih =>
    obtain ⟨idle,t,_,report,accepted,turn,reported⟩ := advance_accepted ok
    rw [proceed_eq] at turn
    refine ih.call (e := ⟨some m,.step i out,next⟩) ?_
    simp only [Entry.contribution,accepted]
    exact step_sound idle accepted (staged_portion profile mode p t) ih.fresh.born
      (.of_state (by rw [turn]) (by rw [turn]) (by rw [turn]) (by rw [turn])) (by rw [turn,reported])
  | @resume m entries next out _ ok ih =>
    rw [proceed_eq] at ok
    exact ih.call (e := ⟨some m,.resume out,next⟩) (resume_sound (staged_portion profile mode p m) ih.fresh.born
      (.of_state (by rw [ok]) (by rw [ok]) (by rw [ok]) (by rw [ok])) (by rw [ok]))
  | @host m entries change next _ ok ih =>
    obtain ⟨serial,clock,roster,ledgers⟩ := ok.keeps
    exact ih.call (e := ⟨some m,.host change,next⟩) (silent_sound ih.fresh.born serial clock roster ledgers)
  | @rejected m entries failure _ _ ih =>
    exact ih.call (e := ⟨some m,.rejected failure,m⟩) (silent_sound ih.fresh.born rfl rfl rfl fun _ => rfl)

/-- Explicit evidence for every constructor of real initialized histories,
including a failed input attempt and every host-only state change. -/
theorem Run.fresh (run : Run profile p cfg mode serialize m entries) :
    Fresh m entries (traceActions profile mode p cfg serialize entries) := run.calls.fresh

/-- No historical mint, including an expired one from a retired address,
can use the next global serial. -/
theorem Run.minted_below (run : Run profile p cfg mode serialize m entries)
    {o : Owner} {token : UserActivation} {t : Instant}
    (mint : Mint lim (traceActions profile mode p cfg serialize entries o) token t) :
    token.serial < m.state.serial := Nat.lt_of_lt_of_le mint.bounds.1 (run.fresh.replayed o)

end LeanGtk.Windows.History
