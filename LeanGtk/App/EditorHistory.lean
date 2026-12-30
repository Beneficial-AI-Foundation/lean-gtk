import LeanGtk.App.EditorKept
import LeanGtk.App.Publication

/-! # No old view replaces what was typed, in every run (Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale)

`App/EditorKept.lean` says what one published view does to the editors if it is not new. Here is the same for every run of a
set of windows: from one published view of a window to the next, if the program has said nothing in between.

An ordinary application, one that is restricted by classes and one with a grant for each clipboard transfer run different
budgets. They differ in the input part (`Intake`), and in what the last one does with a grant at the end
(`Restricted.Scoped.Keeps`). So the proof is for `Flow`, which is the history of any of them, and `Run.flow` and
`Restricted.Scoped.Trail.flow` say that they are such histories. -/

namespace LeanGtk.Windows.History
open WindowRoster Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What one entry of a run says about the texts of the program: nothing. It declares no new view of a changed model. With
local state it processes no message at all, because a message for the local state changes the view too. -/
def Silent (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (e : Entry σ μ ε ρ lim) : Prop :=
  (∀ t, (e.source? p cfg serialize).bind (offered? profile mode p) = some t → remodelled p t = false) ∧
    (mode.application = id ∨ ∀ out, e.report? = some out → out.processed = [])

/-- No message is forgotten, and the window is there. It waits for new texts only if the machine knows that the program has
said something. -/
structure Settled (m : Machine σ μ ε ρ lim) (o : Owner) : Prop where
  kept : m.Kept
  there : (m.state.windows[o]?).isSome = true
  told : m.Told o

private theorem Settled.keep {m n : Machine σ μ ε ρ lim} {o : Owner} (h : Settled m o) (kept : n.Kept)
    (same : (n.state.windows[o]?).map (·.renewal) = (m.state.windows[o]?).map (·.renewal))
    (changed : n.changed = m.changed) : Settled n o := by
  obtain ⟨w,stored⟩ := Option.isSome_iff_exists.mp h.there
  rw [stored] at same
  obtain ⟨v,new,eq⟩ := Option.map_eq_some_iff.mp same
  refine ⟨kept,by rw [new]; rfl,fun u found due => ?_⟩
  cases new.symm.trans found
  rw [changed]
  exact h.told w stored (eq.symm.trans due)

private theorem Settled.of_state {m n : Machine σ μ ε ρ lim} {o : Owner} (h : Settled m o) (kept : n.Kept)
    (same : n.state = m.state) (changed : n.changed = m.changed) : Settled n o := h.keep kept (by rw [same]) changed

/-- What the host may change between two budgets changes nothing here. -/
private theorem Settled.quiet {m n : Machine σ μ ε ρ lim} {o : Owner} (h : Settled m o)
    (same : Restricted.Scoped.Keeps m n) : Settled n o :=
  h.keep (same.kept h.kept) (same.at (·.renewal) (fun _ => rfl) o) same.changed

/-- What the input part of any budget does to the windows and to what the machine knows. -/
structure Intake (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) (part : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  roster : part.1.state.roster = m.state.roster
  served : ∀ (o : Owner) v, m.state.windows[o]? = some v → ∃ n, part.1.state.windows[o]? = some n ∧ Served v n
  back : ∀ (o : Owner) n, part.1.state.windows[o]? = some n →
    ∃ v, m.state.windows[o]? = some v ∧ Served v n ∧ n.host.route.root = v.host.route.root
  changed : m.changed = true → part.1.changed = true
  kept : m.Kept → part.1.Kept
  told : ∀ o, m.Told o → mode.application = id ∨ part.2.processed = [] → part.1.Told o

/-- The input part of the ordinary budget and of the one with classes. -/
theorem staged_intake (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) : Intake mode m (staged profile mode p m) := by
  have served (o : Owner) (v : WindowState μ lim) (old : m.state.windows[o]? = some v) :
      ∃ n, (staged profile mode p m).1.state.windows[o]? = some n ∧ Served v n := by
    cases profile with
    | none => exact (stage_served mode p m o v old).1
    | some cfg => exact (stage_served mode p m o v old).2 cfg
  refine ⟨(stage_actions profile mode p m).1,served,fun o n new => ?_,fun old => ?_,fun kept => ?_,fun o told says => ?_⟩
  · have steady := (stage_steady profile mode p m o).1
    rw [new] at steady
    cases old : m.state.windows[o]? with
    | none => rw [old] at steady; exact steady.elim
    | some v =>
      rw [old] at steady
      obtain ⟨n',new',served⟩ := served o v old
      cases new.symm.trans new'
      exact ⟨v,rfl,served,steady.1⟩
  · cases profile with
    | none => exact (stage_changed mode p m old).1
    | some cfg => exact (stage_changed mode p m old).2 cfg
  · cases profile with
    | none => exact (stage_kept mode p m kept).1
    | some cfg => exact (stage_kept mode p m kept).2 cfg
  · cases profile with
    | none => exact (stage_told mode p m o told).1 says
    | some cfg => exact (stage_told mode p m o told).2 cfg says

/-- An input part that differs from another one only in what the host may change. -/
theorem Intake.keeps {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim} {part next : Machine σ μ ε ρ lim × Output μ ε}
    (h : Intake mode m part) (same : Restricted.Scoped.Keeps part.1 next.1) (said : next.2.processed = part.2.processed) :
    Intake mode m next := by
  -- Nothing of this reads a ticket.
  have moved {v n n' : WindowState μ lim} (eq : Restricted.Scoped.unticketed n' = Restricted.Scoped.unticketed n)
      (served : Served v n) : Served v n' := by
    have blind : Served v (Restricted.Scoped.unticketed n) := ⟨served.marks,served.renewal,served.dirty,served.failed⟩
    rw [← eq] at blind
    exact ⟨blind.marks,blind.renewal,blind.dirty,blind.failed⟩
  refine ⟨same.roster.trans h.roster,fun o v old => ?_,fun o n new => ?_,fun old => same.changed.trans (h.changed old),
    same.kept ∘ h.kept,fun o told says w new due => ?_⟩
  · obtain ⟨n,there,served⟩ := h.served o v old
    have windows := same.windows o
    rw [there] at windows
    obtain ⟨n',new,eq⟩ := Option.map_eq_some_iff.mp windows
    exact ⟨n',new,moved eq served⟩
  · obtain ⟨n',there,eq⟩ := same.window new
    obtain ⟨v,old,served,root⟩ := h.back o n' there
    exact ⟨v,old,moved eq served,(congrArg (fun w : WindowState μ lim => w.host.route.root) eq).trans root⟩
  · obtain ⟨n',there,eq⟩ := same.window new
    rw [same.changed]
    exact h.told o told (by rwa [said] at says) n' there
      ((congrArg (fun w : WindowState μ lim => w.renewal) eq).symm.trans due)

/-- Commands, publication and the choice of the next output forget no message. -/
private theorem after_kept (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (kept : part.1.Kept) : (afterStage profile mode p part).1.Kept := by
  have rest := output_history profile mode p part
  have before : (beforeOutput profile mode p part).1.Kept := by
    unfold beforeOutput
    split
    · exact kept
    · rename_i done
      exact publication_kept _ _ _ _ _ (flush_kept _ _ _ kept (by simpa using done))
  intro o w found more
  rw [rest.state] at found
  obtain ⟨e,mem⟩ := before o w found more
  exact ⟨e,by rw [rest.todo]; exact mem⟩

private theorem Settled.stage {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim} {part : Machine σ μ ε ρ lim × Output μ ε}
    {o : Owner} (h : Settled m o) (input : Intake mode m part) (says : mode.application = id ∨ part.2.processed = []) :
    Settled part.1 o := by
  obtain ⟨w,stored⟩ := Option.isSome_iff_exists.mp h.there
  obtain ⟨n,new,_⟩ := input.served o w stored
  exact ⟨input.kept h.kept,by rw [new]; rfl,input.told o h.told says⟩

/-- A budget reports the messages of its input part. -/
theorem after_processed (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (part : Machine σ μ ε ρ lim × Output μ ε) : (afterStage profile mode p part).2.processed = part.2.processed := by
  rw [(output_history profile mode p part).processed]
  unfold beforeOutput
  split
  · rfl
  · exact (publication_map profile mode p _ _).1.processed.trans (issue_history profile _ _).processed

/-- What the publisher left at an address that has a slot. -/
theorem published_at (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (t : Machine σ μ ε ρ lim) (out : Output μ ε) (o : Owner) (busy : publicationIdle t = false)
    {x : Slot μ × WindowState μ lim} (slot : slot? p t o = some x) :
    (publication profile mode p t out).1.state.windows[o]? = some (post mode p t x).state := by
  have result := (publication_map profile mode p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨_,b,windows⟩ := result
  rw [windows,posted_lookup]
  change (match slot? p t o with | some x => some (post mode p t x).state | none => _) = _
  rw [slot]

/-- What a budget with a publication left, up to the parts that no editor reads. -/
theorem after_offered {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {part : Machine σ μ ε ρ lim × Output μ ε} {t : Machine σ μ ε ρ lim} (given : offering profile part = some t) :
    publicationIdle t = false ∧ part.1.busy = false ∧ t = (flushCommands profile part.1 part.2).1 ∧
      ∃ out, (afterStage profile mode p part).1.state = (publication profile mode p t out).1.state := by
  have state := (output_history profile mode p part).state
  unfold offering at given
  dsimp only at given
  split at given
  · contradiction
  rename_i done
  split at given
  · contradiction
  rename_i work
  cases given
  refine ⟨by simpa using work,by simpa using done,rfl,(flushCommands profile part.1 part.2).2,
    state.trans ?_⟩
  unfold beforeOutput
  rw [ite_eq_right done]

/-- A window that was just drawn waits for nothing. -/
private theorem drawn_settled {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner} {picture : Picture μ lim} (kept : part.1.Kept)
    (did : Offered mode p o (offering profile part) (.drawn picture)) : Settled (afterStage profile mode p part).1 o := by
  generalize eq : offering profile part = given at did
  cases did with
  | @turned t _ turned =>
    obtain ⟨work,_,_,out,state⟩ := after_offered (mode := mode) (p := p) eq
    obtain ⟨x,slot,pub,_⟩ := turned.picture
    have at_ := published_at profile mode p t out o work slot
    rw [← state] at at_
    refine ⟨after_kept profile mode p part kept,by rw [at_]; rfl,fun w stored due => ?_⟩
    cases at_.symm.trans stored
    have routed := pub
    unfold post at due routed
    rw [paint_published _ _ _ _ _ routed] at due routed
    rw [(Runtime.publishWindow_routed _ _ _ _ routed).1] at due
    revert due
    cases Runtime.State.renewal _ <;> simp [Runtime.Renewal.shown]

/-- **One budget in which the program says nothing.** The claim about the window stays, unless the window ends, and a view that
is published then keeps each editor. -/
private theorem after_settled {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner} (input : Settled part.1 o)
    (same : ∀ t, offering profile part = some t → remodelled p t = false) :
    (Offered mode p o (offering profile part) .kept → Settled (afterStage profile mode p part).1 o) ∧
    ∀ t picture x, offering profile part = some t → Turned mode p t o (.drawn picture) → slot? p t o = some x →
      ∃ w, (afterStage profile mode p part).1.state.windows[o]? = some w ∧
        (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route) := by
  have issued := issue_history profile part.1 part.2
  have all := after_kept profile mode p part input.kept
  have command (rest : part.1.busy = false) :
      Settled (flushCommands profile part.1 part.2).1 o :=
    input.keep (flush_kept _ _ _ input.kept rest) (issued.renewals (input.kept.idle rest) o) issued.changed
  -- The slot of a stored window without a change does not ask for new texts, unless its declaration is refused.
  have calm {t : Machine σ μ ε ρ lim} {x : Slot μ × WindowState μ lim} (given : offering profile part = some t)
      (slot : slot? p t o = some x) (fine : refused p t = false) :
      x.2.renewal ≠ .due ∧ offeredWindow (remodelled p t) x.2 = x.2 := by
    obtain ⟨_,rest,rfl,_⟩ := after_offered (mode := mode) (p := p) given
    obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
    have no := same _ given
    have quiet : (flushCommands profile part.1 part.2).1.changed = false := by
      have none_ : (selection p (flushCommands profile part.1
          part.2).1).2.2.2.isNone = true := by
        unfold refused at fine
        revert fine
        cases (selection p _).2.2.2 <;> simp
      unfold remodelled at no
      rw [none_,Bool.and_true] at no
      exact no
    refine ⟨fun due => ?_,by rw [no]; rfl⟩
    rcases selection_blank p _ x mem with stored | ⟨none_,_⟩
    · exact absurd ((command rest).told _ stored due) (by rw [quiet]; exact Bool.false_ne_true)
    · have there := (command rest).there
      rw [none_] at there
      contradiction
  refine ⟨fun did => ?_,fun t picture x given turned slot => ?_⟩
  · generalize eq : offering profile part = given at did
    cases did with
    | idle =>
      have changed := (output_history profile mode p part).changed
      have state := (output_history profile mode p part).state
      unfold offering at eq
      dsimp only at eq
      unfold beforeOutput at changed state
      split at eq
      · rename_i busy
        rw [ite_eq_left busy] at changed state
        exact input.of_state all state changed
      rename_i done
      rw [ite_eq_right done] at changed state
      split at eq
      · rename_i idle
        have same := (publication_map profile mode p
          (flushCommands profile part.1 part.2).1
          (flushCommands profile part.1 part.2).2).2
        rw [ite_eq_left idle] at same
        rw [same] at changed state
        exact (command (by simpa using done)).of_state all state changed
      · contradiction
    | @turned t _ turned =>
      obtain ⟨work,rest,made,out,state⟩ := after_offered (mode := mode) (p := p) eq
      generalize c : Outcome.kept = did at turned
      cases turned with
      | drawn => contradiction
      | removed => contradiction
      | absent _ none_ =>
        have there := (command rest).there
        rw [← made,none_] at there
        contradiction
      | @undrawn x slot pub =>
        have at_ := published_at profile mode p t out o work slot
        rw [← state] at at_
        refine ⟨all,by rw [at_]; rfl,fun w stored due => ?_⟩
        cases at_.symm.trans stored
        exfalso
        unfold post at due pub
        cases bad : refused p t with
        | true =>
          rw [bad] at due
          exact nomatch (show Runtime.Renewal.failed = .due from due)
        | false =>
          obtain ⟨old,offer⟩ := calm eq slot bad
          exact old ((paint_waits _ _ _ _ _ pub bad (same t eq)).symm.trans due)
  · obtain ⟨work,_,_,out,state⟩ := after_offered (mode := mode) (p := p) given
    obtain ⟨x',slot',pub,_⟩ := turned.picture
    cases slot.symm.trans slot'
    have at_ := published_at profile mode p t out o work slot
    rw [← state] at at_
    refine ⟨_,at_,?_⟩
    unfold post at pub ⊢
    have fine : refused p t = false := by
      cases bad : refused p t with
      | false => rfl
      | true => rw [(paint_ledger _ _ _ _ _).1 bad] at pub; contradiction
    obtain ⟨old,offer⟩ := calm given slot fine
    have eq := paint_published _ _ _ _ _ pub
    rw [eq] at pub ⊢
    rw [offer] at pub ⊢
    exact (Runtime.publishWindow_routed _ _ _ _ pub).keeps old

/-! ## Every run -/

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- Admission says nothing for the program. -/
private theorem Settled.accept {t : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error} {o : Owner}
    (h : Settled m o) (rest : m.busy = false) (ok : accept m i = .ok (t,errors)) : Settled t o :=
  h.keep ((accept_admitted ok).kept rest h.kept) ((accept_admitted ok).renewals o) (accept_admitted ok).changed

/-- A change of the host between two budgets forgets no message. -/
private theorem Between.kept {n : Machine σ μ ε ρ lim} {change : Change μ lim} (b : Between m change n)
    (kept : m.Kept) : n.Kept := by
  have idle (rest : m.busy = false) (same : n.state = m.state) : n.Kept := fun o w found more =>
    absurd (kept.idle rest o w (by rw [← same]; exact found)) more
  cases b with
  | clipboard ok => exact idle (completeClipboard_ok ok).1 (completeClipboard_ok ok).2.1
  | paste ok => exact idle (completePaste_ok ok).1 (completePaste_ok ok).2.1
  | drop ok => exact idle (Machine.fileDrop_quiet ok).1 (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact kept
  | interrupt q =>
    intro o w found more
    dsimp only at found
    rw [Std.HashMap.getElem?_modify] at found
    split at found
    · rename_i same
      cases eq_of_beq same
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp found
      exact kept q v old more
    · exact kept o w found more

/-- Nor does it say anything for the program. -/
private theorem Settled.between {n : Machine σ μ ε ρ lim} {change : Change μ lim} {o : Owner} (h : Settled m o)
    (b : Between m change n) : Settled n o := by
  have kept := b.kept h.kept
  cases b with
  | clipboard ok => exact h.of_state kept (completeClipboard_ok ok).2.1 (completeClipboard_changed ok)
  | paste ok => exact h.of_state kept (completePaste_ok ok).2.1 (completePaste_changed ok)
  | drop ok => exact h.of_state kept (Machine.fileDrop_queued _ _ _ _ ok).1 (Machine.fileDrop_quiet ok).2.2
  | drive | discard => exact h.of_state kept rfl rfl
  | interrupt q =>
    refine h.keep kept ?_ rfl
    dsimp only
    rw [Std.HashMap.getElem?_modify]
    split
    · rename_i same
      cases eq_of_beq same
      cases m.state.windows[o]? <;> rfl
    · rfl

/-- What a call hands to its budget: the machine itself, or an idle one with a new input. -/
def Admits (m s : Machine σ μ ε ρ lim) : Prop :=
  s = m ∨ m.busy = false ∧ ∃ (i : Input μ ρ) (errors : List Error), accept m i = .ok (s,errors)

/-- What an entry reports of the budget that ran. -/
def Entry.Tells (e : Entry σ μ ε ρ lim) (part : Machine σ μ ε ρ lim × Output μ ε) : Prop :=
  ∃ out, e.report? = some out ∧ out.processed = part.2.processed

/-- A history of any application: each budget has the input part `stage`, and what comes after its output changes only what
the host may change. Such changes need no entry. -/
inductive Flow (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (stage : Machine σ μ ε ρ lim → Machine σ μ ε ρ lim × Output μ ε) :
    Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Prop where
  | start {first m e} : seed p cfg serialize = .ok first → e.source? p cfg serialize = some first → e.Tells (stage first) →
      Restricted.Scoped.Keeps (afterStage profile mode p (stage first)).1 m → Flow profile mode p cfg serialize stage m [e]
  | turn {m s n entries e} : Flow profile mode p cfg serialize stage m entries → Admits m s →
      e.source? p cfg serialize = some s → e.Tells (stage s) →
      Restricted.Scoped.Keeps (afterStage profile mode p (stage s)).1 n →
      Flow profile mode p cfg serialize stage n (entries ++ [e])
  | change {m n entries e c} : Flow profile mode p cfg serialize stage m entries → e.source? p cfg serialize = none →
      Between m c n → Flow profile mode p cfg serialize stage n (entries ++ [e])
  | rejected {m entries e} : Flow profile mode p cfg serialize stage m entries → e.source? p cfg serialize = none →
      Flow profile mode p cfg serialize stage m (entries ++ [e])
  | quiet {m n entries} : Flow profile mode p cfg serialize stage m entries → Restricted.Scoped.Keeps m n →
      Flow profile mode p cfg serialize stage n entries

/-- Every run is one. -/
theorem Run.flow (run : Run profile p cfg mode serialize m entries) :
    Flow profile mode p cfg serialize (staged profile mode p) m entries := by
  have told (s : Machine σ μ ε ρ lim) : (proceed profile p s mode).2.processed = (staged profile mode p s).2.processed := by
    rw [proceed_eq]; exact after_processed ..
  induction run with
  | @start m out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (m,out) := Except.ok.inj ok
      refine .start found (by simp only [Entry.source?,found]; rfl) ⟨out,rfl,?_⟩ (.of_state ?_ ?_ ?_ ?_)
      · rw [← told,turn]
      all_goals rw [← proceed_eq,turn]
  | @step prior _ i _ out before ok ih =>
    obtain ⟨rest,t,errors,report,accepted,turn,same⟩ := advance_accepted ok
    refine .turn ih (.inr ⟨rest,i,errors,accepted⟩) (by simp only [Entry.source?,accepted]; rfl) ⟨out,rfl,?_⟩
      (.of_state ?_ ?_ ?_ ?_)
    · rw [← told,turn,same]
    all_goals rw [← proceed_eq,turn]
  | @resume prior _ _ out before ok ih =>
    refine .turn ih (.inl rfl) rfl ⟨out,rfl,?_⟩ (.of_state ?_ ?_ ?_ ?_)
    · rw [← told,ok]
    all_goals rw [← proceed_eq,ok]
  | host _ between ih => exact .change ih rfl between
  | rejected _ _ ih => exact .rejected ih rfl

variable {stage : Machine σ μ ε ρ lim → Machine σ μ ε ρ lim × Output μ ε}

private theorem Admits.kept {s : Machine σ μ ε ρ lim} (h : Admits m s) (kept : m.Kept) : s.Kept := by
  rcases h with rfl | ⟨rest,_,_,ok⟩
  · exact kept
  · exact (accept_admitted ok).kept rest kept

/-- **No message is forgotten in any run**, ordinary or restricted. -/
theorem Flow.kept (input : ∀ s, Intake mode s (stage s)) (flow : Flow profile mode p cfg serialize stage m entries) :
    m.Kept := by
  induction flow with
  | start found _ _ same => exact same.kept (after_kept _ _ _ _ ((input _).kept (seed_kept found)))
  | turn _ admits _ _ same ih => exact same.kept (after_kept _ _ _ _ ((input _).kept (admits.kept ih)))
  | change _ _ between ih => exact between.kept ih
  | rejected _ _ ih => exact ih
  | quiet _ same ih => exact same.kept ih

/-- The same for the ordinary launch and the one with classes. -/
theorem Run.kept (run : Run profile p cfg mode serialize m entries) : m.Kept :=
  run.flow.kept (staged_intake profile mode p)

/-- What the last entry did, from the machine whose budget it ran. -/
theorem Flow.last (input : ∀ s, Intake mode s (stage s)) (flow : Flow profile mode p cfg serialize stage m entries)
    {pre : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (last : entries = pre ++ [e]) :
    (∃ s, e.source? p cfg serialize = some s ∧ s.Kept ∧ e.Tells (stage s) ∧
      Restricted.Scoped.Keeps (afterStage profile mode p (stage s)).1 m ∧
      ((∃ prior, Flow profile mode p cfg serialize stage prior pre ∧ ∀ o, Settled prior o → Settled s o) ∨ pre = [])) ∨
    (e.source? p cfg serialize = none ∧
      ∃ prior, Flow profile mode p cfg serialize stage prior pre ∧ ∀ o, Settled prior o → Settled m o) := by
  induction flow with
  | @start first m e' found source tells same =>
    obtain ⟨rfl,rfl⟩ : pre = [] ∧ e = e' := by
      cases pre with
      | nil => exact ⟨rfl,(List.singleton_inj.mp last).symm⟩
      | cons x xs => simp at last
    exact .inl ⟨first,source,seed_kept found,tells,same,.inr rfl⟩
  | @turn prior s n entries e' before admits source tells same =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    refine .inl ⟨s,source,admits.kept (before.kept input),tells,same,.inl ⟨prior,before,fun o h => ?_⟩⟩
    rcases admits with rfl | ⟨rest,_,_,ok⟩
    · exact h
    · exact h.accept rest ok
  | @change prior _ _ _ _ before source between =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    exact .inr ⟨source,prior,before,fun o h => h.between between⟩
  | @rejected prior _ _ before source =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    exact .inr ⟨source,prior,before,fun _ => id⟩
  | quiet _ same ih =>
    rcases ih last with ⟨s,source,kept,tells,left,from_⟩ | ⟨none_,prior,before,move⟩
    · exact .inl ⟨s,source,kept,tells,left.trans same,from_⟩
    · exact .inr ⟨none_,prior,before,fun o h => (move o h).quiet same⟩

/-- What one entry did to one address. -/
abbrev Flow.Did (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (stage : Machine σ μ ε ρ lim → Machine σ μ ε ρ lim × Output μ ε)
    (o : Owner) (e : Entry σ μ ε ρ lim) : Outcome μ lim → Prop :=
  Offered mode p o ((e.source? p cfg serialize).bind fun s => offering profile (stage s))

/-- The entry says nothing about the texts of the program (`Silent`). -/
def Flow.Silent (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (stage : Machine σ μ ε ρ lim → Machine σ μ ε ρ lim × Output μ ε)
    (e : Entry σ μ ε ρ lim) : Prop :=
  (∀ t, ((e.source? p cfg serialize).bind fun s => offering profile (stage s)) = some t → remodelled p t = false) ∧
    (mode.application = id ∨ ∀ out, e.report? = some out → out.processed = [])

/-- After a view of a window, and as long as the program says nothing, the window waits for no new text. -/
private theorem Flow.settled (input : ∀ s, Intake mode s (stage s)) {o : Owner} {pre : List (Entry σ μ ε ρ lim)}
    {first : Entry σ μ ε ρ lim} {picture : Picture μ lim}
    (drawn : Flow.Did profile mode p cfg serialize stage o first (.drawn picture)) (mid : List (Entry σ μ ε ρ lim)) :
    ∀ {m}, Flow profile mode p cfg serialize stage m (pre ++ first :: mid) →
      (∀ d ∈ mid, Flow.Did profile mode p cfg serialize stage o d .kept ∧ Flow.Silent profile mode p cfg serialize stage d) →
      Settled m o := by
  induction size : mid.length generalizing mid with
  | zero =>
    cases List.eq_nil_of_length_eq_zero size
    intro m flow _
    unfold Flow.Did at drawn
    rcases flow.last input rfl with ⟨s,source,held,_,same,_⟩ | ⟨none_,_⟩
    · rw [source] at drawn
      exact (drawn_settled ((input s).kept held) drawn).quiet same
    · rw [none_] at drawn
      generalize c : Outcome.drawn picture = made at drawn
      cases drawn
      contradiction
  | succ n ih =>
    rcases List.eq_nil_or_concat mid with rfl | ⟨mid,d,rfl⟩ <;> try rw [List.concat_eq_append] at *
    · contradiction
    intro m flow quiet
    obtain ⟨kept,silent⟩ := quiet d (by simp)
    have before {prior} (r : Flow profile mode p cfg serialize stage prior (pre ++ first :: mid)) : Settled prior o :=
      ih mid (by simpa using size) r fun x mem => quiet x (by simp [mem])
    rcases flow.last input (pre := pre ++ first :: mid) (e := d) (by simp) with
      ⟨s,source,_,⟨out,told,said⟩,same,⟨prior,r,move⟩ | no⟩ | ⟨_,prior,r,move⟩
    · unfold Flow.Did at kept
      unfold Flow.Silent at silent
      rw [source] at kept silent
      have settled := (move o (before r)).stage (input s) (silent.2.imp_right fun none_ => said.symm.trans (none_ out told))
      exact ((after_settled (mode := mode) (p := p) settled silent.1).1 kept).quiet same
    · simp at no
    · exact move o (before r)

/-- **No view replaces what was typed unless the program has said something since the last one.** -/
theorem Flow.editor_kept (input : ∀ s, Intake mode s (stage s)) {o : Owner} {pre mid : List (Entry σ μ ε ρ lim)}
    {first last : Entry σ μ ε ρ lim} {picture picture' : Picture μ lim}
    (flow : Flow profile mode p cfg serialize stage m (pre ++ first :: mid ++ [last]))
    (drawn : Flow.Did profile mode p cfg serialize stage o first (.drawn picture))
    (between : ∀ d ∈ mid, Flow.Did profile mode p cfg serialize stage o d .kept)
    (silent : ∀ d ∈ mid ++ [last], Flow.Silent profile mode p cfg serialize stage d)
    (again : Flow.Did profile mode p cfg serialize stage o last (.drawn picture')) :
    ∃ t x w, ((last.source? p cfg serialize).bind fun s => offering profile (stage s)) = some t ∧ slot? p t o = some x ∧
      m.state.windows[o]? = some w ∧
      (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route) := by
  have quiet := silent last (by simp)
  unfold Flow.Did at again
  unfold Flow.Silent at quiet
  rcases flow.last input rfl with ⟨s,source,_,⟨out,told,said⟩,same,⟨prior,r,move⟩ | no⟩ | ⟨none_,_⟩
  · have held := move o (Flow.settled input drawn mid r fun d mem => ⟨between d mem,silent d (by simp [mem])⟩)
    rw [source] at again quiet ⊢
    have all := (after_settled (mode := mode) (p := p) (held.stage (input s) (quiet.2.imp_right fun none_ => said.symm.trans (none_ out told)))
      quiet.1).2
    change Offered mode p o (offering profile (stage s)) _ at again
    change ∃ t x w, offering profile (stage s) = some t ∧ _
    generalize eq : offering profile (stage s) = given at again all
    cases again with
    | @turned t _ turned =>
      obtain ⟨x,slot,_⟩ := turned.picture
      obtain ⟨w,there,keeps⟩ := all t picture' x rfl turned slot
      have windows := same.windows o
      rw [there] at windows
      obtain ⟨w',new,eq⟩ := Option.map_eq_some_iff.mp windows
      refine ⟨t,x,w',rfl,slot,new,?_⟩
      have focus : (Restricted.Scoped.unticketed w').host.route.focus = (Restricted.Scoped.unticketed w).host.route.focus := by
        rw [eq]
      have editor : (Restricted.Scoped.unticketed w').host.route.editor =
          (Restricted.Scoped.unticketed w).host.route.editor := by rw [eq]
      have areas (q) : (Restricted.Scoped.unticketed w').host.route.written q =
          (Restricted.Scoped.unticketed w).host.route.written q := by rw [eq]
      exact fun held => (keeps (focus.symm.trans held)).congr rfl (fun _ => rfl) editor areas
  · simp at no
  · rw [none_] at again
    generalize c : Outcome.drawn picture' = made at again
    cases again
    contradiction

/-- The same for a run with the ordinary budgets or with those of classes. -/
theorem Run.editor_kept {o : Owner} {pre mid : List (Entry σ μ ε ρ lim)} {first last : Entry σ μ ε ρ lim}
    {picture picture' : Picture μ lim} (run : Run profile p cfg mode serialize m (pre ++ first :: mid ++ [last]))
    (drawn : Did profile mode p cfg serialize o first (.drawn picture))
    (between : ∀ d ∈ mid, Did profile mode p cfg serialize o d .kept)
    (silent : ∀ d ∈ mid ++ [last], Silent profile mode p cfg serialize d)
    (again : Did profile mode p cfg serialize o last (.drawn picture')) :
    ∃ t x w, (last.source? p cfg serialize).bind (offered? profile mode p) = some t ∧ slot? p t o = some x ∧
      m.state.windows[o]? = some w ∧
      (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route) :=
  run.flow.editor_kept (staged_intake profile mode p) drawn between silent again

end LeanGtk.Windows.History
