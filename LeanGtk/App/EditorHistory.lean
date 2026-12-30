import LeanGtk.App.EditorKept
import LeanGtk.App.Publication

/-! # No old view replaces what was typed, in every run (Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale)

`App/EditorKept.lean` says what one published view does to the editors if it is not new. Here is the same for every run of a
set of windows: from one published view of a window to the next, if the program has said nothing in between. -/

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

/-- Commands, publication and the choice of the next output forget no message. -/
private theorem proceed_kept (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (kept : m.Kept) :
    (staged profile mode p m).1.Kept ∧ (proceed profile p m mode).1.Kept := by
  have input : (staged profile mode p m).1.Kept := by
    cases profile with
    | none => exact (stage_kept mode p m kept).1
    | some cfg => exact (stage_kept mode p m kept).2 cfg
  refine ⟨input,?_⟩
  have rest := proceed_state profile p m mode
  have before : (beforeOutput profile mode p (staged profile mode p m)).1.Kept := by
    unfold beforeOutput
    split
    · exact input
    · rename_i done
      exact publication_kept _ _ _ _ _ (flush_kept _ _ _ input (by simpa using done))
  intro o w found more
  rw [rest.state] at found
  obtain ⟨e,mem⟩ := before o w found more
  exact ⟨e,by rw [rest.todo]; exact mem⟩

private theorem Settled.stage {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {m : Machine σ μ ε ρ lim} {o : Owner} (h : Settled m o)
    (says : mode.application = id ∨ (staged profile mode p m).2.processed = []) : Settled (staged profile mode p m).1 o := by
  refine ⟨(proceed_kept profile mode p m h.kept).1,?_,?_⟩
  · have steady := (stage_steady profile mode p m o).1
    obtain ⟨w,stored⟩ := Option.isSome_iff_exists.mp h.there
    rw [stored] at steady
    cases new : (staged profile mode p m).1.state.windows[o]? with
    | some _ => rfl
    | none => rw [new] at steady; exact steady.elim
  · cases profile with
    | none => exact (stage_told mode p m o h.told).1 says
    | some cfg => exact (stage_told mode p m o h.told).2 cfg says

/-- A budget reports the messages of its input part. -/
private theorem proceed_processed (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) : (proceed profile p m mode).2.processed = (staged profile mode p m).2.processed := by
  rw [(proceed_state profile p m mode).processed]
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
theorem proceed_offered {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {m t : Machine σ μ ε ρ lim} (given : offered? profile mode p m = some t) :
    publicationIdle t = false ∧ (staged profile mode p m).1.busy = false ∧ t = (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).1 ∧
      ∃ out, (proceed profile p m mode).1.state = (publication profile mode p t out).1.state := by
  have state := (proceed_state profile p m mode).state
  unfold offered? at given
  dsimp only at given
  split at given
  · contradiction
  rename_i done
  split at given
  · contradiction
  rename_i work
  cases given
  refine ⟨by simpa using work,by simpa using done,rfl,(flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).2,
    state.trans ?_⟩
  unfold beforeOutput
  rw [ite_eq_right done]

/-- A window that was just drawn waits for nothing. -/
private theorem drawn_settled {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {m : Machine σ μ ε ρ lim} {o : Owner} {picture : Picture μ lim} (kept : m.Kept)
    (did : Offered mode p o (offered? profile mode p m) (.drawn picture)) : Settled (proceed profile p m mode).1 o := by
  generalize eq : offered? profile mode p m = given at did
  cases did with
  | @turned t _ turned =>
    obtain ⟨work,_,_,out,state⟩ := proceed_offered eq
    obtain ⟨x,slot,pub,_⟩ := turned.picture
    have at_ := published_at profile mode p t out o work slot
    rw [← state] at at_
    refine ⟨(proceed_kept profile mode p m kept).2,by rw [at_]; rfl,fun w stored due => ?_⟩
    cases at_.symm.trans stored
    have routed := pub
    unfold post at due routed
    rw [paint_published _ _ _ _ _ routed] at due routed
    rw [(Runtime.publishWindow_routed _ _ _ _ routed).1] at due
    revert due
    cases Runtime.State.renewal _ <;> simp [Runtime.Renewal.shown]

/-- **One budget in which the program says nothing.** The claim about the window stays, unless the window ends, and a view that
is published then keeps each editor. -/
private theorem proceed_settled {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {m : Machine σ μ ε ρ lim} {o : Owner} (h : Settled m o)
    (same : ∀ t, offered? profile mode p m = some t → remodelled p t = false)
    (says : mode.application = id ∨ (proceed profile p m mode).2.processed = []) :
    (Offered mode p o (offered? profile mode p m) .kept → Settled (proceed profile p m mode).1 o) ∧
    ∀ t picture x, offered? profile mode p m = some t → Turned mode p t o (.drawn picture) → slot? p t o = some x →
      ∃ w, (proceed profile p m mode).1.state.windows[o]? = some w ∧
        (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route) := by
  rw [proceed_processed] at says
  have input := h.stage says
  have issued := issue_history profile (staged profile mode p m).1 (staged profile mode p m).2
  have all := (proceed_kept profile mode p m h.kept).2
  have command (rest : (staged profile mode p m).1.busy = false) :
      Settled (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).1 o :=
    input.keep (flush_kept _ _ _ input.kept rest) (issued.renewals (input.kept.idle rest) o) issued.changed
  -- The slot of a stored window without a change does not ask for new texts, unless its declaration is refused.
  have calm {t : Machine σ μ ε ρ lim} {x : Slot μ × WindowState μ lim} (given : offered? profile mode p m = some t)
      (slot : slot? p t o = some x) (fine : refused p t = false) :
      x.2.renewal ≠ .due ∧ offeredWindow (remodelled p t) x.2 = x.2 := by
    obtain ⟨_,rest,rfl,_⟩ := proceed_offered given
    obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
    have no := same _ given
    have quiet : (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).1.changed = false := by
      have none_ : (selection p (flushCommands profile (staged profile mode p m).1
          (staged profile mode p m).2).1).2.2.2.isNone = true := by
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
  · generalize eq : offered? profile mode p m = given at did
    cases did with
    | idle =>
      have changed := (proceed_state profile p m mode).changed
      have state := (proceed_state profile p m mode).state
      unfold offered? at eq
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
          (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).1
          (flushCommands profile (staged profile mode p m).1 (staged profile mode p m).2).2).2
        rw [ite_eq_left idle] at same
        rw [same] at changed state
        exact (command (by simpa using done)).of_state all state changed
      · contradiction
    | @turned t _ turned =>
      obtain ⟨work,rest,made,out,state⟩ := proceed_offered eq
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
  · obtain ⟨work,_,_,out,state⟩ := proceed_offered given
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

private theorem fileDrop_changed {n : Machine σ μ ε ρ lim} {o : Owner} {d : FileDrop.Drop lim}
    (ok : m.fileDrop o d = some n) : n.changed = m.changed := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest; rfl

/-- A drop of files needs a machine without unfinished input. -/
theorem fileDrop_idle {n : Machine σ μ ε ρ lim} {o : Owner} {d : FileDrop.Drop lim}
    (ok : m.fileDrop o d = some n) : m.busy = false := by
  obtain ⟨_,targets,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold Machine.fileTargets at targets
  cases busy : m.busy with
  | false => rfl
  | true => simp [busy,guard,failure] at targets

/-- A change of the host between two budgets forgets no message. -/
private theorem Between.kept {n : Machine σ μ ε ρ lim} {change : Change μ lim} (b : Between m change n)
    (kept : m.Kept) : n.Kept := by
  have idle (rest : m.busy = false) (same : n.state = m.state) : n.Kept := fun o w found more =>
    absurd (kept.idle rest o w (by rw [← same]; exact found)) more
  cases b with
  | clipboard ok => exact idle (completeClipboard_ok ok).1 (completeClipboard_ok ok).2.1
  | paste ok => exact idle (completePaste_ok ok).1 (completePaste_ok ok).2.1
  | drop ok => exact idle (fileDrop_idle ok) (Machine.fileDrop_queued _ _ _ _ ok).1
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

/-- **No message is forgotten in any run**, ordinary or restricted. -/
theorem Run.kept (run : Run profile p cfg mode serialize m entries) : m.Kept := by
  induction run with
  | @start _ out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = _ := Except.ok.inj ok
      have := (proceed_kept profile mode p first (seed_kept found)).2
      rwa [turn] at this
  | step before ok ih =>
    obtain ⟨rest,t,_,_,accepted,turn,_⟩ := advance_accepted ok
    have := (proceed_kept profile mode p t ((accept_admitted accepted).kept rest ih)).2
    rwa [turn] at this
  | resume before ok ih =>
    have := (proceed_kept profile mode p _ ih).2
    rwa [ok] at this
  | host _ between ih => exact between.kept ih
  | rejected _ _ ih => exact ih

/-- Nor does it say anything for the program. -/
private theorem Settled.between {n : Machine σ μ ε ρ lim} {change : Change μ lim} {o : Owner} (h : Settled m o)
    (b : Between m change n) : Settled n o := by
  have kept := b.kept h.kept
  cases b with
  | clipboard ok => exact h.of_state kept (completeClipboard_ok ok).2.1 (completeClipboard_changed ok)
  | paste ok => exact h.of_state kept (completePaste_ok ok).2.1 (completePaste_changed ok)
  | drop ok => exact h.of_state kept (Machine.fileDrop_queued _ _ _ _ ok).1 (fileDrop_changed ok)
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

/-- What an entry with a budget did, from the machine that ran it. -/
theorem Run.budget (run : Run profile p cfg mode serialize m entries) {pre : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (last : entries = pre ++ [e]) :
    (∃ s, e.source? p cfg serialize = some s ∧ s.Kept ∧ m = (proceed profile p s mode).1 ∧
      (∀ out, e.report? = some out → out.processed = (proceed profile p s mode).2.processed) ∧
      (∃ out, e.report? = some out) ∧
      ∀ o, (∃ prior, Run profile p cfg mode serialize prior pre ∧ (Settled prior o → Settled s o)) ∨ pre = []) ∨
    (e.source? p cfg serialize = none ∧
      ∃ prior, Run profile p cfg mode serialize prior pre ∧ ∀ o, Settled prior o → Settled m o) := by
  cases run with
  | @start _ out ok =>
    obtain ⟨rfl,rfl⟩ : pre = [] ∧ e = ⟨none,.start out,m⟩ := by
      cases pre with
      | nil => exact ⟨rfl,(List.singleton_inj.mp last).symm⟩
      | cons x xs => simp at last
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (m,out) := Except.ok.inj ok
      refine .inl ⟨first,by simp only [Entry.source?,found]; rfl,seed_kept found,by rw [turn],?_,⟨_,rfl⟩,fun _ => .inr rfl⟩
      intro out' same
      cases same
      rw [turn]
  | @step prior _ i _ out before ok =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    obtain ⟨rest,t,errors,report,accepted,turn,same⟩ := advance_accepted ok
    refine .inl ⟨t,by simp only [Entry.source?,accepted]; rfl,(accept_admitted accepted).kept rest before.kept,by rw [turn],?_,⟨_,rfl⟩,
      fun o => .inl ⟨prior,before,fun h => h.accept rest accepted⟩⟩
    intro out' eq
    cases eq
    rw [turn,same]
  | @resume prior _ _ out before ok =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    refine .inl ⟨prior,rfl,before.kept,by rw [ok],?_,⟨_,rfl⟩,fun o => .inl ⟨prior,before,id⟩⟩
    intro out' eq
    cases eq
    rw [ok]
  | @host prior _ change _ before between =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    exact .inr ⟨rfl,prior,before,fun o h => h.between between⟩
  | rejected before _ =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp last
    exact .inr ⟨rfl,m,before,fun _ => id⟩

/-- After a view of a window, and as long as the program says nothing, the window waits for no new text. -/
private theorem Run.settled {o : Owner} {pre : List (Entry σ μ ε ρ lim)} {first : Entry σ μ ε ρ lim}
    {picture : Picture μ lim} (drawn : Did profile mode p cfg serialize o first (.drawn picture))
    (mid : List (Entry σ μ ε ρ lim)) :
    ∀ {m}, Run profile p cfg mode serialize m (pre ++ first :: mid) →
      (∀ d ∈ mid, Did profile mode p cfg serialize o d .kept ∧ Silent profile mode p cfg serialize d) → Settled m o := by
  induction size : mid.length generalizing mid with
  | zero =>
    cases List.eq_nil_of_length_eq_zero size
    intro m run _
    unfold Did at drawn
    rcases run.budget rfl with ⟨s,source,held,rfl,_⟩ | ⟨none_,_⟩
    · rw [source] at drawn
      exact drawn_settled held drawn
    · rw [none_] at drawn
      generalize c : Outcome.drawn picture = made at drawn
      cases drawn
      contradiction
  | succ n ih =>
    rcases List.eq_nil_or_concat mid with rfl | ⟨mid,d,rfl⟩ <;> try rw [List.concat_eq_append] at *
    · contradiction
    intro m run quiet
    obtain ⟨kept,silent⟩ := quiet d (by simp)
    have before {prior} (r : Run profile p cfg mode serialize prior (pre ++ first :: mid)) : Settled prior o :=
      ih mid (by simpa using size) r fun x mem => quiet x (by simp [mem])
    rcases run.budget (pre := pre ++ first :: mid) (e := d) (by simp) with ⟨s,source,_,rfl,report,⟨out,told⟩,from_⟩ | ⟨_,prior,r,move⟩
    · rcases from_ o with ⟨prior,r,move⟩ | no
      · unfold Did at kept
        unfold Silent at silent
        rw [source] at kept silent
        exact (proceed_settled (move (before r)) silent.1
          (silent.2.imp_right fun none_ => (report out told).symm.trans (none_ out told))).1 kept
      · simp at no
    · exact move o (before r)

/-- **No view replaces what was typed unless the program has said something since the last one.** -/
theorem Run.editor_kept {o : Owner} {pre mid : List (Entry σ μ ε ρ lim)} {first last : Entry σ μ ε ρ lim}
    {picture picture' : Picture μ lim} (run : Run profile p cfg mode serialize m (pre ++ first :: mid ++ [last]))
    (drawn : Did profile mode p cfg serialize o first (.drawn picture))
    (between : ∀ d ∈ mid, Did profile mode p cfg serialize o d .kept)
    (silent : ∀ d ∈ mid ++ [last], Silent profile mode p cfg serialize d)
    (again : Did profile mode p cfg serialize o last (.drawn picture')) :
    ∃ t x w, (last.source? p cfg serialize).bind (offered? profile mode p) = some t ∧ slot? p t o = some x ∧
      m.state.windows[o]? = some w ∧
      (w.host.route.focus = x.2.host.route.focus → x.2.host.route.Keeps w.host.route) := by
  have quiet := silent last (by simp)
  unfold Did at again
  unfold Silent at quiet
  rcases run.budget rfl with ⟨s,source,_,rfl,report,⟨out,told⟩,from_⟩ | ⟨none_,_⟩
  · rcases from_ o with ⟨prior,r,move⟩ | no
    · have held := move (Run.settled drawn mid r fun d mem => ⟨between d mem,silent d (by simp [mem])⟩)
      rw [source] at again quiet ⊢
      have all := (proceed_settled held quiet.1
        (quiet.2.imp_right fun none_ => (report out told).symm.trans (none_ out told))).2
      change Offered mode p o (offered? profile mode p s) _ at again
      change ∃ t x w, offered? profile mode p s = some t ∧ _
      generalize eq : offered? profile mode p s = given at again all
      cases again with
      | @turned t _ turned =>
        obtain ⟨x,slot,_⟩ := turned.picture
        obtain ⟨w,there,keeps⟩ := all t picture' x rfl turned slot
        exact ⟨t,x,w,rfl,slot,there,keeps⟩
    · simp at no
  · rw [none_] at again
    generalize c : Outcome.drawn picture' = made at again
    cases again
    contradiction

end LeanGtk.Windows.History
