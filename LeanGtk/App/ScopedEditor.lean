import LeanGtk.App.EditorRenewed
import LeanGtk.App.Origin
import LeanGtk.App.ScopedPresented

/-! # The editors of an application with a grant for each clipboard transfer
(Plan.md §4.6 H-5, H-10, §4.9 X-6; review/PLAN.md §4b.stale, §4b.line)

A restricted application on X11 has its own budgets and its own history, `Trail`. Its budgets begin with another input part
(`stageMachine`) and end with a decision about the pending grant. Both change only the ticket of a field that waits for a
paste, so `Trail.flow` says that this history is a `History.Flow`, and what `EditorHistory` and `EditorRenewed` prove for that
holds here. For the text of a field of one line, `Trail.lawful` repeats the induction of `Origin` for this history, with nothing
asked of the messages.

No running code uses this module. -/

namespace LeanGtk.Windows.Restricted.Scoped
open WindowRoster History Presented

variable {σ μ ε ρ : Type} {lim : Limits} {cfg : Profile} {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
  {mode : Runtime.Mode μ} {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}

/-- The input part of a scoped budget is an input part like the others. -/
theorem stageMachine_intake (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) :
    Intake mode m (stageMachine cfg p m mode) :=
  (staged_intake (some (commands cfg)) mode p m).keeps (stageMachine_keeps cfg p m mode) (stageMachine_processed cfg p m mode)

/-- Every history of a scoped application is one of budgets with this input part. -/
theorem Trail.flow (run : Trail cfg p rc config mode m entries) :
    Flow (some (commands cfg)) mode p rc true (fun m => stageMachine cfg p m mode) m entries := by
  have told (s : Machine σ μ ε ρ lim) : (resumeMachine cfg p s mode).2.processed = (stageMachine cfg p s mode).2.processed :=
    (resumeMachine_processed cfg p s mode).trans (after_processed ..)
  induction run with
  | @start m out ok =>
    obtain ⟨first,found,same,_,rfl⟩ := startMachine_budget ok
    exact .start found (by simp only [Entry.source?,found]; rfl) ⟨_,rfl,told first⟩
      ((resumeMachine_budget cfg p first mode).1.trans same)
  | @step m n entries i out _ ok ih =>
    obtain ⟨rest,u,errors,got,rfl,rfl⟩ := stepMachine_exact ok
    exact .turn ih (.inr ⟨rest,i,errors,got⟩) (by simp only [Entry.source?,got]; rfl) ⟨_,rfl,told u⟩
      (resumeMachine_budget cfg p u mode).1
  | @resume m n entries out _ ok ih =>
    have budget := (resumeMachine_budget cfg p m mode).1
    have said := told m
    rw [ok] at budget said
    exact .turn ih (.inl rfl) rfl ⟨_,rfl,said⟩ budget
  | host _ same _ _ ih => exact .quiet ih same
  | interrupt _ change ih => exact .change ih rfl change

/-- What one entry of a scoped history says about the texts of the program: nothing (`History.Silent`). -/
def Trail.Silent (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim)
    (e : Entry σ μ ε ρ lim) : Prop :=
  (∀ t, (e.source? p rc true).bind (Trail.offered? cfg mode p) = some t → remodelled p t = false) ∧
    (mode.application = id ∨ ∀ out, e.report? = some out → out.processed = [])

/-! ## The text of a field of one line -/

/-- What the origin of messages says about the editors, when nothing is asked of the messages. -/
private abbrev Lawful (m : Machine σ μ ε ρ lim) : Prop := m.Every (fun _ _ => True) fun _ _ => True

/-- What the host may change between two budgets is no part of it. -/
private theorem lawful_keeps {n : Machine σ μ ε ρ lim} (h : Lawful m) (same : Keeps m n) : Lawful n := by
  refine ⟨fun o w new => ?_,fun x _ => x.2.gives_anything,fun x _ => x.2.gives_anything,by rw [same.declared]; exact h.declared,
    fun o => by rw [same.global]; exact h.global o,fun x _ _ => x.gives_anything,fun _ => Route.Config.gives_anything _⟩
  obtain ⟨v,old,eq⟩ := same.window new
  have own := h.windows o v old
  have blind : Runtime.State.Every (fun _ => True) (fun _ => True) (unticketed v) :=
    ⟨⟨⟨own.1.1.1,own.1.1.2⟩,own.1.2⟩,own.2⟩
  rw [← eq] at blind
  exact ⟨⟨⟨blind.1.1.1,blind.1.1.2⟩,blind.1.2⟩,blind.2⟩

private theorem Trail.lawful [Unicode.LineEndsAlone] (run : Trail cfg p rc config .ordinary m entries) : Lawful m := by
  -- One budget, with its input part.
  have go (s : Machine σ μ ε ρ lim) (h : Lawful s) : Lawful (resumeMachine cfg p s .ordinary).1 := by
    have input : Lawful (staged (some (commands cfg)) .ordinary p s).1 :=
      (stage_every (p.tells_anything.answers s.state.model) (p.tells_anything.handlers s.state.model) h (some (commands cfg))).1
    have part := lawful_keeps input (stageMachine_keeps cfg p s .ordinary)
    exact lawful_keeps (after_every (profile := some (commands cfg)) p.tells_anything part).2
      (resumeMachine_budget cfg p s .ordinary).1
  induction run with
  | @start m out ok =>
    obtain ⟨first,found,same,_⟩ := startMachine_budget ok
    have own := (seed_every (P := fun _ _ => True) (Q := fun _ _ => True) (fun _ => Route.Config.gives_anything _)
      (fun c _ _ => c.gives_anything) (p.tells_anything.shows_ _) found).1
    exact lawful_keeps (go first own) same
  | step _ ok ih =>
    obtain ⟨_,u,_,got,rfl,_⟩ := stepMachine_exact ok
    exact go u (accept_every (p.tells_anything.handlers u.state.model) got (by cases ‹Input μ ρ› <;> exact trivial) ih)
  | resume _ ok ih =>
    have := go _ ih
    rwa [ok] at this
  | host _ same _ _ ih => exact lawful_keeps ih same
  | interrupt before change ih =>
    exact change.every (p.tells_anything.handlers p.init.1) (fun _ _ _ => trivial) ih

/-- **The text of a field of one line has no line end**, now and in each step of its undo history, in every window of every
machine that a scoped history reaches. -/
theorem Trail.lined [Unicode.LineEndsAlone] (run : Trail cfg p rc config .ordinary m entries) {o : Owner}
    {w : WindowState μ lim} (here : m.state.windows[o]? = some w) {ed : Route.Editor lim}
    (editor : w.host.route.editor = some ed) : ed.input.history.Lined :=
  (run.lawful.windows o w here).1.1.1.2.2.2.2.2.2 ed editor

/-- **An editor of one line has a view with the keyboard**, in every window of every machine that a scoped history reaches. -/
theorem Trail.seated [Unicode.LineEndsAlone] (run : Trail cfg p rc config .ordinary m entries) {o : Owner}
    {w : WindowState μ lim} (here : m.state.windows[o]? = some w) : w.host.route.Seated := (run.lawful.windows o w here).1.1.2

end LeanGtk.Windows.Restricted.Scoped
