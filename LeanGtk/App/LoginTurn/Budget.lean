import LeanGtk.App.LoginTurn.Stage
import LeanGtk.App.LoginTurn.Publish
import LeanGtk.App.Publication

/-! # One budget of a program without commands (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

A budget is an input with its messages (`staged`), the commands that wait, and perhaps a publication. If no command waits, the
second part changes nothing. So the machine after a budget is the one after the input or the one after a publication
(`proceed_split`). `published_window` says what each window is after a publication.

No running code uses this module. -/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- An input does not look at the declaration. -/
theorem staged_declared (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (ws : WindowSet μ) :
    staged profile .ordinary p {m with state.declared := ws} =
      ({(staged profile .ordinary p m).1 with state.declared := ws},(staged profile .ordinary p m).2) := by
  obtain ⟨state,todo⟩ := m
  unfold staged
  cases profile <;> dsimp only <;> first | unfold serve | unfold Restricted.stage
  all_goals
    dsimp only
    cases todo with
    | nil => rfl
    | cons x tail =>
      dsimp only
      cases state.windows[x.1]? <;> rfl

/-- The machine after a budget is the one after its input, or the one after a publication from there. -/
theorem proceed_split (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (none_ : (staged profile .ordinary p m).1.waiting = []) :
    let part := (staged profile .ordinary p m).1
    let next := (proceed profile p m .ordinary).1
    (next.state = part.state ∧ next.todo = part.todo ∧ next.waiting = [] ∧ next.changed = part.changed) ∨
    part.busy = false ∧ ∃ (t : Machine σ μ ε ρ lim) (out : Output μ ε), t.state = part.state ∧ t.todo = [] ∧ t.waiting = [] ∧ t.changed = part.changed ∧
      publicationIdle t = false ∧ next.state = (publication profile .ordinary p t out).1.state ∧
      next.todo = (publication profile .ordinary p t out).1.todo ∧ next.waiting = (publication profile .ordinary p t out).1.waiting := by
  intro part next
  have rest := proceed_state profile p m .ordinary
  revert rest
  unfold beforeOutput
  split
  · intro rest
    exact .inl ⟨rest.state,rest.todo,rest.waiting.trans none_,rest.changed⟩
  · rename_i done
    have empty : part.todo = [] := by simpa [Machine.busy] using done
    obtain ⟨t,eq,state,todo,waits,changed⟩ : ∃ t : Machine σ μ ε ρ lim, flushCommands profile (staged profile .ordinary p m).1
        (staged profile .ordinary p m).2 = (t,(staged profile .ordinary p m).2) ∧ t.state = part.state ∧
        t.todo = [] ∧ t.waiting = [] ∧ t.changed = part.changed :=
      ⟨_,flush_idle profile _ none_,rfl,empty,rfl,rfl⟩
    dsimp only
    rw [eq]
    dsimp only
    intro rest
    cases idle : publicationIdle t with
    | true =>
      have same := (publication_map profile .ordinary p t (staged profile .ordinary p m).2).2
      rw [idle,ite_eq_left rfl] at same
      rw [same] at rest
      exact .inl ⟨rest.state.trans state,rest.todo.trans (todo.trans empty.symm),rest.waiting.trans waits,rest.changed.trans changed⟩
    | false => exact .inr ⟨by simpa using done,t,_,state,todo,waits,changed,idle,rest.state,rest.todo,rest.waiting⟩

/-- The machine after the waiting commands, if there are none. -/
def flushed (m : Machine σ μ ε ρ lim) : Machine σ μ ε ρ lim := {m with pending := [],staged := [],weight := ⟨_,rfl⟩}

/-- **The middle of a turn without commands**: nothing while an input waits, and else a publication. -/
theorem beforeOutput_whole (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (part : Machine σ μ ε ρ lim × Output μ ε)
    (none_ : part.1.waiting = []) :
    beforeOutput profile .ordinary p part =
      if part.1.busy then part else publication profile .ordinary p (flushed part.1) part.2 := by
  unfold beforeOutput
  rw [flush_idle profile _ none_]
  rfl

/-- A publication that has nothing to do. -/
theorem publication_still (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε)
    (idle : publicationIdle t = true) : publication profile .ordinary p t out = (t,out) := by
  have same := (publication_map profile .ordinary p t out).2
  rwa [idle,ite_eq_left rfl] at same

/-- **Each window after a publication** is one that the publisher selected, or one that ended with messages left. -/
theorem published_window (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε)
    (busy : publicationIdle t = false) :
    let next := (publication profile .ordinary p t out).1
    next.state.roster = (selection p t).2.1.state ∧ ∀ (o : Owner) v, next.state.windows[o]? = some v →
      (∃ x, slot? p t o = some x ∧ v = (post .ordinary p t x).state) ∨
      (∃ w, t.state.windows[o]? = some w ∧ v = (Runtime.shutdown w).state) := by
  intro next
  have result := (publication_map profile .ordinary p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨roster,b,windows⟩ := result
  refine ⟨roster,fun o v here => ?_⟩
  rw [windows,posted_lookup] at here
  change (match slot? p t o with | some x => some (post .ordinary p t x).state | none => _) = _ at here
  cases found : slot? p t o with
  | some x => rw [found] at here; cases here; exact .inl ⟨x,rfl,rfl⟩
  | none =>
    rw [found] at here
    dsimp only at here
    split at here
    · obtain ⟨w,old,eq,_⟩ := departure_ledger _ _ _ here
      exact .inr ⟨w,old,eq⟩
    · cases here

/-- **After a budget a new model is declared, or an input still waits.** -/
theorem proceed_declared (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (none_ : (staged profile .ordinary p m).1.waiting = []) (rest : (proceed profile p m .ordinary).1.busy = false) :
    (proceed profile p m .ordinary).1.changed = false := by
  have next := proceed_state profile p m .ordinary
  revert next
  unfold beforeOutput
  split
  · rename_i busy
    intro next
    have : (proceed profile p m .ordinary).1.busy = (staged profile .ordinary p m).1.busy := by unfold Machine.busy; rw [next.todo]
    rw [this,busy] at rest
    cases rest
  · obtain ⟨t,eq,waits⟩ : ∃ t : Machine σ μ ε ρ lim, flushCommands profile (staged profile .ordinary p m).1
        (staged profile .ordinary p m).2 = (t,(staged profile .ordinary p m).2) ∧ t.waiting = [] := ⟨_,flush_idle profile _ none_,rfl⟩
    rw [eq]
    dsimp only
    intro next
    rw [next.changed]
    cases idle : publicationIdle t with
    | true =>
      have same := (publication_map profile .ordinary p t (staged profile .ordinary p m).2).2
      rw [idle,ite_eq_left rfl] at same
      rw [same]
      exact (publicationIdle_calm idle).1
    | false => rw [publication_whole _ _ _ _ _ waits idle]

end LeanGtk.Windows.History
