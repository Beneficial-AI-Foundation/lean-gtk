import LeanGtk.App.Publication

/-! # What each view on the screen is (Plan.md §4.6 H-1, review/PLAN.md §4b.kind)

The tree that a window presents was made from windows that the program declared. On the way a view gets an identity, a
state, a place and perhaps moving colours. Its `Nature` stays: its kind, its text of several lines, its role and its
handlers. So what is true for the nature of each view that the program can declare is true for each view on the
screen, in every run (`Run.natures`).

`App/Origin.lean` has the same for the handlers alone, but for claims that depend on the model and for messages. Here
one claim holds for all models.

No running code uses this module.
-/

namespace LeanGtk

open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {R : Nature μ → Prop}

/-- Every view of these windows has a nature with this property. -/
def Natures (R : Nature μ → Prop) (ws : WindowSet μ) : Prop :=
  ∀ w ∈ ws.windows, ∀ n ∈ w.content.nodes, n.Each R

/-- A drawn window has the natures of its declaration. The group stands for the view around several views without one. -/
theorem Runtime.DrawsWindow.natures {s : State Unit μ lim} {w : WindowSpec μ} {subs : List (Sub μ)}
    {x : Presented.Picture μ lim} (h : DrawsWindow .ordinary s w subs x) (group : R {kind := .group})
    (given : ∀ n ∈ w.content.nodes, n.Each R) : x.root.Each R := by
  obtain ⟨_,⟨f,a,built,made,rfl⟩,rfl⟩ := h
  have views := Snapshot.buildWith_each group _ _ _ _ f given built
  have whole := State.prepare_each made views.2
  dsimp only [State.bounded]
  split
  · exact guardRoot_each _ _ whole
  · exact whole

namespace Windows.History

variable {profile : Option Restricted.Profile} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
  {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}

private def Fine (R : Nature μ → Prop) (m : Machine σ μ ε ρ lim) (last : Presented.Screen μ lim) : Prop :=
  Natures R m.state.declared ∧ ∀ v, last.last? = some v → v.root.Each R

private theorem proceed_natures (group : R {kind := .group})
    (shows_ : ∀ s scale ws, p.windows s lim scale = .ok ws → Natures R ws) {o : Owner} {last : Presented.Screen μ lim}
    (old : Fine R m last) {c : Presented.Outcome μ lim}
    (did : Offered .ordinary p o (offered? profile .ordinary p m) c) :
    Fine R (proceed profile p m .ordinary).1 (c.next last) := by
  have state := (proceed_state profile p m .ordinary).state
  have input := stage_declared profile .ordinary p m
  have ran := (issue_history profile (staged profile .ordinary p m).1 (staged profile .ordinary p m).2).declared
  have before : Natures R (flushCommands profile (staged profile .ordinary p m).1
      (staged profile .ordinary p m).2).1.state.declared := by rw [ran,input]; exact old.1
  have chosen : ∀ t : Machine σ μ ε ρ lim, Natures R t.state.declared → Natures R (selection p t).1 := by
    intro t was
    rcases (selection_declared p t).2 with new | same
    · exact shows_ _ _ _ new
    · rw [same]; exact was
  refine ⟨?_,?_⟩
  · rw [state]
    unfold beforeOutput
    split
    · rw [input]; exact old.1
    · rcases publication_declared profile .ordinary p _ _ with same | new
      · rw [same]; exact before
      · rw [new]; exact chosen _ before
  · unfold offered? at did
    dsimp only at did
    generalize (flushCommands profile (staged profile .ordinary p m).1 (staged profile .ordinary p m).2).1 = t
      at did before
    intro v shown
    cases c with
    | kept => exact old.2 v shown
    | withdrawn | ended => cases shown
    | drawn x =>
      cases shown
      split at did
      · cases did
      split at did
      · cases did
      cases did with
      | turned turned =>
        obtain ⟨slot,found,_,draws⟩ := turned.picture
        exact draws.natures group (chosen t before _ ((selection_declared p t).1 _ (paintedSlot_mem found).1))

private theorem Between.declared {n : Machine σ μ ε ρ lim} {change : Change μ lim} (h : Between m change n) :
    n.state.declared = m.state.declared := by
  cases h with
  | clipboard ok => rw [(completeClipboard_ok ok).2.1]
  | paste ok => rw [(completePaste_ok ok).2.1]
  | drop ok => rw [(Machine.fileDrop_queued _ _ _ _ ok).1]
  | drive | discard | interrupt => rfl

private theorem split {mode : Runtime.Mode μ} {o : Owner} {e : Entry σ μ ε ρ lim} {last : Presented.Screen μ lim}
    (replay : Last profile mode p cfg serialize o (entries ++ [e]) last) :
    ∃ a c, Last profile mode p cfg serialize o entries a ∧ Did profile mode p cfg serialize o e c ∧
      last = c.next a := by
  generalize same : entries ++ [e] = es at replay
  cases replay with
  | nil => simp at same
  | snoc prior did =>
    obtain ⟨rfl,one⟩ := List.append_inj' same rfl
    cases one
    exact ⟨_,_,prior,did,rfl⟩

/-- **Every view on the screen has a nature that the program declared**, in each window of each machine that a run
reaches. -/
theorem Run.natures (run : Run profile p cfg .ordinary serialize m entries) (group : R {kind := .group})
    (shows_ : ∀ s scale ws, p.windows s lim scale = .ok ws → Natures R ws) {o : Owner} {w : WindowState μ lim}
    (here : m.state.windows[o]? = some w) {r : LaidOut μ lim} (root : w.host.route.root = some r) : r.Each R := by
  have all : ∀ last, Last profile .ordinary p cfg serialize o entries last → Fine R m last := by
    clear here root
    induction run with
    | @start n out ok =>
      intro last replay
      obtain ⟨a,c,prior,did,rfl⟩ := split (entries := []) replay
      cases Last.unique prior .nil
      rw [launch_seed] at ok
      cases found : seed p cfg serialize with
      | error => rw [found] at ok; contradiction
      | ok first =>
        rw [found] at ok
        have turn : proceed profile p first .ordinary = (n,out) := Except.ok.inj ok
        simp only [Did,Entry.source?,found] at did
        have := proceed_natures (last := .blank) group shows_
          ⟨shows_ _ _ _ (seed_declared found),fun _ no => (nomatch no)⟩ did
        rwa [turn] at this
    | @step _ _ i next out before ok ih =>
      intro last replay
      obtain ⟨a,c,prior,did,rfl⟩ := split replay
      obtain ⟨_,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
      simp only [Did,Entry.source?,accepted] at did
      have old := ih a prior
      have := proceed_natures (last := a) group shows_
        ⟨by rw [(accept_admitted accepted).declared]; exact old.1,old.2⟩ did
      rwa [turn] at this
    | @resume _ _ next out before ok ih =>
      intro last replay
      obtain ⟨a,c,prior,did,rfl⟩ := split replay
      have := proceed_natures group shows_ (ih a prior) did
      rwa [ok] at this
    | host before between ih =>
      intro last replay
      obtain ⟨a,c,prior,did,rfl⟩ := split replay
      cases did
      exact ⟨by rw [between.declared]; exact (ih a prior).1,(ih a prior).2⟩
    | rejected _ _ ih =>
      intro last replay
      obtain ⟨a,c,prior,did,rfl⟩ := split replay
      cases did
      exact ih a prior
  obtain ⟨last,replay,holds⟩ := run.window_presented here
  rw [holds.1] at root
  obtain ⟨v,shown,rfl⟩ := Option.map_eq_some_iff.mp root
  exact (all last replay).2 v shown

end Windows.History
end LeanGtk
