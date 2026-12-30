import LeanGtk.App.LoginTurn.Budget
import LeanGtk.App.HistoryOwners
import LeanGtk.App.Natures

/-! # What the publisher keeps in one window, drawn or not (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`Machine.Every` speaks about all windows with one claim. For a claim that follows the view on the screen this is too coarse:
a window that is not drawn keeps its old view, and only a drawn one has the views of the new declaration. Here it is said
for one window.

No running code uses this module. -/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {P : Handlers μ → Prop} {Q : μ → Prop} {R : Nature μ → Prop}

private theorem offered_every {w : WindowState μ lim} (h : Runtime.State.Every P Q w) (changed : Bool) :
    Runtime.State.Every P Q (offeredWindow changed w) := by
  unfold offeredWindow; split <;> exact ⟨⟨h.1.1,h.1.2⟩,h.2⟩

/-- **A window that was not drawn** keeps its view or has ended. Nothing is asked of the new declaration. -/
theorem paint_undrawn [Unicode.LineEndsAlone] {failed changed : Bool} {native : WindowKey → List (Sub μ)}
    {x : Slot μ × WindowState μ lim} (gives : ∀ h, P h → h.Gives Q) (h : Runtime.State.Every P Q x.2)
    (no : (paint .ordinary failed changed native x).published = false) :
    (paint .ordinary failed changed native x).Says P Q ∧
      ((paint .ordinary failed changed native x).state.host.route.root = none ∨
        (paint .ordinary failed changed native x).state.host.route.root = x.2.host.route.root) := by
  constructor
  · have eq : paint .ordinary failed changed native x =
        if failed then
          let kept := x.2.keepView
          {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
        else if changed || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome then
          Runtime.publishWindow .ordinary (offeredWindow changed x.2) x.1.window (native x.1.window.key)
        else {state := x.2} := rfl
    rw [eq] at no ⊢
    split
    · have kept := Runtime.keepView_says h
      exact ⟨⟨⟨⟨kept.1.1.1.1,kept.1.1.1.2⟩,kept.1.1.2⟩,kept.1.2⟩,kept.2⟩
    rename_i good
    rw [ite_eq_right good] at no
    split
    · rename_i due
      rw [ite_eq_left due] at no
      exact Runtime.publishWindow_undrawn .ordinary gives (offered_every h changed) _ _ no
    · exact ⟨h,by simp⟩
  · have shown := paint_kept _ _ _ _ x no
    unfold Runtime.Unpublished at shown
    split at shown
    · exact .inl shown.1
    · exact .inr shown.1.1

/-- **A window that was drawn** has the views of its declaration. -/
theorem paint_drawn [Unicode.LineEndsAlone] {failed changed : Bool} {native : WindowKey → List (Sub μ)}
    {x : Slot μ × WindowState μ lim} (silent : P {}) (gives : ∀ h, P h → h.Gives Q) (h : Runtime.State.Every P Q x.2)
    (scene : ∀ n ∈ x.1.window.content.nodes, n.Every P) (heard : ∀ y ∈ native x.1.window.key, y.Gives Q)
    (group : R {kind := .group}) (given : ∀ n ∈ x.1.window.content.nodes, n.Each R)
    (yes : (paint .ordinary failed changed native x).published = true) :
    (paint .ordinary failed changed native x).Says P Q ∧
      ∀ r, (paint .ordinary failed changed native x).state.host.route.root = some r → r.Each R := by
  have eq := paint_published _ _ _ _ x yes
  rw [eq] at yes ⊢
  refine ⟨Runtime.publishWindow_says silent gives (offered_every h changed) scene heard,fun r root => ?_⟩
  obtain ⟨_,f,a,built,made,shown,_⟩ := Runtime.publishWindow_installed _ _ _ _ yes
  rw [root] at shown
  cases shown
  have same := (offeredWindow changed x.2).framed_tree x.1.window
  rw [← same.1,← same.2] at built
  exact Runtime.DrawsWindow.natures (x := ⟨_,_,_⟩) ⟨_,⟨f,a,built,made,rfl⟩,rfl⟩ group given

/-- A window that ends shows nothing. -/
theorem shutdown_blank (w : WindowState μ lim) : (Runtime.shutdown w).state.host.route.root = none :=
  (Runtime.shutdown_shows w).1

/-- Each selected window has its place in the new roster. -/
theorem selection_live (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    ∀ x ∈ (selection p m).2.2.1.toList, (selection p m).2.1.state.live x.1.owner = true :=
  fun x mem => (decide_owners p m).live x mem

end LeanGtk.Windows.History
