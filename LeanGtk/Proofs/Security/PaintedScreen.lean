import LeanGtk.Spec.Security.PaintedScreen
import LeanGtk.Proofs.Stability.TreeDepth

/-! # Every tree on the screen knows its picture (Plan.md §4.6 H-4, H-8) -/

namespace LeanGtk.Proofs
open Presented Windows.Restricted

private theorem draws {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {s : Runtime.State σ μ lim} {x : Picture μ lim} (h : Runtime.Draws mode p s x) : x.root.composition.isSome := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

private theorem draws_window {μ : Type} {lim : Limits} {mode : Runtime.Mode μ} {s : Runtime.State Unit μ lim}
    {w : WindowSpec μ} {subs : List (Sub μ)} {x : Picture μ lim} (h : Runtime.DrawsWindow mode s w subs x) :
    x.root.composition.isSome := by
  obtain ⟨content,made,rfl⟩ := h
  have some_ := draws made
  dsimp only [Runtime.State.bounded]
  split
  · simpa only [Runtime.guardRoot,Option.isSome_map] using some_
  · exact some_

/-- Every shown view is a drawn one (`Replay.last` and the witnesses of the last publication), and a drawn tree carries the
composition by definition (`Runtime.Prepared.frame`). -/
theorem screen_composed : Spec.screen_composed := by
  intro σ μ ε ρ lim p cfg mode composed
  have single (entries) (v : Presented.View μ lim) (last : Runtime.History.Last mode p entries (.shown v)) : v.root.composition.isSome := by
    obtain ⟨_,_,_,_,_,_,did,_⟩ := last.last rfl
    unfold Runtime.History.Did at did
    cases did with
    | drawn _ made => exact draws made
  have held {screen : Screen μ lim} {r : Route.State μ lim SecureAction.State} (holds : screen.Holds r)
      (all : ∀ v, screen = .shown v → v.root.composition.isSome) : composed r := by
    intro root same
    rw [holds.1] at same
    cases screen <;> cases same
    exact all _ rfl
  obtain ⟨_,embed,headless,_,x11,_⟩ := route_last_publication_hosts p cfg mode
  refine ⟨single,fun profile serialize o entries v last => ?_,fun profile o entries v last => ?_,fun entries v last => ?_,
    fun m kept o w stored root same => ?_,fun running rt waiting left h root same => ?_,
    fun model initial s log calls => ?_,fun m calls => ?_,fun config s reports rt calls stored => ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ :=
      (last_publication_witness profile p cfg mode serialize o entries _ last).2 v rfl
    exact draws_window made
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ := (scoped_publication_witness profile p cfg mode o entries _ last).2 v rfl
    exact draws_window made
  · obtain ⟨_,_,_,_,_,_,did,_⟩ := last.last rfl
    unfold Runtime.Native.Did at did
    cases did with
    | drawn _ made => exact draws made
  · obtain ⟨_,_,_,_,_,made,rfl⟩ := window_on_screen kept stored same
    exact draws_window made
  · obtain ⟨_,_,_,made,rfl⟩ := native_on_screen h same
    exact draws made
  · obtain ⟨_,_,_,_,last,holds⟩ := embed model initial s log calls
    refine held holds fun v eq => ?_
    subst eq
    obtain ⟨_,_,_,_,_,_,did,_⟩ := last.last rfl
    unfold Runtime.History.Did at did
    cases did with
    | drawn _ made => exact draws made
  · obtain ⟨_,_,_,_,last,holds⟩ := headless m calls
    exact held holds fun v eq => single _ v (eq ▸ last)
  · obtain ⟨_,_,_,_,_,_,last,holds⟩ := x11 config s reports rt calls stored
    exact held holds fun v eq => single _ v (eq ▸ last)

end LeanGtk.Proofs
