import LeanGtk.Spec.Correctness.TransitionRuntime

/-! # Installed transition frames (Plan.md §4.8 A-5, A-7, A-8, §4.9 X-7) -/

namespace LeanGtk.Proofs
open LeanGtk.Runtime

/-- Focus command execution and lifecycle changes use only the live sample. -/
theorem transition_runtime_isolation : Spec.transition_runtime_isolation := by
  intro σ μ ε ρ lim mode p s e cs w
  intro n out
  intro published
  obtain ⟨_,target,a,_,prepared,_,layers,root,scope,session,_⟩ :=
    step_snapshot mode p s e cs published
  refine ⟨target,a,prepared,layers,root,scope.trans (Focus.Scope.ofTree_drawn ..),session,?_⟩
  have installed : n.host.route.root =
      some (a.frame w.state).layout.root := root
  unfold State.accessibility
  rw [installed]
  exact congrArg some (A11y.derive_drawn ..)

private theorem armed (s : WindowAnimation.State) (clock : Scheduler.Clock) (t : Transitions.State) :
    let next := s.armAll clock t
    next.clock.lastFrame.isSome = Scheduler.running next.clock (next.allDeadlines t) := by
  let atClock := {s with clock}
  change (clock.arm (Scheduler.running clock (atClock.allDeadlines t))).lastFrame.isSome =
    Scheduler.running clock (atClock.allDeadlines t)
  unfold Scheduler.Clock.arm
  cases Scheduler.running clock (atClock.allDeadlines t) <;> cases clock.lastFrame <;> rfl

/-- Pruning and arming agree on the timestamp even if matched tracks ended earlier. -/
theorem transition_runtime_deadline : Spec.transition_runtime_deadline := by
  intro σ μ ε ρ lim mode p s e cs w
  intro n out
  intro published
  obtain ⟨_,target,a,_,prepared,animation,layers,_⟩ := step_snapshot mode p s e cs published
  have staged := (w.state.prepare_ok target a prepared).2.2.2.1
  have h := w.state.stageTransitions_ok _ _ staged
  change n.animation = a.animation w.state at animation
  change n.transitions = a.layers at layers
  rw [animation,layers]
  exact ⟨h.2,h.1,armed {a.base.state with scroll := a.scroll.state, controls := a.controls.state} w.state.animation.clock a.layers⟩

/-- Expired paint is inert even if a stale reference survives outside the window. -/
theorem transition_runtime_composite : Spec.transition_runtime_composite := by
  intro σ μ ε ρ lim mode p s e cs w
  intro n out
  intro published
  obtain ⟨_,target,a,_,prepared,animation,layers,_,_,_,_,_,b,front,cache,pixels,_⟩ :=
    step_snapshot mode p s e cs published
  refine ⟨target,a,b,prepared,layers,front,cache,pixels,?_⟩
  change n.animation = a.animation w.state at animation
  change n.transitions = a.layers at layers
  rw [animation,layers]
  intro g h
  exact (a.layers.paint_expired _ _ _ _ g h).trans (w.state.prepare_ok target a prepared).2.2.2.2

end LeanGtk.Proofs
