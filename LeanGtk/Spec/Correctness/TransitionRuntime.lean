import LeanGtk.App.Runtime

/-! # Transitions at runtime publication (Plan.md §4.8 A-5, A-7, A-8, §4.9 X-7) -/

namespace LeanGtk.Spec
open LeanGtk.Runtime

/-- PRIMARY SPEC
A-8. On an actual publication, removing every retiring layer leaves the
installed hit-test tree, focus scope, lifetime roster and accessible tree
unchanged. These all use the entering sample of the current live tree. The
tree at the router also carries the composition of the picture, with the
retiring layers. Only the check of protected views reads it (`secure_unpainted`). -/
def transition_runtime_isolation : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let w := update mode p s (receiveInput p s e) cs e
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    out.published →
      ∃ (target : Snapshot.Frame σ μ ε lim), ∃ a, w.state.prepare target = .ok a ∧ n.transitions = a.layers ∧
        let live := ({a.layers with ghosts := #[]} : Transitions.State).live
          (a.source w.state.cfg.context) w.state.animation.clock.animation w.state.animation.forceReduce
        n.host.route.root = some {live with composition := some a.composition} ∧
        n.host.route.scope = Focus.Scope.ofTree live
          (Host.routing w.state.cfg.host (p.subscriptions w.state.model)).focusable ∧
        n.host.route.session = (Lifecycle.step w.state.host.route.session (some live.source)).1 ∧
        n.accessibility = some (A11y.derive live n.host.route.focus n.accessibilityPolicy)

/-- PRIMARY SPEC
A-8, A-5 and X-7. Every committed retirement ends strictly after the
presented time. Host reduction clears both lists. The presentation clock
stays armed exactly while a matched channel, transition, control or scroll needs it. -/
def transition_runtime_deadline : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let w := update mode p s (receiveInput p s e) cs e
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    out.published →
      (∀ g ∈ n.transitions.ghosts, n.animation.clock.animation < g.motion.timeline.deadline) ∧
      (w.state.animation.forceReduce = true → n.transitions = {}) ∧
      n.animation.clock.lastFrame.isSome =
        Scheduler.running n.animation.clock (n.animation.allDeadlines n.transitions)

/-- PRIMARY SPEC
A-7 and A-8. The front pixels use the validated composite at the current
time, independent of any already expired layer. Future capture stores the
unflattened presentation and its incoming transforms separately. -/
def transition_runtime_composite : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let w := update mode p s (receiveInput p s e) cs e
    let n := (stepWith mode p s e cs).1
    let out := (stepWith mode p s e cs).2
    out.published →
      ∃ (target : Snapshot.Frame σ μ ε lim), ∃ a b, w.state.prepare target = .ok a ∧ n.transitions = a.layers ∧
        n.front = some b ∧ b.capture = a.capture w.state ∧
        b.surface = Presentation.fresh w.state.cfg.target a.painted.displayList ∧
        ∀ g : Transitions.Ghost, g.motion.timeline.deadline ≤ n.animation.clock.animation →
          ({n.transitions with ghosts := n.transitions.ghosts.push g} : Transitions.State).paint
            (a.source w.state.cfg.context) n.animation.clock.animation w.state.viewport
            w.state.animation.forceReduce = .ok a.painted

end LeanGtk.Spec
