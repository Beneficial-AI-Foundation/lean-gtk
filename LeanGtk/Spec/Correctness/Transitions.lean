import LeanGtk.Tree.Transition
import LeanGtk.Event.Focus
import LeanGtk.Event.HitTest

/-! # Detached removal visuals (Plan.md §4.8 A-8) -/

namespace LeanGtk.Spec
open Transitions

/-- PRIMARY SPEC
A-8. A leaving visual cannot contribute identities, hits, keyboard focus or
accessibility entries. Erasing all ghosts leaves those observations unchanged.
Every identity in the presented tree belongs to the current live tree. -/
def transition_isolation : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : State) (src : Source μ lim) (time : Nat) (reduce : Bool),
    let live := s.live src time reduce
    let clean := ({s with ghosts := #[]} : State).live src time reduce
    (∀ path, (live.locate path).map LaidOut.id = (src.root.locate path).map LaidOut.id) ∧
    (∀ p accept, hitTest live p accept = hitTest clean p accept) ∧
    (∀ accept, Focus.Scope.ofTree live accept = Focus.Scope.ofTree clean accept) ∧
    (∀ focus policy, A11y.derive live focus policy = A11y.derive clean focus policy)

/-- PRIMARY SPEC
A-8. Pruning retains exactly the active ghosts before their deadlines. An
expired outgoing layer cannot draw or affect the full composite even if a
caller has not pruned it yet. -/
def transition_deadline : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : State) (src : Source μ lim) (time : Nat) (reduce : Bool)
    (g : Ghost) (viewport : IRect),
    (g ∈ (s.advance time reduce).ghosts ↔ reduce = false ∧ g ∈ s.ghosts ∧
      g.motion.timeline.duration ≠ 0 ∧ time < g.motion.timeline.deadline) ∧
    (g.motion.timeline.deadline ≤ time → g.draw time src.scale = none ∧
      ({s with ghosts := s.ghosts.push g} : State).paint src time viewport reduce =
        s.paint src time viewport reduce)

/-- PRIMARY SPEC
A-8, X-7, S-7. Global reduce motion clears every track at commit. Any
successful lifetime diff, including overlapping removals, respects the
combined node budget. -/
def transition_commit : Prop :=
  ∀ (μ : Type) (lim : Limits) (old current : Source μ lim) (prior : State) time request,
    update old current prior time request true = .ok {} ∧
    ∀ reduce out, update old current prior time request reduce = .ok out →
      out.incoming.size + out.ghosts.size ≤ lim.nodes

end LeanGtk.Spec
