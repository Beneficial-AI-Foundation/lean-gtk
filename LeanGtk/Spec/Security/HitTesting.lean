import LeanGtk.Event.HitTest

/-! # Pointer targeting of presented geometry (Plan.md §4.6 H-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The target has a complete chain of direct child edges back to the root. It is
hit-testable, visible, enabled and contains the point. Every ancestor permits
the event through all its clipping frames, including in animated geometry (H-1). -/
def hit_geometry : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool) (n : HitTarget μ lim), hitTest t p accept = some n →
    HitTarget.Route t n.node n.ancestors ∧ accept n.node.source ∧
    n.node.frame.contains p ∧ n.node.visibleFrame.contains p ∧ ¬n.node.visibleFrame.IsEmpty ∧
    ∀ a ∈ n.node :: n.ancestors,
      a.style.hidden = false ∧ a.style.disabled = false ∧
      a.source.props.hidden = false ∧ a.source.props.disabled = false ∧
      a.source.props.opacity ≠ 0 ∧ (a.box.clip = true → a.frame.contains p) ∧
      ∀ r, a.clip = some r → r.contains p

/-- PRIMARY SPEC
A hit is exactly the last eligible occurrence in the presented tree's paint
order. Nothing painted later can receive that event. A miss is equivalent to
every node failing the eligibility test (H-1). -/
def hit_topmost : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool),
    (∀ n, hitTest t p accept = some n ↔ n.Eligible accept p ∧
      ∃ before after, HitTarget.paintOrder t = before ++ n :: after ∧
        ∀ later ∈ after, ¬later.Eligible accept p) ∧
    (hitTest t p accept = none ↔ ∀ n ∈ HitTarget.paintOrder t, ¬n.Eligible accept p)

end LeanGtk.Spec
