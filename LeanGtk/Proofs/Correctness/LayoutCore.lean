import LeanGtk.Spec.Correctness.LayoutCore

/-! # Layout correctness for arbitrary policies (Plan.md §4.5 L-1, L-2, L-5, L-6, L-14) -/

namespace LeanGtk.Proofs

/-- Root size follows from the recursive layout certificate (L-1). -/
theorem layout_size : Spec.layout_size := by
  intro node e c
  cases layout_valid node e c with
  | intro size _ _ _ => exact size

/-- A failed bounds check contributes both the flag and its diagnostic (L-2). -/
theorem layout_containment : Spec.layout_containment := by
  intro node e c
  have valid := layout_valid node e c
  refine ⟨valid, ?_⟩
  cases valid with
  | intro _ inside _ _ =>
    intro p hp
    have h := inside p hp
    exact ⟨h.imp Placed.Fits.subset And.left, h.resolve_left⟩

/-- Cache identity is independent of the previous proposal (L-5). -/
theorem layout_cache : Spec.layout_cache := by
  intro node e c cache
  simp only [layoutCached_eq, and_self]

/-- Both counters follow the input tree's size (L-6). -/
theorem layout_linear : Spec.layout_linear := by
  intro node e c
  have h := layout_counts node e c
  exact ⟨h.1, Nat.le_of_eq h.2⟩

/-- The checked wrapper discharges the same obligations as a direct implementation (L-14). -/
theorem layout_custom : Spec.layout_custom := by
  constructor
  · intro α inst law a xs c
    exact ⟨LawfulLayout.size_within a xs c, LawfulLayout.children_inside a xs c,
      LawfulLayout.each_child_once a xs c⟩
  · intro α inst a xs c
    exact LayoutPlan.checked_sound _ _ _

end LeanGtk.Proofs
