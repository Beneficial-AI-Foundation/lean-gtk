import LeanGtk.Spec.Correctness.Frames

/-! # Content box containment (Plan.md §4.5 L-11) -/

namespace LeanGtk.Proofs

/-- Normalization preserves each reservation independently of the others (L-11). -/
theorem frame_insets : Spec.frame_insets := by
  intro p bounds
  exact ⟨p.padding.nonneg _, p.border.nonneg _, p.safeArea.nonneg _,
    p.nonneg, p.content_subset bounds⟩

/-- The placed child stays within the actual resolved insets (L-11). -/
theorem frame_placement : Spec.frame_placement := by
  intro p x c
  dsimp only
  simp [Layout.layout, LayoutPlan.checked, Box.constrain, Box.bounds, Box.w, Box.h]
  exact fun b ok => p.child_fits c b ok

end LeanGtk.Proofs
