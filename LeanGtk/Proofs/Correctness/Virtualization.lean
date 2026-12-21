import LeanGtk.Spec.Correctness.Virtualization

/-! # Virtual list and grid pixel equivalence (Plan.md §4.7 V-11) -/

namespace LeanGtk.Proofs

/-- Both renderers use identical coverage and destination pixels. The omitted
prefix and suffix are identity operations under the viewport clip. -/
theorem lazy_pixels : Spec.lazy_pixels := by
  intro l paint damage dst p
  rw [render_eq_denote _ _ _ p,render_eq_denote _ _ _ p,l.draw_eq]

end LeanGtk.Proofs
