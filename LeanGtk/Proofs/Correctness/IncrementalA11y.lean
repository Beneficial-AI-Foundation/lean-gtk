import LeanGtk.Spec.Correctness.IncrementalA11y

/-! # Accessibility updates preserve full derivation (Plan.md §4.9 X-1, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs
open A11y.Diff

/-- Each cached row changes only its focus flag. -/
theorem incrementalA11y_focus : Spec.incrementalA11y_focus := @refocus_eq

/-- The splice preserves both shared ends and replaces the exact changed middle. -/
theorem incrementalA11y_update : Spec.incrementalA11y_update := by
  intro μ lim root focus policy children current old
  have eq : (assemble root focus policy children current).tree = A11y.derive root focus policy :=
    (assemble root focus policy children current).correct
  exact ⟨eq, (apply_between ..).trans eq⟩

end LeanGtk.Proofs
