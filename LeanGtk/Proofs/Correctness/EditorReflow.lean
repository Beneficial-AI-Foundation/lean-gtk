import LeanGtk.Spec.Correctness.EditorReflow

/-! # Fused editor reflow (Plan.md §4.12 P-1, P-3, §8.3 S5) -/

namespace LeanGtk.Proofs

/-- Resizing preserves the buffer used for the text match. The selected
endpoint supersedes the intermediate caret and scroll. -/
theorem editor_reflow : Spec.editor_reflow := EditorVisual.reflow_eq_fast

/-- The prepared layout supplies the exact paragraph at matching width. -/
theorem editor_reflow_prepared : Spec.editor_reflow_prepared :=
  fun visual e size => EditorVisual.reflow_prepared_eq visual e size

end LeanGtk.Proofs
