import LeanGtk.Spec.Correctness.IncrementalText

/-! # Hard-line checkpoint coherence (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Proofs

/-- The completed lines compose with the fresh suffix at the forced break. -/
theorem incremental_text_layout : Spec.incremental_text_layout :=
  fun old run style => TextRelayout.layout_eq old run style

end LeanGtk.Proofs
