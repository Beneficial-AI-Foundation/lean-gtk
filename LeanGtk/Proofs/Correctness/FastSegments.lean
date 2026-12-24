import LeanGtk.Spec.Correctness.FastSegments

/-! # Fused segment generation preserves UAX #14 cuts (Plan.md §4.4 T-4, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Induction over the remaining input relates the two reversed packing states. -/
theorem fastSegments_eq : Spec.fastSegments_eq :=
  LineBreak.segmentsBy_eq_fast

/-- Reuse the complete contextual cut and partition guarantees. -/
theorem fastSegments_context : Spec.fastSegments_context := by
  intro α text xs
  rw [← LineBreak.segmentsBy_eq_fast]
  exact ⟨LineBreak.segmentsBy_spec _ _, LineBreak.segmentsBy_flatten _ _⟩

end LeanGtk.Proofs
