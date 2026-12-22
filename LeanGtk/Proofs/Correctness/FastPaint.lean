import LeanGtk.Spec.Correctness.FastPaint

/-! # Exact gradient tables (Plan.md §4.3, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- The forward stop cursor and signed fallback preserve the full ramp. -/
theorem fast_paint_table : Spec.fast_paint_table :=
  fun xs => ⟨FastPaint.table_size xs, FastPaint.lookup_eq xs⟩

/-- Affine composition and table lookup preserve every sample. -/
theorem fast_paint_sample : Spec.fast_paint_sample := FastPaint.sample_eq

end LeanGtk.Proofs
