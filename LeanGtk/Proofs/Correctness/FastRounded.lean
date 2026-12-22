import LeanGtk.Spec.Correctness.FastRounded

/-! # Analytic rounded coverage (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Count subpixel cells by intersecting two half-open intervals. -/
theorem fast_rounded_width : Spec.fast_rounded_width := FastRounded.width_eq

/-- Analytic sample sums and the single-row fallback produce identical masks. -/
theorem fast_rounded_fill : Spec.fast_rounded_fill := FastRounded.fill_eq

/-- Keep the original cubic geometry and radius clamping. -/
theorem fast_rounded : Spec.fast_rounded := FastRounded.rounded_eq

end LeanGtk.Proofs
