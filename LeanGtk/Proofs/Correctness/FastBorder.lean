import LeanGtk.Spec.Correctness.FastBorder

/-! # Combined inward border coverage (Plan.md §4.3 R-6, R-7, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Two disjoint half-open intervals count each inside cell exactly once. -/
theorem fast_border_width : Spec.fast_border_width := FastBorder.width_eq

/-- The analytic and fallback rows preserve the complete even-odd mask. -/
theorem fast_border_fill : Spec.fast_border_fill := FastBorder.fill_eq

/-- The masked paint agrees with border denotation, including degenerate cases. -/
theorem fast_border_draw : Spec.fast_border_draw := FastBorder.draw_eq

end LeanGtk.Proofs
