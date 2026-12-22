import LeanGtk.Spec.Correctness.FastFilters

/-! # PNG filter equality (Plan.md §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- The lookup predictors and all row dispatch cases preserve the actual decoder. -/
theorem fast_filters_unfilter : Spec.fast_filters_unfilter :=
  Png.FastFilters.unfilter_eq

end LeanGtk.Proofs
