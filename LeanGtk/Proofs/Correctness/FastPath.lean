import LeanGtk.Spec.Correctness.FastPath

/-! # Integer stroker refinement (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- The forward differences preserve both subdivision and final stroke geometry. -/
theorem fast_path_stroke : Spec.fast_path_stroke :=
  ⟨Raster.FastStroke.cubicPts_eq, Raster.FastStroke.strokeDPath_eq.symm,
    Raster.FastStroke.strokePath_eq.symm⟩

end LeanGtk.Proofs
