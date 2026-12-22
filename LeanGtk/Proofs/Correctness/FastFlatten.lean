import LeanGtk.Spec.Correctness.FastFlatten

/-! # Integer flattening refinement (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- Compose the countdown invariant with the reference forward-difference identity. -/
theorem fast_flatten_cubic : Spec.fast_flatten_cubic := by
  refine ⟨?_, Raster.FastFlatten.flattenPath_eq.symm⟩
  intro n p0 p1 p2 p3 es
  rw [Raster.FastFlatten.cubic_eq, Raster.cubicFD_eq]

end LeanGtk.Proofs
