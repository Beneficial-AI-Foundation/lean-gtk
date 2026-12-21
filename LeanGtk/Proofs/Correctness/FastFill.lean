import LeanGtk.Spec.Correctness.FastFill

/-! # Sparse filler correctness (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Proofs
open Raster

/-- A span has at most two differences at each endpoint. -/
theorem sparse_fill_span : Spec.sparse_fill_span := by
  intro w xs acc h a b
  exact ⟨Sparse.addSpan_length .., Sparse.matches_addSpan h a b⟩

/-- Between consecutive changes the dense prefix is constant. -/
theorem sparse_fill_runs : Spec.sparse_fill_runs :=
  fun _ _ _ h => Sparse.pushRow_eq h

/-- Each scanline produces the same state as the reference. -/
theorem sparse_fill_mask : Spec.sparse_fill_mask := Sparse.fill_eq

/-- Mask identity transports the exact coverage theorem at every pixel. -/
theorem sparse_fill_coverage : Spec.sparse_fill_coverage := by
  intro edges rule clip cfg x y
  rw [Sparse.fill_eq]
  exact fill_eq_spec ..

end LeanGtk.Proofs
