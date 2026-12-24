import LeanGtk.Spec.Correctness.PathOutlines
import LeanGtk.Proofs.Correctness.CoverageSpec

/-! # Proofs of `LeanGtk.Spec.Correctness.PathOutlines` (R-7) -/

namespace LeanGtk.Proofs

open LeanGtk.Raster LeanGtk.Raster.Coverage

/-- Restates `Raster.lineWinding_flattenPath` and `Raster.Stroke.lineWinding_strokePath`. -/
theorem path_outline_closed : Spec.path_outline_closed :=
  fun cfg t p ys => ⟨fun clip => lineWinding_flattenPath cfg clip t p ys,
    fun style => Stroke.lineWinding_strokePath cfg t style p ys⟩

/-- From `coverage_disjoint_areas_add`, with closed outlines from `path_outline_closed`. -/
theorem path_areas_add : Spec.path_areas_add := by
  intro cfg clip t₁ t₂ p₁ p₂ rule x y es₁ es₂ apart
  have add := coverage_disjoint_areas_add es₁ es₂ rule cfg clip x y fun j hj =>
    ⟨lineWinding_flattenPath cfg clip t₁ p₁ _,lineWinding_flattenPath cfg clip t₂ p₂ _,apart j hj⟩
  exact ⟨add.2.1,add.2.2.1⟩

end LeanGtk.Proofs
