import LeanGtk.Spec.Correctness.Scratch

/-! # Raster scratch correctness (Plan.md §4.3 R-6, R-7, §8.4 P-1) -/

namespace LeanGtk.Proofs
open RasterScratch

/-- Each row overwrites the next part of the prefix. -/
theorem raster_scratch_coverage : Spec.raster_scratch_coverage := coverage_spec

/-- The draw reads only the prefix that equals the reference mask. -/
theorem raster_scratch_draw : Spec.raster_scratch_draw := draw_eq

/-- Each draw is correct for the scratch that the previous one returned. -/
theorem raster_scratch_sequence : Spec.raster_scratch_sequence := drawAll_eq

/-- Reference draws compose to the denotation of the list. -/
theorem raster_scratch_render : Spec.raster_scratch_render :=
  fun lim scratch clip fs s hs =>
    (drawAll_eq lim {} scratch _ s).trans (drawAllRef_render clip fs s hs)

/-- The release rule tests the exact size of the storage. -/
theorem raster_scratch_retained : Spec.raster_scratch_retained :=
  fun lim cfg scratch d s => ⟨draw_size lim cfg scratch d s,release_le lim _⟩

/-- Every draw releases oversized storage. -/
theorem raster_scratch_sequence_retained : Spec.raster_scratch_sequence_retained := drawAll_le

end LeanGtk.Proofs
