import LeanGtk.Spec.Correctness.IncrementalFrame

/-! # Reusable front presentation (Plan.md §8.4 R-4, P-1, P-3) -/

namespace LeanGtk.Proofs

/-- Damage covers every changed pixel in the compatible front. -/
theorem incremental_frame_raster : Spec.incremental_frame_raster :=
  Presentation.incrementalRaster_eq

/-- Certified selection and packed transfers preserve the complete result. -/
theorem incremental_frame_present : Spec.incremental_frame_present :=
  Presentation.present_eq_incrementalPresent

end LeanGtk.Proofs
