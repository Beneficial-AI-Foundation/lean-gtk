import LeanGtk.Spec.Correctness.FastSurface

/-! # Clipped fresh presentation (Plan.md §4.3 R-1, R-4, R-10, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- All ink lies inside the visual bounds, so the original margin is exact. -/
theorem fast_surface_raster : Spec.fast_surface_raster :=
  Presentation.clippedRaster_eq

/-- The two raster shortcuts and packed transfers preserve the entire result. -/
theorem fast_surface_present : Spec.fast_surface_present :=
  Presentation.present_eq_surfacePresent

end LeanGtk.Proofs
