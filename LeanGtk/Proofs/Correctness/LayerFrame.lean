import LeanGtk.Spec.Correctness.LayerFrame

/-! # Layer presentation contracts (Plan.md §8.4 R-4, R-6, P-1, P-3) -/

namespace LeanGtk.Proofs

/-- The certified raster and packed transfer both agree with the reference. -/
theorem layer_frame_present : Spec.layer_frame_present := @Presentation.layerPresent_eq

/-- Only the validated batch survives publication. -/
theorem layer_frame_bound : Spec.layer_frame_bound := @Presentation.layerPresent_bound

/-- A miss returns the delegated frame together with an empty cache. -/
theorem layer_frame_fallback : Spec.layer_frame_fallback := @Presentation.layerPresent_fallback

end LeanGtk.Proofs
