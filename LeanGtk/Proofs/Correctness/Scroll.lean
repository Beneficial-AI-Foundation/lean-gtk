import LeanGtk.Spec.Correctness.Scroll

/-! # Whole-row scrolling and clipped replacement (Plan.md §4.3 R-7, §8.4 P-3) -/

namespace LeanGtk.Proofs

/-- The replacement clip covers exactly the pixels with no translated source. -/
theorem scroll_pixels : Spec.scroll_pixels := @Scroll.raster_get

/-- Premultiplication makes agreement of colours sufficient for byte equality. -/
theorem scroll_frame : Spec.scroll_frame := @Scroll.raster_eq

end LeanGtk.Proofs
