import LeanGtk.Spec.Correctness.PageShift

/-! # Whole-pixel translation of image lists (Plan.md §4.3 R-7, §8.4 P-3) -/

namespace LeanGtk.Proofs

/-- Inverse sampling and clip membership commute with the checked shift. -/
theorem page_shift_overlap : Spec.page_shift_overlap := @PageShift.detect_eq

/-- The detector establishes precisely the overlap required by the scroll copy. -/
theorem page_shift_frame : Spec.page_shift_frame := @PageShift.raster_eq

end LeanGtk.Proofs
