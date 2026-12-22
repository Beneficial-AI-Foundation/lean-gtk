import LeanGtk.Spec.Correctness.ContentCoordinates

/-! # Inverse page and window transforms (Plan.md §4.2 G-2, R-PDF-3) -/

namespace LeanGtk.Proofs

/-- Positive density makes the page-to-window transform invertible. -/
theorem content_screen_content : Spec.content_screen_content :=
  fun p x h => Aff.inv_apply_apply p.transform (p.nonsingular h) x

/-- The same inverse is also a right inverse on all rational window points. -/
theorem screen_content_screen : Spec.screen_content_screen :=
  fun p x h => Aff.apply_inv_apply p.transform (p.nonsingular h) x

end LeanGtk.Proofs
