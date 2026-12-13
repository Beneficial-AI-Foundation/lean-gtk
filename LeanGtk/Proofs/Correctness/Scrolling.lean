import LeanGtk.Spec.Correctness.Scrolling

/-! # Scroll offset and thumb laws (Plan.md §4.5 L-10) -/

namespace LeanGtk.Proofs

open Scroll

/-- The previous offset is nonnegative, so only the new end may change it. -/
theorem scroll_offset : Spec.scroll_offset := by
  intro a x s
  have h := a.clamp_bounds x
  refine ⟨h.1,h.2,?_,(s.resize a).valid⟩
  have := s.valid.1
  change min a.maxOffset (max 0 s.offset) = min s.offset a.maxOffset
  coord_omega Len

/-- Bound the leading and trailing edges and the offset of every drag. -/
theorem scroll_thumb : Spec.scroll_thumb := by
  intro b x
  have h := b.position_bounds x
  exact ⟨b.thumb_bounds.1,h.1,h.2,b.offsetAt_bounds x⟩

/-- Clamping and the two projections preserve order. -/
theorem scroll_mono : Spec.scroll_mono := fun b _ _ h =>
  ⟨b.axis.clamp_mono h, project_mono _ _ h, project_mono _ _ h⟩

/-- Scaling to the end cancels the positive divisor exactly. -/
theorem scroll_end : Spec.scroll_end := fun b =>
  ⟨fun h => project_end _ _ h b.travel_nonneg, fun h => project_end _ _ h b.axis.nonneg⟩

end LeanGtk.Proofs
