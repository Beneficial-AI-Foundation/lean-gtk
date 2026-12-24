import LeanGtk.Spec.Correctness.ScrollFrame
import LeanGtk.Proofs.Correctness.Tiles

/-! # Scroll presentation and translated tiles (Plan.md §8.4 R-7, P-1, P-3) -/

namespace LeanGtk.Proofs
open Presentation

/-- Page translation supplies agreement on exactly the copied rows. -/
theorem scroll_frame_raster : Spec.scroll_frame_raster := @scrollRaster_eq

/-- The presentation policy consumes a certified raster or its original fallback. -/
theorem scroll_frame_present : Spec.scroll_frame_present := present_eq_scrollPresent

/-- Reading through the inverse displacement recovers the current viewport pixel. -/
theorem scroll_frame_read : Spec.scroll_frame_read := by
  intro s g slots tiles x y
  rw [ScrollTiles.read,(tiles_coherent tiles.cache).1]
  simp only [Int.sub_add_cancel]

/-- Retention filters in order without modifying any selected image. -/
theorem scroll_frame_tiles : Spec.scroll_frame_tiles := by
  intro old g slots tiles next plan
  refine ⟨rfl,?_⟩
  simp only [ScrollTiles.retain,Tiles.Cache.retain]
  generalize tiles.cache.entries = entries
  induction entries with
  | nil => rfl
  | cons e es ih =>
    by_cases ok : ScrollTiles.keep old.surface tiles.offset plan.dy (g.rect e.key)
    · simp [ok,ih]
    · simp [ok,ih]

/-- Raw RGBA channels are already in transfer order. -/
theorem scroll_frame_bytes : Spec.scroll_frame_bytes := scrollBytes_eq

end LeanGtk.Proofs
