import LeanGtk.Spec.Stability.TileCache

/-! # Page tile resource proofs (Plan.md §4.1 S-7, §1.4 R-PDF-2) -/

namespace LeanGtk.Proofs

/-- The cache stores the exact bounds certified by the eviction pass. -/
theorem tile_cache_bounds : Spec.tile_cache_bounds :=
  fun _ _ s => ⟨s.byteBound, s.countBound, s.pendingBound⟩

/-- Reject late replies before checking image dimensions or evicting pixels. -/
theorem tile_cache_stale : Spec.tile_cache_stale := by
  intro lim budget s r image h
  rcases h with h | h <;> simp [TileCache.State.receive, h] <;> rfl

end LeanGtk.Proofs
