import LeanGtk.Spec.Correctness.Atlas

/-! # Glyph atlas bounds and separation (Plan.md §4.12 P-6, §8.4) -/

namespace LeanGtk.Proofs

/-- A page maintains the size, count and rectangle bounds on every insertion. -/
theorem atlas_contained : Spec.atlas_contained := by
  intro w h slots a
  exact ⟨a.bytes, a.counted ▸ a.bounded, a.inside⟩

/-- A shared pixel contradicts separation along the horizontal or vertical axis. -/
theorem atlas_disjoint : Spec.atlas_disjoint := by
  intro w h slots a
  refine a.separated.imp ?_
  intro r s sep x y _ _ _ _ shared
  unfold GlyphAtlas.Region.apart at sep
  omega

/-- The only success branch adds the descriptor constructed from the input mask. -/
theorem atlas_insert : Spec.atlas_insert := by
  intro w h slots a m r b hit
  unfold GlyphAtlas.pack at hit
  dsimp only at hit
  split at hit <;> split at hit <;> cases hit
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end LeanGtk.Proofs
