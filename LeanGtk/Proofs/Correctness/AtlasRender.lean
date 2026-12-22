import LeanGtk.Spec.Correctness.AtlasRender

/-! # Coherent packed runs (Plan.md §4.3 R-9, §4.12 P-1/P-3, §8.4) -/

namespace LeanGtk.Proofs

/-- Exact keys let a hit use the page directly. -/
theorem atlas_cache_get : Spec.atlas_cache_get := by
  intro w h slots cap c g window
  exact ⟨c.get_eq g window, fun v hit => by simp [AtlasCache.get, hit]⟩

/-- Look up the new key in the extended index and use exact packed reads. -/
theorem atlas_cache_reuse : Spec.atlas_cache_reuse := by
  intro w h slots cap c g window miss space bound r page packed
  exact c.get_lookup g window miss space bound packed

/-- Replace every coverage source in order and apply the mask renderer theorem. -/
theorem atlas_render : Spec.atlas_render := by
  intro w h slots cap c t clip s
  exact c.render_eq t clip s

end LeanGtk.Proofs
