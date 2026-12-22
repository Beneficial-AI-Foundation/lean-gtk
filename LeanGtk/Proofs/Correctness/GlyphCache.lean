import LeanGtk.Spec.Correctness.GlyphCache

/-! # Glyph cache coherence and bounds (Plan.md §4.3 R-9, §4.12 P-3, §8.4) -/

namespace LeanGtk.Proofs

/-- The cached mask is certified for this exact outline, transform and clip window. -/
theorem glyph_cache_lookup : Spec.glyph_cache_lookup := by
  intro slots budget maxCommands c g window m hit
  exact ⟨c.lookup_eq g window m hit, by simp [GlyphCache.get, hit]⟩

/-- Transfer the reference rasterizer's pixel result and prove read-after-insert. -/
theorem glyph_cache_get : Spec.glyph_cache_get := by
  intro slots budget maxCommands c g window
  dsimp only
  rw [c.get_eq]
  exact ⟨rfl, TextPaint.glyphMask_eq g window, c.get_lookup g window⟩

/-- The slot and byte checks also bound the combined outline command count. -/
theorem glyph_cache_bounds : Spec.glyph_cache_bounds := by
  intro slots budget maxCommands c
  refine ⟨c.countBound, c.byteBound, ?_⟩
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right maxCommands c.countBound)
  generalize c.entries = xs
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih e.commandBound

end LeanGtk.Proofs
