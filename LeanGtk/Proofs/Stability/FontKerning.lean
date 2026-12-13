import LeanGtk.Spec.Stability.FontKerning

/-! # Proofs of checked kerning lookups (Plan.md §4.4 T-5) -/

namespace LeanGtk.Proofs

open Sfnt

/-- A successful query passed the face-level bounds check. -/
theorem font_kerning_glyphs : Spec.font_kerning_glyphs :=
  fun _ _ _ _ _ h => Kerning.pair_bounds h

/-- Combine the offset, fixed-size record and class matrix bounds. -/
theorem font_kerning_offsets : Spec.font_kerning_offsets :=
  ⟨fun _ _ _ _ _ h => Gpos.target_bounds h, fun _ s => s.bounds,
    fun _ _ _ _ _ h => Gpos.matrixIndex_lt h⟩

/-- Apply the local glyph checks and the total reference bound checked at load time. -/
theorem font_kerning_tables : Spec.font_kerning_tables :=
  fun _ _ _ => ⟨fun _ _ h => Kern.lookup_bounds h, fun _ _ _ h => Gpos.pairAt_bounds h,
    fun g => g.work⟩

end LeanGtk.Proofs
