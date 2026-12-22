import LeanGtk.Spec.Stability.GlyphRecords

/-! # Proofs for TrueType location and glyph records (Plan.md §4.4 T-5) -/

namespace LeanGtk.Proofs

open Sfnt.Glyf

/-- Case analysis on the decoded shape exposes its record-level checks. -/
theorem glyph_record_valid : Spec.glyph_record_valid := by
  intro lim n f gid g h
  obtain ⟨hi,hv⟩ := Font.glyph_valid h
  refine ⟨hi, ?_⟩
  unfold Glyph.Valid at hv
  cases he : g.shape <;> rw [he] at hv <;> exact hv

/-- A checked interval is extracted from the bounded glyph table without clipping. -/
theorem glyph_slice_bounds : Spec.glyph_slice_bounds :=
  fun _ _ f _ _ h =>
    ⟨(Font.slice_bounds h).1, f.count, f.size_le, (Font.slice_bounds h).2⟩

/-- Specialise the two integer read bounds. -/
theorem glyph_loca_read : Spec.glyph_loca_read := fun _ _ _ _ h => locaAt_bounds h

end LeanGtk.Proofs
