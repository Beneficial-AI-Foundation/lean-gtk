import LeanGtk.Spec.Stability.FontTables

/-! # Combined table guarantees (Plan.md §4.4 T-5) -/

namespace LeanGtk.Proofs

open Sfnt

/-- Transfer the original directory checks and table-relative ranges to the face. -/
theorem font_tables_bounds : Spec.font_tables_bounds := by
  intro lim bytes dir t h
  have hd := parseTablesAt_directory h
  have hb := parseAt_bytes hd
  exact ⟨hb, parseAt_size hd, t.directory.glyph_range,
    Nat.lt_of_lt_of_le (by decide : 0 < 16) t.directory.head.em_range.1,
    fun r hr => by rw [← hb]; exact t.directory.ranges r hr,
    t.cmap_bytes, t.cmap.ranges, fun r _ => r.span.inBounds, fun s _ => s.inBounds⟩

/-- The cmap and post lookups and horizontal metrics share a single glyph count. -/
theorem font_tables_glyphs : Spec.font_tables_glyphs :=
  fun t gid => ⟨t.glyph_lt, t.advance_iff gid, fun _ h => Post.glyphName_lt h⟩

/-- From the checked length and remaining bytes of each Pascal string. -/
theorem font_post_read_bounds : Spec.font_post_read_bounds :=
  fun _ _ _ _ h => readPostName_bounds h

end LeanGtk.Proofs
