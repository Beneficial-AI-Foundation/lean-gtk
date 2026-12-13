import LeanGtk.Spec.Stability.FontDirectory

/-! # TrueType directory safety proofs (Plan.md §4.4 T-5, task 3.4a) -/

namespace LeanGtk.Proofs

open Sfnt

/-- Use the byte limit checked before parsing and the directory's validated field ranges. -/
theorem font_directory_bounds : Spec.font_directory_bounds := by
  intro lim bytes dir d h
  have he := parseAt_bytes h
  exact ⟨he, parseAt_size h, d.count_le, fun r hr => by rw [← he]; exact d.ranges r hr,
    d.head.em_range, d.glyph_range⟩

/-- The lookup returns precisely a validated table slice. -/
theorem font_table_bounds : Spec.font_table_bounds :=
  fun _ _ _ h => Directory.table_bounds h

/-- Each fixed-width field and complete directory record is in range. -/
theorem font_read_bounds : Spec.font_read_bounds :=
  fun _ _ => ⟨fun _ h => u8At_some_lt h, fun _ h => ⟨u16At_some_lt h, u16At_lt h⟩,
    fun _ h => i16At_some_lt h, fun _ h => u32At_some_lt h, fun _ _ h => readRecAt_bounds h⟩

end LeanGtk.Proofs
