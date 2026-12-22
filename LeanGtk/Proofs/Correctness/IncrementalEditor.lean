import LeanGtk.Spec.Correctness.IncrementalEditor

/-! # Editor preparation and selection equality (Plan.md §4.12 P-3, §8.3 S5) -/

namespace LeanGtk.Proofs
open IncrementalEditor

/-- Combine the certified segmentation, shaping, placement and point lookup. -/
theorem incremental_editor_make : Spec.incremental_editor_make := by
  intro lim fonts cache b v size height prev side
  exact make_eq cache b v size height prev side

/-- Buffer failures take precedence over shaping and layout. -/
theorem incremental_editor_string : Spec.incremental_editor_string := by
  intro lim fonts cache text v size height prev side
  unfold ofString
  cases TextBuffer.ofString lim text with
  | error e => exact ⟨rfl,rfl⟩
  | ok b => exact ⟨rfl,make_eq cache b v size height prev side⟩

/-- The prepared paragraph matches the viewport used by navigation. -/
theorem incremental_editor_select : Spec.incremental_editor_select := by
  intro lim e prev pos
  exact e.select_eq prev pos

end LeanGtk.Proofs
