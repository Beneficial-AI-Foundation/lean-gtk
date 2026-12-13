import LeanGtk.Spec.Correctness.LineBreak

/-! # Greedy paragraph breaking proofs (Plan.md §4.4 T-4) -/

namespace LeanGtk.Proofs

/-- Both passes preserve their input and grapheme measurement preserves the text. -/
theorem line_break_partition : Spec.line_break_partition :=
  fun limit => ⟨LineBreak.partition limit, LineBreak.text_partition limit⟩

/-- The first pass uses only permitted cuts. The second preserves segments and hard cuts. -/
theorem line_break_valid : Spec.line_break_valid :=
  fun limit xs => ⟨(LineBreak.greedy limit xs).1, LineBreak.fits limit xs⟩

/-- At each soft line boundary the next segment already exceeds the remaining space. -/
theorem line_break_longest : Spec.line_break_longest := LineBreak.longest

/-- Summing over segments agrees with summing the original cluster advances. -/
theorem line_break_width : Spec.line_break_width := LineBreak.lineWidth_clusters

end LeanGtk.Proofs
