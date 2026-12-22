import LeanGtk.Spec.Correctness.FastGrapheme

/-! # ASCII segmentation and property caches (Plan.md §4.4 T-2, T-4, T-8, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs

/-- Direct indexing reconstructs both the class and original scalar. -/
theorem fast_grapheme_singleton : Spec.fast_grapheme_singleton := by
  intro c
  rw [Grapheme.Fast.singleton_eq]
  simp [Grapheme.Fast.simple,or_assoc]

/-- Every successful push corresponds to a boundary in the reference fold. -/
theorem fast_grapheme_clusters : Spec.fast_grapheme_clusters := Grapheme.clusters_eq_fast

/-- The line-break lookup uses the same pinned data. -/
theorem fast_grapheme_line_break : Spec.fast_grapheme_line_break := Unicode.lineBreak_eq_fast

/-- The category lookup uses the same pinned data. -/
theorem fast_grapheme_category : Spec.fast_grapheme_category := Unicode.generalCategory_eq_fast

/-- The width lookup uses the same pinned data. -/
theorem fast_grapheme_width : Spec.fast_grapheme_width := Unicode.eastAsianWidth_eq_fast

/-- The pictographic lookup uses the same pinned data. -/
theorem fast_grapheme_pictographic : Spec.fast_grapheme_pictographic :=
  Unicode.extendedPictographic_eq_fast

/-- The directional lookup uses the same pinned data. -/
theorem fast_grapheme_direction : Spec.fast_grapheme_direction := Unicode.bidiClass_eq_fast

end LeanGtk.Proofs
