import LeanGtk.Spec.Correctness.Caret

/-! # Inversion at all LTR grapheme boundaries (Plan.md §4.4 T-6) -/

namespace LeanGtk.Proofs

/-- Counting earlier coincident points inverts searching for the selected occurrence. -/
theorem caret_roundtrip : Spec.caret_roundtrip :=
  fun _ r s => ⟨Paragraph.caret_roundtrip r s, Paragraph.caret_iff _⟩

end LeanGtk.Proofs
