import LeanGtk.Text.Caret

/-! # Lossless left-to-right caret positions (Plan.md §4.4 T-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-6. Every complete-grapheme boundary, including the end of the text, has a caret
for either affinity. Converting it back recovers the same index. Conversely every
recognized caret is returned unchanged when its index and affinity are reused,
including its occurrence at a shared point. -/
def caret_roundtrip : Prop :=
  ∀ (lim : Limits) (r : ShapedRun lim) (s : ParagraphStyle),
    let p := Paragraph.layout r s
    (∀ i, i ≤ r.clusters.length → ∀ a, ∃ c,
      p.caretAt i a = some c ∧ c.affinity = a ∧ p.indexOfCaret c = some i) ∧
    (∀ i (c : Caret), p.caretAt i c.affinity = some c ↔ p.indexOfCaret c = some i)

end LeanGtk.Spec
