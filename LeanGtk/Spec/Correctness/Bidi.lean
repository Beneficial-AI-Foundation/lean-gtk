import LeanGtk.Text.BidiLayout

/-! # Visual order and bidi levels (Plan.md §4.4 T-8, T-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-8. The visual scalar order permutes the logical positions retained by X9.
Explicit levels stay at most 125 and resolved levels at most 126. On each
wrapped editor row, painting permutes the entire run of shaped graphemes,
including zero-width controls. Visual arrows leave the text unchanged and
preserve valid grapheme selection boundaries (T-3). -/
def bidi_reordering : Prop :=
  (∀ (p : Bidi.Resolved),
    (∀ item ∈ p.source.items, item.level.val ≤ 125) ∧
    (∀ level, some level ∈ p.levels → level.val ≤ 126)) ∧
  (∀ line : Bidi.Line, line.order.Perm line.logical ∧
    ∀ i level, line.levelAt i = some level → level.val ≤ 126) ∧
  (∀ (lim : Limits) (r : BidiLayout.Row lim),
    r.order.Perm (List.range r.source.clusters.length) ∧
    r.visual.clusters.Perm r.source.clusters ∧ ∀ i, (r.level i).val ≤ 126) ∧
  (∀ (lim : Limits) (b : BidiLayout lim) (dir : EditDirection) (extend : Bool),
    (b.move dir extend).buffer.text = b.buffer.text ∧ (b.move dir extend).buffer.Valid)

end LeanGtk.Spec
