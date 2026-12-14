import LeanGtk.Text.Shape2
import LeanGtk.Text.Caret

/-! # Advanced shaping guarantees (Plan.md §4.4 T-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-6. The advanced shaper preserves the original nonempty grapheme partition
and scalar sequence. It emits one record per scalar and paints at most that
many glyphs. Every original grapheme boundary round-trips through either
caret affinity, even within ligatures. -/
def advanced_shaping : Prop :=
  ∀ (lim : Limits) (fonts : Fallback lim) (size : Len) (text : String)
    (o : Shape2.Options) (r : ShapedRun lim), shape2 fonts size text o = .ok r →
    r.clusters.map ShapedCluster.text = (Grapheme.clusters text).toList ∧
    (∀ g ∈ r.clusters, g.text ≠ "") ∧
    String.join (r.clusters.map ShapedCluster.text) = text ∧
    r.glyphs.map ShapedGlyph.char = text.toList ∧
    r.glyphs.length = text.length ∧
    (r.glyphs.filter (·.visible)).length ≤ text.length ∧
    ∀ (s : ParagraphStyle), let p := Paragraph.layout r s;
      (∀ i, i ≤ (Grapheme.clusters text).size → ∀ a, ∃ c,
        p.caretAt i a = some c ∧ c.affinity = a ∧ p.indexOfCaret c = some i) ∧
      (∀ i (c : Caret), p.caretAt i c.affinity = some c ↔ p.indexOfCaret c = some i)

end LeanGtk.Spec
