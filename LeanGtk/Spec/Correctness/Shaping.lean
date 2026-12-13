import LeanGtk.Text.Shape

/-! # Simple shaping guarantees (Plan.md §4.4 T-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-6. The simple shaper groups the original characters into the exact extended
graphemes in order. No group is empty. Concatenating their text recovers the input.
Reading the scalar on each glyph gives the same sequence, with one record per
character, so the glyph-count bound holds with factor one. -/
def shaping_partition : Prop :=
  ∀ (lim : Limits) (fonts : Fallback lim) (size : Len) (text : String) (r : ShapedRun lim),
    shape fonts size text = .ok r →
    r.clusters.map ShapedCluster.text = (Grapheme.clusters text).toList ∧
    (∀ g ∈ r.clusters, g.text ≠ "") ∧
    String.join (r.clusters.map ShapedCluster.text) = text ∧
    r.glyphs.map ShapedGlyph.char = text.toList ∧
    r.glyphs.length = text.length

end LeanGtk.Spec
