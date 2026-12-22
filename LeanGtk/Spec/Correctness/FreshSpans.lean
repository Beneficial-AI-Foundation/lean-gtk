import LeanGtk.Tree.Fast.Spans

/-! # Certified span inputs (Plan.md §4.3 R-1, R-6, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every premultiplied surface, starting the span passes without a
normalization pass preserves every byte of prepared rendering, including
bytes outside the clip and the result of opacity groups (R-1, R-6, P-1). -/
def premul_spans : Prop :=
  ∀ (t : PaintedTree) (clip : IRegion) (s : Surface) (hs : s.Premul),
    t.render clip s = Spans.renderPremul t clip s hs

/-- PRIMARY SPEC
A fresh solid canvas of any dimensions and background can use the
certified span renderer unconditionally with the same result as prepared
painting over that canvas (R-1, R-6, P-1). -/
def fresh_spans : Prop :=
  ∀ (t : PaintedTree) (clip : IRegion) w h bg,
    t.render clip (FastSolid.image w h bg) = Spans.renderFresh t clip w h bg

end LeanGtk.Spec
