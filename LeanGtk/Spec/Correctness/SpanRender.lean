import LeanGtk.Tree.Fast.Spans

/-! # Span rendering (Plan.md §4.3 R-1, R-6, R-7, R-9, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Composing bounded mask passes in order with any verified fallback compiler
produces the same entire surface as prepared painting, including untouched
bytes outside the damage and clamped bytes inside (P-1, R-1, R-6, R-7, R-9). -/
def span_render : Prop :=
  ∀ prep : Spans.Prepare, PaintedTree.render = Spans.renderWith prep

end LeanGtk.Spec
