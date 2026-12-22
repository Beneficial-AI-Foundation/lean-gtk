import LeanGtk.Layout.TextLeaf

/-! # Text layout at arbitrary environment scales (Plan.md §4.5 L-1, L-2, L-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
L-8. At every text scale the leaf follows the layout size and containment laws.
It has no children. Its actual width determines the same paragraph for painting,
height and baseline. Even a clipped paragraph preserves the full label. -/
def text_layout : Prop :=
  ∀ (lim : Limits) (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints),
    let b := layout t.node e c
    let p := t.paragraph e b.w
    LayoutValid c (layoutPass t.node e c).diagnostics b ∧ b.children = #[] ∧
    p = (t.resolve e c).2 ∧
    b.h = c.maxH.clamp c.minH p.size.h ∧
    b.baseline = some (min b.h (max 0 p.metrics.baseline)) ∧
    (p.lines.flatMap TextLine.clusters).map ShapedCluster.text =
      t.run.clusters.map ShapedCluster.text

/-- PRIMARY SPEC
L-8. At the exact natural size returned by its intrinsic query, a text leaf uses
its complete naturally sized paragraph, with no overflow or clipping. -/
def text_natural : Prop :=
  ∀ (lim : Limits) (t : TextLeaf lim) (e : LayoutEnv),
    let size := (t.node.intrinsic e).natural
    let b := layout t.node e (.tight size)
    t.paragraph e b.w = t.natural e ∧ b.size = size ∧ b.overflow = false ∧ b.clip = false

end LeanGtk.Spec
