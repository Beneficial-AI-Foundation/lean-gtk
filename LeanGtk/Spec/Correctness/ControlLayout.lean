import LeanGtk.Tree.ToLayout

/-! # Text scale and interactive control targets (Plan.md §4.5 L-8, L-9)

Label-bearing interactive leaves use the same control primitive. Ordinary
text in composite controls has the separate text_natural guarantee.
The global L-1 through L-4 laws already quantify over all layout environments.
-/

namespace LeanGtk.Spec

open MeasuredTree

/-- PRIMARY SPEC
L-8. For every shaped label, text scale and writing direction, placing a button
or editable field at its own natural size keeps the full natural paragraph.
Every source grapheme survives, the measured label fits within all four
padding edges and the control neither overflows nor clips its layout. -/
def control_natural : Prop :=
  ∀ (lim : Limits) (t : TextLeaf lim) (field : Bool) (e : LayoutEnv),
    let node := control t field
    let size := (node.intrinsic e).natural
    let b := layout node e (.tight size)
    let p := controlParagraph t e field b.w
    let o := controlOffset b.size p
    b.size = size ∧ b.clip = false ∧ b.overflow = false ∧ p = t.natural e ∧
    (p.lines.flatMap TextLine.clusters).map ShapedCluster.text =
      t.run.clusters.map ShapedCluster.text ∧
    8 ≤ o.x ∧ o.x + p.contentWidth + 8 ≤ b.w ∧
    4 ≤ o.y ∧ o.y + p.size.h + 4 ≤ b.h

/-- PRIMARY SPEC
L-8. When attaching a button or field, the actual paragraph and origin
presented for painting agree with the measured control geometry. -/
def control_presentation : Prop :=
  ∀ (μ : Type) (lim : Limits) (m : MeasuredTree μ lim) (t : TextLeaf lim) b origin clip out,
    (m.source.kind = .button ∨ m.source.kind = .textField) → m.text = some t →
    m.attach b origin clip = .ok out →
    let p := controlParagraph t m.layoutEnv (m.source.kind == .textField) b.w
    out.paragraph = some p ∧ out.textOrigin = origin + controlOffset b.size p

/-- PRIMARY SPEC
L-9. Every actual button or field target meets both 24-pixel minimums
whenever the parent's limits admit them, at every text scale. -/
def control_targets : Prop :=
  ∀ (lim : Limits) (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) (c : Constraints),
    c.maxW.admits 24 → c.maxH.admits 24 →
    let b := layout (control t field) e c
    c.Fits b.size ∧ 24 ≤ b.w ∧ 24 ≤ b.h

end LeanGtk.Spec
