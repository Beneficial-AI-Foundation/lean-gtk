import LeanGtk.Layout.Frame

/-! # Insets and frame constraints (Plan.md §4.5 L-11) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every resolved edge of the padding, border, safe area and their sum is nonnegative.
The content region is contained in the border box even when empty (L-11). -/
def frame_insets : Prop :=
  ∀ (p : Padding) (bounds : Rect),
    (p.padding.resolve p.rtl).Nonneg ∧ (p.border.resolve p.rtl).Nonneg ∧
    (p.safeArea.resolve p.rtl).Nonneg ∧ p.insets.Nonneg ∧ p.content bounds ⊆ bounds

/-- PRIMARY SPEC
The padding modifier proposes the space remaining after all insets to its child.
For every valid response the actual placement fits inside the content region (L-11). -/
def frame_placement : Prop :=
  ∀ (p : Padding) (x : Intrinsics) (c : Constraints),
    let plan := Layout.layout p #[x] c
    plan.proposals = #[c.inset p.insets] ∧
    ∀ b : Box, (c.inset p.insets).Fits b.size →
      let out := plan.finish #[b]
      ∀ child ∈ out.children, child.Fits (p.content out.bounds)

end LeanGtk.Spec
