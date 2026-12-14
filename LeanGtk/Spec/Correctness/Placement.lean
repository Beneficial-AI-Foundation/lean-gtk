import LeanGtk.Widgets.Layer

/-! # In-window layers (Plan.md §4.6 H-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
H-1. Anchored panels remain inside the window and preserve each fitting dimension. -/
def place_inside : Prop :=
  ∀ (window anchor : Rect) (size : Size) (side : Placement.Side) (gap : Len) (rtl : Bool),
    let r := Placement.place window anchor size side gap rtl
    r ⊆ window ∧ r.size = ⟨max 0 (min size.w window.width),max 0 (min size.h window.height)⟩

/-- PRIMARY SPEC
H-1. For any split in the stack, upper layers get first refusal. Hits have a real
ancestor route, satisfy all clips and are last eligible in paint order. -/
def layer_hits : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (p : Point) (accept : Retained μ → Bool)
    (back front : List (LaidOut μ lim)), root.children.toList = back ++ front →
    Layer.hit root p accept =
      ((Layer.targets root front).reverse.find? (HitTarget.accepts accept p)).or
        ((⟨root,[]⟩ :: Layer.targets root back).reverse.find? (HitTarget.accepts accept p)) ∧
    ∀ n, Layer.hit root p accept = some n →
      HitTarget.Route root n.node n.ancestors ∧ n.Eligible accept p ∧ n.node.visibleFrame.contains p ∧
      ∃ before after, HitTarget.paintOrder root = before ++ n :: after ∧
        ∀ later ∈ after, ¬later.Eligible accept p

end LeanGtk.Spec
