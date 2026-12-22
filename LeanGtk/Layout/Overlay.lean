import LeanGtk.Layout.Align

/-! # Overlay and background (Plan.md §4.5 L-1, L-2, L-6, L-14, §5.4)

The primary child determines the modifier's intrinsic sizes, final size and baseline.
The decoration follows paint order in the tree. Its proposal is loose by default.
In fill mode both children receive the same tight proposal computed from the primary's
natural size and the parent constraints before either child is laid out.
-/

namespace LeanGtk

/-- Paint a decoration above the primary child. -/
structure Overlay where
  alignment : Alignment := .center
  rtl : Bool := false
  fill : Bool := false
  deriving Inhabited

/-- Paint a decoration below the primary child. -/
structure Background where
  alignment : Alignment := .center
  rtl : Bool := false
  fill : Bool := false
  deriving Inhabited

private def layerPlan (primary : Nat) (align : Alignment) (rtl fill : Bool)
    (xs : Array Intrinsics) (c : Constraints) : LayoutPlan :=
  let target := Constraints.tight (c.constrain (xs[primary]?.getD {}).natural)
  LayoutPlan.checked xs c
    { proposals := xs.mapIdx fun i _ =>
        if fill then target else if i = primary then c else c.loosen
      finish := fun bs =>
        let b := bs[primary]?.getD { size := c.constrain ⟨0,0⟩ }
        { size := b.size, baseline := b.baseline
          children := bs.mapIdx fun i child =>
            ⟨if i = primary then ⟨0,0⟩ else align.origin rtl b child, child⟩ } }

instance : Layout Overlay where
  intrinsic _ xs := xs[0]?.getD {}
  layout a := layerPlan 0 a.alignment a.rtl a.fill

instance : LawfulLayout Overlay :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

instance : Layout Background where
  intrinsic _ xs := xs[1]?.getD {}
  layout a := layerPlan 1 a.alignment a.rtl a.fill

instance : LawfulLayout Background :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Place foreground content after the primary node in paint order. -/
def LayoutNode.overlay (node decoration : LayoutNode) (alignment : Alignment := .center)
    (fill : Bool := false) : LayoutNode :=
  .dynamic (fun e => Overlay.mk alignment e.rtl fill) [node, decoration]

/-- Place background content before the primary node in paint order. -/
def LayoutNode.background (node decoration : LayoutNode) (alignment : Alignment := .center)
    (fill : Bool := false) : LayoutNode :=
  .dynamic (fun e => Background.mk alignment e.rtl fill) [decoration, node]

end LeanGtk
