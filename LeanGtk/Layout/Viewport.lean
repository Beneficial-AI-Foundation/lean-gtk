import LeanGtk.Layout.Scroll
import LeanGtk.Layout.Stack
import LeanGtk.Layout.Target

/-! # Vertical scroll viewports (Plan.md §4.5 L-1, L-2, L-10, §5.5)

Measure each child exactly once at the available width and unrestricted
height. Keep original child identities and order. The first child's
translation encodes the clamped offset even after a resize.
-/

namespace LeanGtk

/-- Recover the presented axis from the vertical placements. A visual
offset on the first child can decouple its frame from the scroll position.
In both cases clamp against the actual content and viewport heights. -/
def Box.scrollState (b : Box) : Scroll.State :=
  let height := (b.children.toList.map fun p => p.box.h).sum
  let offset := (b.children[0]?.map fun p => 0 - p.origin.y).getD 0
  (Scroll.Axis.mk height b.h).atOffset (b.scrollPosition.getD offset)

/-- A vertical scroll layout with a requested position in logical units. -/
structure Viewport where
  offset : Len
  rtl : Bool

namespace Viewport

private def column (v : Viewport) : LinearStack :=
  { axis := .vertical, alignment := { horizontal := .leading }, rtl := v.rtl }

/-- The viewport may shrink vertically even if its children cannot. -/
def summary (v : Viewport) (xs : Array Intrinsics) : Intrinsics :=
  let content := v.column.summary xs
  { minimum := ⟨Target.minimum,Target.minimum⟩
    natural := ⟨max Target.minimum content.natural.w,max Target.minimum content.natural.h⟩
    flex := 1 }

/-- Reserve a trailing hit target if the content is taller than the available
height or may wrap. An unrestricted height never needs a bar. -/
def gutter (v : Viewport) (xs : Array Intrinsics) (c : Constraints) : Len :=
  let size := (v.column.summary xs).natural
  match c.maxH with
  | .infinity => 0
  | .finite h =>
    if h < size.h ∨ ¬c.maxW.admits size.w then
      c.maxW.cap Target.minimum
    else 0

/-- The main axis is unbounded so no content is compressed vertically. -/
def proposal (c : Constraints) (strip : Len) : Constraints :=
  match c.maxW with
  | .infinity => .unbounded
  | .finite w => ⟨0,0,.finite (max 0 (w - strip)),.infinity,by decide,by decide,
      by unfold MaxLen.admits; coord_omega Len,trivial⟩

/-- Place measured content from the logical leading edge, translated upwards
by the actual offset. The bar occupies the opposite edge in RTL layouts. -/
def finish (v : Viewport) (c : Constraints) (strip : Len) (bs : Array Box) : Box :=
  let height := (bs.toList.map Box.h).sum
  let width := bs.foldl (fun w b => max w b.w) 0
  let size := c.constrain ⟨max Target.minimum (width + strip),max Target.minimum height⟩
  let pos := (Scroll.Axis.mk height size.h).clamp v.offset
  let parent : Box := {size,clip := true}
  {parent with children := (v.column.place parent (0 - pos) bs.toList).toArray}

instance : Layout Viewport where
  intrinsic := summary
  layout v xs c :=
    let strip := v.gutter xs c
    LayoutPlan.checked xs c ⟨xs.map fun _ => proposal c strip,v.finish c strip⟩

instance : LawfulLayout Viewport := .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Placement neither drops nor manufactures children. -/
theorem finish_boxes (v : Viewport) (c : Constraints) (strip : Len) (bs : Array Box) :
    (v.finish c strip bs).children.map Placed.box = bs := by
  apply Array.toList_inj.mp
  simp [finish,LinearStack.place_boxes]

end Viewport

/-- A clipped, one-pass, vertically scrollable stack of sibling views. -/
def LayoutNode.scroll (children : List LayoutNode) (offset : Len) : LayoutNode :=
  .dynamic (fun e => Viewport.mk offset e.rtl) children

end LeanGtk
