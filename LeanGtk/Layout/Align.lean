import LeanGtk.Layout.Protocol

/-! # Logical alignment guides (Plan.md §4.5 L-7, §5.4)

Coordinates on the horizontal axis are measured from the leading edge. Reflecting
the final displacement preserves exact mirroring even for odd subpixel remainders.
-/

namespace LeanGtk

/-- A horizontal guide, in logical units from the leading edge. -/
inductive HorizontalAlignment where
  /-- Align the sides where lines start. -/
  | leading
  /-- Align the middles. -/
  | center
  /-- Align the sides where lines end. -/
  | trailing
  /-- Align a line of your own. `position` gives its distance from the leading edge, for the parent
  and for the child. -/
  | guide (position : Box → Len)
  deriving Inhabited

/-- A vertical guide, in logical units from the top edge. -/
inductive VerticalAlignment where
  /-- Align the top edges. -/
  | top
  /-- Align the middles. -/
  | center
  /-- Align the bottom edges. -/
  | bottom
  /-- Align the text baselines. A box without a baseline uses its bottom edge. -/
  | baseline
  /-- Align a line of your own. `position` gives its distance from the top edge, for the parent and
  for the child. -/
  | guide (position : Box → Len)
  deriving Inhabited

/-- A pair of guides for positioning one box relative to another. -/
structure Alignment where
  /-- Position from side to side. -/
  horizontal : HorizontalAlignment := .center
  /-- Position from top to bottom. -/
  vertical : VerticalAlignment := .center
  deriving Inhabited

/-- Center along both axes. -/
def Alignment.center : Alignment := {}

/-- A box without a typographic baseline aligns on its bottom edge. -/
def Box.baselineGuide (b : Box) : Len := b.baseline.getD b.h

/-- The maximum ascent and descent needed to align a row on a common baseline. -/
structure BaselineSpan where
  above : Len := 0
  below : Len := 0
  deriving Inhabited

/-- Measure both sides independently so tall ascenders and descenders may belong
to different children. -/
def BaselineSpan.ofBoxes (bs : Array Box) : BaselineSpan :=
  bs.foldl (fun s b => ⟨max s.above b.baselineGuide, max s.below (b.h - b.baselineGuide)⟩) {}

/-- Total cross-axis extent of a baseline-aligned row. -/
def BaselineSpan.height (span : BaselineSpan) : Len := span.above + span.below

/-- Convert a displacement from the leading edge to an x coordinate. -/
def leadingX (rtl : Bool) (width childWidth distance : Len) : Len :=
  if rtl then width - childWidth - distance else distance

/-- Horizontal displacement, with the odd unit of a centered gap left at the trailing edge. -/
def HorizontalAlignment.offset (align : HorizontalAlignment) (rtl : Bool)
    (parent child : Box) : Len :=
  let x := match align with
    | .leading => 0
    | .center => Len.mk ((parent.w - child.w).units / 2)
    | .trailing => parent.w - child.w
    | .guide f => f parent - f child
  leadingX rtl parent.w child.w x

/-- Vertical displacement. Custom guides and baselines are matched exactly, even
when doing so produces a negative origin that must be diagnosed as overflow. -/
def VerticalAlignment.offset (align : VerticalAlignment) (parent child : Box) : Len :=
  match align with
  | .top => 0
  | .center => ⟨(parent.h - child.h).units / 2⟩
  | .bottom => parent.h - child.h
  | .baseline => parent.baselineGuide - child.baselineGuide
  | .guide f => f parent - f child

/-- Place the child by matching each guide to the corresponding parent guide. -/
def Alignment.origin (align : Alignment) (rtl : Bool) (parent child : Box) : Point :=
  ⟨align.horizontal.offset rtl parent child, align.vertical.offset parent child⟩

/-- The origin from the opposite direction is the exact reflection (L-7). -/
theorem HorizontalAlignment.offset_rtl (a : HorizontalAlignment) (parent child : Box) :
    a.offset true parent child = parent.w - child.w - a.offset false parent child := rfl

/-- The positioned child baseline coincides with the parent's guide. -/
theorem VerticalAlignment.baseline_eq (parent child : Box) :
    baseline.offset parent child + child.baselineGuide = parent.baselineGuide := by
  unfold offset
  coord_omega Len

/-- Override the baseline guide of an individual child, retaining its size and content. -/
structure AlignmentGuide where
  position : Box → Len

instance : Layout AlignmentGuide where
  intrinsic _ xs := xs[0]?.getD {}
  layout a xs c := LayoutPlan.checked xs c
    { proposals := xs.map fun _ => c
      finish := fun bs =>
        let b := bs[0]?.getD { size := ⟨0,0⟩ }
        { size := b.size, baseline := some (a.position b) } }

instance : LawfulLayout AlignmentGuide :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Replace the baseline, clamped to the child's height by the layout protocol. -/
def LayoutNode.alignmentGuide (node : LayoutNode) (position : Box → Len) : LayoutNode :=
  .ofLayout (AlignmentGuide.mk position) [node]

end LeanGtk
