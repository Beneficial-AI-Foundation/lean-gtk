import LeanGtk.Layout.Box
import LeanGtk.Graphics.DisplayList
import LeanGtk.Core.Scale

/-!
# Labelled layout frames (Plan.md §4.5, §5.4)

Accumulate logical origins before snapping absolute edges. A flat sequence in paint order
keeps the display tree shallow. Each entry carries its own intersection of ancestor clips.
The small decimal labels use a fixed device-pixel alphabet independent of font selection.
-/

namespace LeanGtk

namespace DebugPaint

-- Each row is a three-bit mask, most significant bit on the left.
private def digits : Array (Array Nat) := #[
  #[7,5,5,5,7], #[2,6,2,2,7], #[7,1,7,4,7], #[7,1,7,1,7], #[5,5,7,1,1],
  #[7,4,7,1,7], #[7,4,7,5,7], #[7,1,2,2,2], #[7,5,7,5,7], #[7,5,7,1,7]]

private def label (lim : Limits) (index : Nat) (color : Rgba) : Result Image := do
  let chars := (toString index).toList.toArray
  let width := 4 * chars.size + 1
  lim.check .imageSide (max width 7)
  Image.generate lim width 7 fun x y => Id.run do
    if x % 4 == 0 || y == 0 then return color
    let some c := chars[x / 4]? | return color
    let some glyph := digits[c.toNat - '0'.toNat]? | return color
    let some row := glyph[y - 1]? | return color
    return if row.testBit (3 - x % 4) then .ofRgb 255 255 255 else color

private def accent (b : Box) (depth : Nat) : Rgba :=
  if b.overflow then .ofRgb 192 35 47
  else if b.clip then .ofRgb 0 113 98
  else if depth % 2 == 0 then .ofRgb 29 79 165
  else .ofRgb 112 56 153

private def frame (lim : Limits) (s : Scale) (o : Point) (b : Box) (r visible : IRect)
    (index depth : Nat) : Result DisplayList := do
  let color := accent b depth
  let img ← label lim index color
  -- Rotate corners so coincident frames can still show multiple labels.
  let x := if depth % 2 == 0 then r.x0 else max r.x0 (r.x1 - img.w)
  let y := if depth % 4 < 2 then r.y0 else max r.y0 (r.y1 - img.h)
  let plaque := DisplayList.transform (.translate x y) (.image img .nearest)
  let box : Rect := ⟨.ofPx r.x0, .ofPx r.y0, .ofPx r.x1, .ofPx r.y1⟩
  let border := DisplayList.border box 0 1 (.solid color)
  let mut parts := [plaque]
  if let some base := b.baseline then
    let line := s.edge (o.y + base)
    let stripe : Rect := ⟨box.x0, .ofPx line, box.x1, .ofPx (line + 1)⟩
    parts := .roundedRect stripe 0 (.solid (.ofRgb 214 119 0)) :: parts
  return .clip (.rect visible) (.container (border :: parts))

private def visit (lim : Limits) (s : Scale) (depth : Nat) (o : Point)
    (clip : Option IRect) (acc : Array DisplayList) (b : Box) : Result (Array DisplayList) := do
  lim.check .treeDepth (depth + 1)
  lim.check .children b.children.size
  lim.check .children (acc.size + 1)
  -- At least six nodes per frame, plus the outer container.
  lim.check .nodes (1 + 6 * (acc.size + 1))
  let r : IRect := ⟨s.edge o.x, s.edge o.y, s.edge (o.x + b.w), s.edge (o.y + b.h)⟩
  let visible := (clip.getD r).inter r
  let entry ← frame lim s o b r visible acc.size depth
  let childClip := if b.clip then some visible else clip
  let mut out := acc.push entry
  for p in b.children.attach do
    let origin : Point := ⟨o.x + p.val.origin.x, o.y + p.val.origin.y⟩
    out ← visit lim s (depth + 1) origin childClip out p.val.box
  return out
termination_by sizeOf b
decreasing_by
  have h := Array.sizeOf_lt_of_mem p.property
  have hp : sizeOf p.val.box < sizeOf p.val := by cases p.val; simp; omega
  have hb : sizeOf b.children < sizeOf b := by cases b; simp; omega
  omega

end DebugPaint

/-- Paint a layout in device pixels, numbered from zero in preorder. Red marks overflow,
green clipping, amber the baseline. Descendants respect ancestor clips. The frame clips
its own label when space is tight. Both input and generated trees must fit the limits. -/
def debugPaint (lim : Limits) (box : Box) (scale : Scale := .one) : Result DisplayList := do
  let frames ← DebugPaint.visit lim scale 0 ⟨0,0⟩ none #[] box
  let d := DisplayList.container frames.toList
  d.validate lim
  return d

end LeanGtk
