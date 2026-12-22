import LeanGtk.Graphics.DisplayList
import LeanGtk.Layout.Viewport
import LeanGtk.Layout.Snap
import LeanGtk.Style.Theme

/-! # Scroll bar geometry, hit testing and paint (Plan.md §4.5 L-9, L-10, §5.5)

The track is a trailing 24-pixel target. Its narrower visual thumb and
pointer projection use the same logical length before device snapping.
-/

namespace LeanGtk.Scroll

/-- Trailing hit region in window coordinates. -/
def track (b : Box) (origin : Point) (rtl : Bool) : Rect :=
  let width := min Target.minimum b.w
  let x := if rtl then origin.x else origin.x + b.w - width
  .ofOriginSize ⟨x,origin.y⟩ ⟨width,b.h⟩

/-- Bar geometry of a vertical viewport, including the minimum thumb size. -/
def bar (s : State) : Bar := ⟨s.axis,s.axis.viewport,Target.minimum⟩

/-- Project an arbitrary pointer onto the track, centring the thumb at that
location. Tiny tracks whose thumb cannot travel still support direct seeking. -/
def barDrag (b : Box) (origin : Point) (p : Point) : Len :=
  let s := b.scrollState
  let t := bar s
  let y := p.y - origin.y
  if t.travel == 0 then project t.length s.axis.maxOffset y
  else t.offsetAt (y - Len.mk (t.thumb.units / 2))

/-- Begin dragging only inside a visible bar's hit target. -/
def barHit (b : Box) (origin : Point) (p : Point) (rtl : Bool) : Option Len :=
  if 0 < b.scrollState.axis.maxOffset ∧ (track b origin rtl).contains p then
    some (barDrag b origin p)
  else none

/-- Captured motion is safe even when outside the window. -/
theorem barDrag_bounds (b : Box) (origin p : Point) :
    0 ≤ barDrag b origin p ∧ barDrag b origin p ≤ b.scrollState.axis.maxOffset := by
  unfold barDrag
  dsimp only
  split
  · exact project_bounds _ _ _ (Axis.nonneg _)
  · exact Bar.offsetAt_bounds _ _

private def logical (r : IRect) : Rect :=
  ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩

/-- Snap only final edges, including the mirrored track. A viewport that
fits all its content has neither a thumb nor a track. -/
def barPaint (b : Box) (origin : Point) (s : Scale) (theme : Theme)
    (rtl : Bool) : DisplayList :=
  let state := b.scrollState
  if state.axis.maxOffset == 0 then .container [] else
  let t := bar state
  let region := track b origin rtl
  let inset := Len.mk (region.width.units / 3)
  let y := origin.y + t.position state.offset
  let thumb : Rect := ⟨region.x0 + inset,y,region.x1 - inset,y + t.thumb⟩
  let strip := s.snapRectAt ⟨0,0⟩ region
  let knob := s.snapRectAt ⟨0,0⟩ thumb
  .clip (.rect strip) (.container [
    .roundedRect (logical strip) 0 (.solid (theme.color .control)),
    .roundedRect (logical knob) (Len.ofRat (4*s.factor)) (.solid (theme.color .boundary))])

end LeanGtk.Scroll
