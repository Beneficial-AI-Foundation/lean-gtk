import LeanGtk.Widgets.TiledCanvas

/-! # Page annotations in content coordinates (Plan.md §1.4 R-PDF-3, §4.2 G-2, §5.8)

A mark lives in the original page's logical coordinates. A screen point is
in device pixels in the same window as the snapped frame. Use the same
placement for painting and hit testing. Conversion is rational throughout,
including for a page origin far outside the visible frame.
-/

namespace LeanGtk.ContentOverlay

/-- Device origin of the unscrolled page, device pixels per page unit,
and the visible part of the page in the current window. -/
structure Placement where
  origin : IPoint
  density : Rat
  clip : IRect

/-- Capture page geometry without retaining the tile cache. Derive the
scroll offset from an actual tile, including the one-pixel adjustment at
the trailing edge caused by rounding page and viewport independently. -/
def placement {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget) :
    IRect → Placement :=
  let l := s.layout
  let offset : IPoint := match s.tiles.head? with
    | some t => ⟨(t.key.col * TileCache.side : Nat) - t.origin.x,
                 (t.key.row * TileCache.side : Nat) - t.origin.y⟩
    | none => ⟨l.scale.edge l.offset.x,l.scale.edge l.offset.y⟩
  let w := snap (l.content.w.toRat * l.density)
  let h := snap (l.content.h.toRat * l.density)
  let vw := l.scale.edge l.viewport.w
  let vh := l.scale.edge l.viewport.h
  fun frame =>
    let x := frame.x0 - offset.x
    let y := frame.y0 - offset.y
    let right := min frame.x1 (min (frame.x0 + vw) (x + w))
    let bottom := min frame.y1 (min (frame.y0 + vh) (y + h))
    ⟨⟨x,y⟩,l.density,⟨frame.x0,frame.y0,right,bottom⟩⟩

/-- Uniform page scale followed by the translated viewport origin. -/
def Placement.transform (p : Placement) : Aff :=
  Aff.scale p.density p.density * Aff.translate p.origin.x p.origin.y

/-- Position an annotation anchor in window device coordinates. -/
def Placement.toScreen (p : Placement) (x : Pt) : Pt := p.transform.apply x

/-- Recover the page point for a device position at positive zoom. -/
def Placement.toContent (p : Placement) (x : Pt) : Pt := p.transform.inv.apply x

/-- Positive zoom and device scale give an invertible placement. -/
theorem Placement.nonsingular (p : Placement) (h : 0 < p.density) :
    p.transform.det ≠ 0 := by
  rw [transform, Aff.det_mul, Aff.det_scale, Aff.det_translate, Rat.mul_one]
  exact Rat.ne_of_gt (Rat.mul_pos h h)

/-- An anchored annotation. Its drawing uses coordinates local to its
top-left corner. Its size in whole page units bounds both drawing and hits. -/
structure Note where
  /-- The application's number for the note, returned by `Placement.noteAt`. -/
  id : Nat
  /-- Top left corner in page coordinates. -/
  anchor : Pt
  /-- Width and height in page units. The drawing is cut to it. -/
  size : ISize
  /-- What to paint, relative to the anchor. -/
  drawing : DisplayList

/-- Selection spans, search highlights, freehand paths and note drawings.
Supply marks in paint order, from bottom to top. -/
inductive Mark where
  /-- Several filled rectangles of one color, such as a selection over some lines. -/
  | bands (rects : List Rect) (color : Rgba)
  /-- One filled rectangle. -/
  | highlight (rect : Rect) (color : Rgba)
  /-- A line along a path, with round ends and corners. `width` is in page units and grows with the
  zoom. -/
  | ink (path : Path) (width : Rat) (color : Rgba)
  /-- An annotation with its own drawing. -/
  | note (value : Note)

private def block (r : Rect) (c : Rgba) : DisplayList :=
  .roundedRect r 0 (.solid c)

/-- Compile a mark in page space. Zoom acts on stroke widths as well as points. -/
def Mark.draw : Mark → DisplayList
  | .bands rs c => .container (rs.map fun r => block r c)
  | .highlight r c => block r c
  | .ink path width c => .stroke path {width, cap := .round, join := .round} (.solid c)
  | .note n =>
    let box : IRect := ⟨0,0,n.size.w,n.size.h⟩
    .transform (.translate n.anchor.x n.anchor.y) (.clip (.rect box) n.drawing)

/-- Clip annotations to both the page and its assigned viewport. -/
def Placement.draw (p : Placement) (marks : List Mark) : DisplayList :=
  .clip (.rect p.clip) (.transform p.transform (.container (marks.map Mark.draw)))

/-- Resolve overlapping note boxes front to back. Pointer coordinates
outside the clipped page never select notes. -/
def Placement.noteAt (p : Placement) (marks : List Mark) (screen : Pt) : Option Nat := Id.run do
  if p.density ≤ 0 || !decide (p.clip.contains ⟨screen.x.floor,screen.y.floor⟩) then return none
  let x := p.toContent screen
  for mark in marks.reverse do
    if let .note n := mark then
      let u := x.x - n.anchor.x
      let v := x.y - n.anchor.y
      if 0 ≤ u && u < n.size.w && 0 ≤ v && v < n.size.h then
        return some n.id
  return none

end LeanGtk.ContentOverlay

namespace LeanGtk

/-- Paint a transparent page decoration. Use with `TiledCanvas … |>.overlay`
and the same canvas state. No input handler obscures the underlying page. -/
def ContentOverlay {μ : Type} {lim : Limits} {budget : Nat}
    (s : TiledCanvas.State lim budget) (marks : List ContentOverlay.Mark) : View μ :=
  let place := ContentOverlay.placement s
  .emit {kind := .custom "ContentOverlay", props := {
    minimum := s.layout.viewport, clipped := true
    draw := some fun frame _ _ => (place frame).draw marks}}

end LeanGtk
