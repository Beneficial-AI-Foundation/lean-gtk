import LeanGtk.Widgets.TileCache
import LeanGtk.View.Basic

/-! # Controlled page viewport (Plan.md §1.4 R-PDF-1/2, §5.8)

Keep one state per page viewport in the model. Use `start` initially and
`update` for pan, zoom, page changes or resizing. Dispatch the returned jobs
as application effects and feed their replies to `receive`. The drawing
retains only visible tiles. No allocation scales with total page area.

`start` and `update` ask for every missing visible tile at once, in row-major
order, and leave ordering and concurrency to the host. The opt-in
`TiledCanvas.Scheduled` of `App/Tasks.lean` orders the jobs, bounds how many
run and prefetches a margin. This module supplies its pure geometry: `Cell`,
`Layout.surround`, `Layout.distance` and `geometry` (Plan.md §8.4, phase 19).
-/

namespace LeanGtk.TiledCanvas

/-- Original page dimensions and viewport in logical pixels. Offset is
measured after zoom. Change revision on edits or document replacement. -/
structure Layout where
  /-- Which page is shown. Another number discards the tiles. -/
  page : Nat
  /-- Size of the page at zoom 1, in logical pixels. -/
  content : Size
  /-- Size of the visible part, in logical pixels. -/
  viewport : Size
  /-- Version of the page's content. Another number discards the tiles. -/
  revision : Nat := 0
  /-- Magnification. It must be positive. -/
  zoom : Rat := 1
  /-- Device pixels per logical pixel of the window. -/
  scale : Scale := .one
  /-- Distance from the top left corner of the zoomed page to that of the viewport, in logical
  pixels. -/
  offset : Point := ⟨0,0⟩

/-- Device pixels per unzoomed page unit. -/
def Layout.density (l : Layout) : Rat := l.zoom * l.scale.factor

private def clampAxis (extent view pos : Len) (zoom : Rat) : Len :=
  max 0 (min pos (Len.ofRat (extent.toRat * zoom) - view))

/-- Pin a short page to the leading and top edges. -/
def Layout.clamped (l : Layout) : Layout :=
  {l with offset := ⟨clampAxis l.content.w l.viewport.w l.offset.x l.zoom,
                     clampAxis l.content.h l.viewport.h l.offset.y l.zoom⟩}

/-- Pan by a wheel or keyboard displacement. -/
def Layout.pan (l : Layout) (delta : Point) : Layout :=
  {l with offset := ⟨l.offset.x + delta.x,l.offset.y + delta.y⟩}.clamped

/-- Preserve the page point under a viewport-local anchor up to rounding
and boundary clamping. The update rejects nonpositive zoom factors. -/
def Layout.zoomAt (l : Layout) (zoom : Rat) (anchor : Point) : Layout :=
  let project := fun (pos pivot : Len) =>
    Len.ofRat ((pos + pivot).toRat * zoom / l.zoom) - pivot
  {l with zoom, offset := ⟨project l.offset.x anchor.x,project l.offset.y anchor.y⟩}.clamped

/-- A visible tile with full raster dimensions and viewport-relative device origin.
The last column and row can be smaller than 512 pixels. -/
structure Tile where
  key : TileCache.Key
  width : Nat
  height : Nat
  origin : IPoint
  deriving DecidableEq, Repr

private structure Axis where
  extent : Nat
  start : Nat
  first : Nat
  count : Nat

private def axis (l : Layout) (extent pos view : Len) : Axis :=
  let total := (snap (extent.toRat * l.density)).toNat
  let size := (l.scale.edge view).toNat
  let start := min (total - size) (l.scale.edge pos).toNat
  let stop := min total (start + size)
  let first := start / TileCache.side
  let count := if stop ≤ start then 0 else (stop - 1) / TileCache.side + 1 - first
  ⟨total,start,first,count⟩

/-- Enumerate the half-open viewport in row-major order. Check the product
before creating any tiles, including for arbitrarily deep zoom. -/
def Layout.visible (l : Layout) (lim : Limits) : Result (List Tile) := do
  if l.content.w ≤ 0 || l.content.h ≤ 0 || l.zoom ≤ 0 ||
      l.viewport.w < 0 || l.viewport.h < 0 then
    throw (.invalidArgument "invalid page size, viewport or zoom")
  lim.check .side (l.scale.edge (max l.viewport.w l.viewport.h)).toNat
  let x := axis l l.content.w l.offset.x l.viewport.w
  let y := axis l l.content.h l.offset.y l.viewport.h
  let n := x.count * y.count
  lim.check .children n
  lim.check .eventQueue n
  let mut rev := []
  for i in [:n] do
    let col := x.first + i % x.count
    let row := y.first + i / x.count
    let u := col * TileCache.side
    let v := row * TileCache.side
    let tile : Tile := ⟨⟨l.page,col,row⟩,min TileCache.side (x.extent - u),
      min TileCache.side (y.extent - v),⟨(u : Int) - x.start,(v : Int) - y.start⟩⟩
    rev := tile :: rev
  return rev.reverse

/-- The worker renders the rectangle at (col × 512, row × 512) at this
density and returns the request unchanged alongside its RGBA8 image. -/
structure Job where
  /-- The tile to render: its page, column, row, and size in device pixels. -/
  request : TileCache.Request
  /-- Device pixels per logical pixel of the page at zoom 1. -/
  density : Rat
  /-- `Layout.revision` at the time of the request. -/
  revision : Nat
  deriving DecidableEq, Repr

/-- Committed viewport, visible geometry and outstanding work. -/
structure State (lim : Limits) (budget : Nat) where
  private mk ::
  /-- The current layout, with the offset kept inside the page. -/
  layout : Layout
  /-- The visible tiles, row by row. -/
  tiles : List Tile
  /-- The rendered tiles and the requests still open. -/
  cache : TileCache.State lim budget

variable {lim : Limits} {budget : Nat}

private def plan (cache : TileCache.State lim budget) (layout : Layout) :
    Result (State lim budget × List Job) := do
  let l := layout.clamped
  let tiles ← l.visible lim
  let cost := tiles.foldl (fun n t => n + 4 * t.width * t.height) 0
  if cost > budget then throw (.invalidArgument "visible page tiles exceed cache budget")
  let mut cache := cache
  for r in cache.pending do
    if !tiles.any (·.key == r.key) then cache := cache.cancel r
  let mut rev := []
  for t in tiles do
    let (next,request) ← cache.request t.key t.width t.height
    cache := next
    if let some r := request then rev := Job.mk r l.density l.revision :: rev
  return (⟨l,tiles,cache⟩,rev.reverse)

/-- Start once per viewport. The budget must hold its visible working set. -/
def start (lim : Limits) (budget : Nat) (layout : Layout) :
    Result (State lim budget × List Job) :=
  plan (TileCache.empty lim budget) layout

/-- Reuse resident and pending work across pans. Raster changes invalidate
both. Jobs leaving the viewport are canceled and their late replies ignored. -/
def State.update (s : State lim budget) (layout : Layout) :
    Result (State lim budget × List Job) :=
  let old := s.layout
  let reset := old.page != layout.page || old.content != layout.content ||
    old.revision != layout.revision || old.zoom != layout.zoom || old.scale != layout.scale
  plan (if reset then s.cache.invalidate else s.cache) layout

/-- Accept an asynchronous completion. Return fresh jobs if FIFO eviction
removed an older visible tile while offscreen entries were still cached. -/
def State.receive (s : State lim budget) (job : Job) (image : Image) :
    Result (State lim budget × List Job) := do
  if job.density != s.layout.density || job.revision != s.layout.revision ||
      !s.cache.pending.contains job.request then return (s,[])
  plan (← s.cache.receive job.request image) s.layout

/-- Drop a failed request and allow the next update to retry it. -/
def State.cancel (s : State lim budget) (job : Job) : State lim budget :=
  {s with cache := s.cache.cancel job.request}

/-- Draw tiles paired with their pixels, if resident, clipped to the viewport
of the layout. Every canvas variant paints through this function. -/
def Layout.paint (l : Layout) (visible : List (Tile × Option Image))
    (placeholder : Rgba) : IRect → DisplayList :=
  let w := l.scale.edge l.viewport.w
  let h := l.scale.edge l.viewport.h
  fun frame =>
  let clip : IRect := ⟨frame.x0,frame.y0,min frame.x1 (frame.x0 + w),min frame.y1 (frame.y0 + h)⟩
  .clip (.rect clip) (.container (visible.map fun (t,img) =>
    let x := frame.x0 + t.origin.x
    let y := frame.y0 + t.origin.y
    match img with
    | some image => .transform ⟨1,0,0,1,x,y⟩ (.image image .nearest)
    | none => .roundedRect ⟨.ofPx x,.ofPx y,.ofPx (x+t.width),.ofPx (y+t.height)⟩
        0 (.solid placeholder)))

/-- Draw in device pixels. The clip also protects the viewport if its
allocated frame is larger than the requested size. -/
def State.painter (s : State lim budget) (placeholder : Rgba) : IRect → DisplayList :=
  s.layout.paint (s.tiles.map fun t => (t,s.cache.lookup t.key)) placeholder

/-- The viewport's geometry with an empty cache and no outstanding work. It
also gives `ContentOverlay` its placement next to a scheduled canvas. -/
def geometry (lim : Limits) (budget : Nat) (layout : Layout) : Result (State lim budget) := do
  let l := layout.clamped
  let tiles ← l.visible lim
  return ⟨l,tiles,TileCache.empty lim budget⟩

/-- Everything that decides the pixels of a tile. Equal cells have equal
pixels, whatever the viewport was when their job started. -/
structure Cell where
  key : TileCache.Key
  width : Nat
  height : Nat
  density : Rat
  revision : Nat
  content : Size
  deriving DecidableEq, Repr

/-- Bytes of the RGBA8 image of this cell. -/
def Cell.bytes (c : Cell) : Nat := 4 * c.width * c.height

/-- Identify a tile of this layout by its pixels. -/
def Layout.cell (l : Layout) (t : Tile) : Cell :=
  ⟨t.key,t.width,t.height,l.density,l.revision,l.content⟩

/-- The render job of a cell, in the form that existing workers accept.
The serial number is the ticket of the scheduled run. -/
def Cell.job (c : Cell) (ticket : Nat) : Job :=
  ⟨⟨c.key,0,ticket,c.width,c.height⟩,c.density,c.revision⟩

/-- Extend a nonempty range of tiles on both sides, within the page. -/
private def Axis.grow (a : Axis) (rings : Nat) : Axis :=
  let first := a.first - rings
  let last := min ((a.extent + TileCache.side - 1) / TileCache.side) (a.first + a.count + rings)
  {a with first, count := if a.count == 0 then 0 else last - first}

/-- The tiles of the viewport grown by whole rings of tiles and cut to the
page, row by row. The visible tiles are among them. The product is checked
before any tile is created. -/
def Layout.surround (l : Layout) (lim : Limits) (rings : Nat) : Result (List Tile) := do
  let x := (axis l l.content.w l.offset.x l.viewport.w).grow rings
  let y := (axis l l.content.h l.offset.y l.viewport.h).grow rings
  let n := x.count * y.count
  lim.check .children n
  lim.check .eventQueue n
  return (List.range n).map fun i =>
    let col := x.first + i % x.count
    let row := y.first + i / x.count
    let u := col * TileCache.side
    let v := row * TileCache.side
    ⟨⟨l.page,col,row⟩,min TileCache.side (x.extent - u),min TileCache.side (y.extent - v),
      ⟨(u : Int) - x.start,(v : Int) - y.start⟩⟩

/-- Squared distance between the centres of a tile and of the viewport, in
half device pixels. -/
def Layout.distance (l : Layout) (t : Tile) : Nat :=
  let dx := (2 * t.origin.x + t.width - l.scale.edge l.viewport.w).natAbs
  let dy := (2 * t.origin.y + t.height - l.scale.edge l.viewport.h).natAbs
  dx * dx + dy * dy

end LeanGtk.TiledCanvas

namespace LeanGtk

/-- The view of a canvas with the given layout and painter. -/
def TiledCanvas.surface {μ : Type} (layout : TiledCanvas.Layout) (paint : IRect → DisplayList)
    (onPan : Point → μ) (label : String) : View μ :=
  .emit {kind := .custom "TiledCanvas"
         props := {
           minimum := layout.viewport, clipped := true,
           accessibilityLabel := some label, accessibilityRole := some .image,
           draw := some fun frame _ _ => paint frame}
         handlers := {onAdjust := some fun
           | .wheel d => if (layout.pan d).offset == layout.offset then none else some (onPan d)
           | _ => none}}

/-- Display one page viewport. Apply the emitted wheel displacement to the
latest layout with `Layout.pan`, then call `State.update`. Supply the window's
current device scale and viewport size on resize or display changes. -/
def TiledCanvas {μ : Type} {lim : Limits} {budget : Nat}
    (s : TiledCanvas.State lim budget) (onPan : Point → μ)
    (placeholder : Rgba := .ofRgb 224 224 224) (label : String := "Page") : View μ :=
  TiledCanvas.surface s.layout (s.painter placeholder) onPan label

end LeanGtk
