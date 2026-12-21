import LeanGtk.App.Program
import LeanGtk.Widgets.ContentOverlay
import LeanGtk.Widgets.Lazy
import LeanGtk.Widgets.Toolbar
import LeanGtk.View.Modifiers

/-! # Coast atlas, a mock document viewer (Plan.md §1.4 R-PDF-1–5, §5.8)

The host interprets first-order render requests. Neither the view nor the
page worker retains a reference to the model. The provider generates only
the requested patch, using the same page coordinates as the annotations.
-/

namespace LeanGtk.PdfShell

/-- Large enough to exercise virtual scrolling without storing a page list. -/
def pageCount := 4096

/-- Maximum retained RGBA payload, independent of document length. -/
def budget := 16 * 1024 * 1024

/-- Initial logical window size, including the sidebar and controls. -/
def opening : Size := ⟨680,492⟩

private def paper : Size := ⟨480,600⟩
private def sidebarWidth : Len := 160
private def pitch : Len := 84

/-- Fitting modes adapt on resize. Explicit zoom preserves a chosen ratio. -/
inductive Zoom where
  | page | width | factor (ratio : Rat)
  deriving DecidableEq, Repr

/-- The viewer retains just one viewport, with page numbers starting at zero. -/
structure Model where
  canvas : TiledCanvas.State .default budget
  window : Size
  zoom : Zoom := .page
  sidebarOffset : Len := 0
  outline : Bool := false
  overflow : Bool := false
  marked : Bool := true
  error : Option Error := none

/-- Host-interpreted, generation-tagged document requests. -/
inductive Fx where
  | render (job : TiledCanvas.Job)

/-- The provider must echo the exact request used to produce each image. -/
structure Reply where
  job : TiledCanvas.Job
  image : Image

/-- Viewer controls, window changes and asynchronous document completions. -/
inductive Msg where
  | jump (page : Nat)
  | zoom (mode : Zoom)
  | pan (delta : Point)
  | sidebar (offset : Len)
  | outline (visible : Bool)
  | overflow (visible : Bool)
  | marks
  | window (event : WindowEvent)
  | scale (value : Scale)
  | tile (reply : Reply)

private def accent (page : Nat) : Rgba :=
  match page % 3 with
  | 0 => .ofRgb 18 116 126
  | 1 => .ofRgb 178 70 42
  | _ => .ofRgb 69 82 157

-- Three levels of detail share the same coordinates: header, elevation
-- profile and two columns of simulated text with varying line lengths.
private def pixel (page x y : Nat) : Rgba := Id.run do
  let ink := Rgba.ofRgb 36 52 67
  let white := Rgba.ofRgb 255 253 247
  if x < 40 || x ≥ 440 || y < 40 || y ≥ 560 then return white
  if y < 48 then return accent page
  if y < 96 then return if y ≥ 64 && y < 82 && x < 288 then ink else white
  if y < 304 then
    let t := (x + 43*page)%180
    let ridge := min t (180-t) + (x/13+page)%9
    if y ≥ 250-ridge then return accent page
    return if y%36 < 2 then .ofRgb 193 212 219 else .ofRgb 232 241 242
  if y < 332 || (y-332)%16 ≥ 5 then return white
  let column := (x-40)/212
  let width := 180 - (y/16*17 + page*9 + column*13)%58
  return if (x-40)%212 < width then ink else white

private def patch (page x y w h : Nat) (density : Rat) : Image :=
  let unit := fun n : Nat => (2*n+1)*density.den / (2*density.num.toNat)
  Image.ofFn w h fun i j => pixel page (unit (x+i)) (unit (y+j))

/-- Mock worker for requests from the canvas. Origins remain absolute so
the chart and text align across tile seams at fractional densities. -/
def render : Fx → Reply
  | .render j =>
    let r := j.request
    ⟨j,patch r.key.page (r.key.col*TileCache.side) (r.key.row*TileCache.side)
      r.width r.height j.density⟩

private def viewport (window : Size) : Size :=
  ⟨max 1 (window.w-sidebarWidth),max 1 (window.h-76)⟩

private def ratio (mode : Zoom) (size : Size) : Rat :=
  let width := size.w.toRat / paper.w.toRat
  match mode with
  | .width => width
  | .page => min width (size.h.toRat / paper.h.toRat)
  | .factor n => max (1/8) (min 32 n)

private def jobs (work : List TiledCanvas.Job) : List (Cmd Msg Fx) :=
  work.map fun j => .app (.render j)

private def applyPlan (m : Model)
    (result : Result (TiledCanvas.State .default budget × List TiledCanvas.Job)) :
    Model × List (Cmd Msg Fx) :=
  match result with
  | .error e => ({m with error := some e},[])
  | .ok (canvas,work) => ({m with canvas,error := none},jobs work)

private def scroll (m : Model) (offset : Len) : Len :=
  let height := max 0 (m.canvas.layout.viewport.h-40)
  min (max 0 offset) (max 0 (Len.ofPx (pageCount*84) - height))

/-- Apply navigation to the latest layout. Fit modes reset the origin.
Manual zoom preserves the viewport centre subject to edge clamping. -/
def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  let l := m.canvas.layout
  let m := match msg with
    | .tile _ | .window _ => m
    | _ => {m with overflow := false}
  match msg with
  | .tile r => applyPlan m (m.canvas.receive r.job r.image)
  | .window (.resized size) =>
    let v := viewport size
    let layout := {l with viewport := v,zoom := ratio m.zoom v}
    let (m,work) := applyPlan {m with window := size} (m.canvas.update layout)
    ({m with sidebarOffset := scroll m m.sidebarOffset},work)
  | .window .closeRequested => (m,[.quit])
  | .window _ => (m,[])
  | .scale scale => applyPlan m (m.canvas.update {l with scale})
  | .jump page =>
    let page := min (pageCount-1) page
    let offset := scroll m (Len.ofPx (page*84))
    applyPlan {m with sidebarOffset := offset} (m.canvas.update {l with page,offset := ⟨0,0⟩})
  | .zoom mode =>
    let z := ratio mode l.viewport
    let layout := match mode with
      | .factor _ => l.zoomAt z ⟨⟨l.viewport.w.units/2⟩,⟨l.viewport.h.units/2⟩⟩
      | _ => {l with zoom := z,offset := ⟨0,0⟩}
    applyPlan {m with zoom := mode} (m.canvas.update layout)
  | .pan delta => applyPlan m (m.canvas.update (l.pan delta))
  | .sidebar offset => ({m with sidebarOffset := scroll m offset},[])
  | .outline visible => ({m with outline := visible},[])
  | .overflow visible => ({m with overflow := visible},[])
  | .marks => ({m with marked := !m.marked},[])

-- Conservative page-space clips keep the reference path rasterizer from
-- evaluating the underline's stroke over an entire page on every redraw.
private def regions : List (Rect × ContentOverlay.Mark) :=
  [(⟨36,328,162,342⟩,.highlight ⟨36,328,162,342⟩ (.ofStraight ⟨255,192,17,116⟩)),
   (⟨250,360,390,390⟩,.bands [⟨250,360,390,374⟩,⟨250,376,340,390⟩] (.ofStraight ⟨74,165,249,92⟩)),
   (⟨38,86,190,90⟩,.ink (.line ⟨40,88⟩ ⟨188,88⟩) 2 (.ofRgb 203 75 45)),
   (⟨410,324,432,346⟩,.note ⟨1,⟨410,324⟩,⟨22,22⟩,.roundedRect ⟨0,0,22,22⟩ 3
     (.solid (.ofRgb 230 144 43))⟩)]

/-- Example marks anchored in unzoomed page coordinates. -/
def annotations : List ContentOverlay.Mark := regions.map Prod.snd

private def decorate (place : ContentOverlay.Placement) : DisplayList :=
  .container (regions.map fun (r,mark) =>
    let a := place.toScreen ⟨r.x0.toRat,r.y0.toRat⟩
    let b := place.toScreen ⟨r.x1.toRat,r.y1.toRat⟩
    let clip : IRect := ⟨a.x.floor-1,a.y.floor-1,b.x.floor+2,b.y.floor+2⟩
    .clip (.rect clip) (place.draw [mark]))

/-- Transparent marks use ContentOverlay.placement from the same tile state. -/
def pages (m : Model) : View Msg :=
  let page := TiledCanvas m.canvas Msg.pan (label := s!"Page {m.canvas.layout.page+1}")
  let place := ContentOverlay.placement m.canvas
  let marked := m.marked
  page.overlay (.emit {kind := .custom "Atlas annotations", props := {
    minimum := m.canvas.layout.viewport,clipped := true
    draw := some fun frame _ _ => if marked then decorate (place frame) else .container []}})

private def thumbnail (selected : Nat) : LazyRows.Painter := fun i frame =>
  let h := min 120 ((frame.y1-frame.y0).toNat*5/7)
  let w := 4*h/5
  let x := frame.x0 + (frame.x1-frame.x0-w)/2
  let y := frame.y0 + (frame.y1-frame.y0-h)/2
  let bg := if i == selected then accent i else Rgba.ofRgb 203 212 218
  .container [.roundedRect ⟨.ofPx (x-3),.ofPx (y-3),.ofPx (x+w+3),.ofPx (y+h+3)⟩ 3 (.solid bg),
    .transform (.translate x y) (.image (patch i 0 0 w h ((h : Rat)/600)) .nearest)]

/-- Virtual thumbnails and a compact section outline share the same page selection. -/
def sidebar (m : Model) : View Msg :=
  let l := m.canvas.layout
  let offset := m.sidebarOffset
  let size : Size := ⟨sidebarWidth,max 0 (l.viewport.h-40)⟩
  let adjust := fun a : Adjustment => match a with
    | .wheel d => some (Msg.sidebar (offset+d.y))
    | .point p _ => some (Msg.jump ((offset+p.y).units.toNat / pitch.units.toNat))
    | _ => none
  VStack (spacing := 0) do
    (Button (if m.outline then "Thumbnails" else "Outline") (.outline (!m.outline))).frame (height := some 40)
    if m.outline then
      (VStack (alignment := .leading) do
        Button "North coast" (.jump 0)
        Button "Estuaries" (.jump 1024)
        Button "Islands" (.jump 2048)
        Button "Headlands" (.jump 3072)).frame (width := some size.w) (height := some size.h) |>.clipped
    else
      LazyVStack pageCount pitch size (thumbnail l.page) offset (some adjust) "Page thumbnails"

/-- The same first-order actions can be used in menus and keyboard routes. -/
def tools (m : Model) : List (Menu.Item Msg) :=
  let l := m.canvas.layout
  [⟨"previous","Previous",.jump (l.page-1),l.page > 0,none⟩,
   ⟨"next","Next",.jump (l.page+1),l.page+1 < pageCount,none⟩,
   ⟨"page","Fit page",.zoom .page,true,none⟩,
   ⟨"width","Fit width",.zoom .width,true,none⟩,
   ⟨"actual","100%",.zoom (.factor 1),true,none⟩,
   ⟨"out","Zoom out",.zoom (.factor (l.zoom/2)),l.zoom > 1/8,none⟩,
   ⟨"in","Zoom in",.zoom (.factor (2*l.zoom)),l.zoom < 32,none⟩,
   ⟨"marks","Marks",.marks,true,none⟩]

/-- Main workspace, including progress while the worker fills placeholders. -/
def workspace (m : Model) : View Msg :=
  let l := m.canvas.layout
  let state := if m.error.isSome then "Render error"
    else if m.canvas.cache.pending.isEmpty then "Ready" else "Rendering"
  VStack (spacing := 0) do
    HStack (spacing := 0) do
      sidebar m
      (pages m).background (.ofRgb 222 229 233)
    (Text s!"Page {l.page+1} / {pageCount}   {snap (l.zoom*100)}%   {state}").monospacedDigits

/-- Measure the toolbar using the same fonts as the runtime. -/
def view (fonts : LayoutFonts .default) (m : Model) : View Msg :=
  match Toolbar.measure fonts (tools m) with
  | .ok bar => (Toolbar.window m.window ⟨m.overflow,Msg.overflow⟩ bar (workspace m)).background .canvas
  | .error _ => Text "Toolbar measurement failed"

/-- Start a viewer with one independent, bounded tile cache. -/
def program (fonts : LayoutFonts .default) (size : Size := opening) (scale := Scale.one) :
    Result (Program Model Msg Fx Reply) := do
  let v := viewport size
  let (canvas,work) ← TiledCanvas.start .default budget {
    page := 0,content := paper,viewport := v,zoom := ratio .page v,scale}
  return {
    init := ({canvas,window := size},jobs work)
    update,scene := fun m => {Window "Coast atlas" (view fonts m) with options.initial := some size}
    subscriptions := fun _ => [.windowEvents Msg.window]
    onEffect := fun _ reply => some (.tile reply)}

end LeanGtk.PdfShell
