import LeanGtk.App.Program
import LeanGtk.App.Fs
import LeanGtk.App.MenuCommands
import LeanGtk.Core.Decimal
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.TextField
import LeanGtk.Widgets.ContentOverlay
import LeanGtk.Widgets.Lazy
import LeanGtk.Widgets.Toolbar
import LeanGtk.View.Modifiers

/-! # Coast atlas, a mock document viewer (Plan.md §1.4 R-PDF-1–12, §5.8)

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

/-- Transient controls on the document. -/
inductive Panel where
  | find | go | note | link | hint | confirm
  deriving DecidableEq

/-- The viewer retains just one viewport, with page numbers starting at zero. -/
structure Model where
  canvas : TiledCanvas.State .default budget
  window : Size
  zoom : Zoom := .page
  sidebarOffset : Len := 0
  outline : Bool := false
  overflow : Bool := false
  marked : Bool := true
  mac : Bool := false
  full : Bool := false
  menu : Option String := none
  context : Option Point := none
  panel : Option Panel := none
  dialog : Option FileChooser.State := none
  nextDialog : Nat := 0
  grant : Option Grant := none
  query : String := ""
  status : String := ""
  note : String := ""
  undo : List String := []
  redo : List String := []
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
  | pinch (event : MagnifyEvent)
  | pan (delta : Point)
  | sidebar (offset : Len)
  | outline (visible : Bool)
  | overflow (visible : Bool)
  | marks
  | menu (group : Option String)
  | panel (value : Option Panel)
  | query (value : String)
  | submit
  | edit (value : String)
  | undo | redo | full | quit
  | file (mode : DialogMode)
  | choose (action : FileChooser.Input)
  | gesture (event : Event) (token : UserActivation)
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

private def leastZoom : Rat := 1/8
private def mostZoom : Rat := 32

private def ratio (mode : Zoom) (size : Size) : Rat :=
  let width := size.w.toRat / paper.w.toRat
  match mode with
  | .width => width
  | .page => min width (size.h.toRat / paper.h.toRat)
  | .factor n => max leastZoom (min mostZoom n)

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

private def chapters := [("North coast",0),("Estuaries",1024),("Islands",2048),("Headlands",3072)]

/-- Share command identities, presentation and enablement with the native menu. -/
def commands (m : Model) : MenuCommands.Table Msg :=
  let chord := fun c => some ({key := .character c,control := !m.mac,«meta» := m.mac} : Shortcut.Chord)
  let row := fun (group title : String) (message : Msg) (shortcut : Option Shortcut.Chord) =>
    ({group,key := title,title,message,shortcut} : MenuCommands.Command Model Msg)
  let zooms := [13,25,33,50,67,75,125,150,200,300,400,800,1600,3200]
  MenuCommands.build m ([
    row "File" "Open sample" (.file .openFile) (chord 'o'),
    row "File" "Save sample" (.file .saveFile) (chord 's'),
    row "File" "Close" (.panel (some .confirm)) (chord 'w'),
    row "File" "Quit" .quit (chord 'q'),
    row "Edit" "Find" (.panel (some .find)) (chord 'f'),
    row "Edit" "Edit note" (.panel (some .note)) (chord 'n'),
    {row "Edit" "Undo" .undo (chord 'z') with enabled := fun s => !s.undo.isEmpty},
    {row "Edit" "Redo" .redo (chord 'y') with enabled := fun s => !s.redo.isEmpty},
    row "Edit" "Copy page link" (.panel (some .link)) (chord 'c'),
    row "View" "Full screen" .full (some {key := .function 11}),
    row "View" "Outline" (.outline true) none,
    row "View" "Thumbnails" (.outline false) none,
    row "View" "Help" (.panel (some .hint)) (some {key := .function 1}),
    row "Go" "Go to page" (.panel (some .go)) (chord 'g'),
    row "Go" "First page" (.jump 0) (some {key := .home}),
    row "Go" "Last page" (.jump (pageCount-1)) (some {key := .end})] ++
    (tools m).map (fun i =>
      let key := match i.key with
        | "previous" => some ({key := .pageUp} : Shortcut.Chord)
        | "next" => some {key := .pageDown}
        | _ => none
      {row "View" i.title i.message key with enabled := fun _ => i.enabled}) ++
    chapters.map (fun (title,page) => row "Go" title (.jump page) none) ++
    zooms.map fun n => row "Zoom" s!"{n}%" (.zoom (.factor ((n : Rat)/100))) none)

private def chooser (m : Model) : FileChooser.Output → Model
  | .finished grant =>
    let status := match grant with
      | none => "Cancelled"
      | some g => if g.dialog.mode == .openFile then "Opened" else "Saved"
    {m with dialog := none,grant,status}
  | .active state request =>
    let state := match request with
      | some (.list ticket) =>
        match FileChooser.step state (.reply ticket (some #[⟨"Atlas.pdf",.file⟩])) with
        | .active next _ => next
        | _ => state
      | none => state
    {m with dialog := some state}

/-- Resolve one-based page numbers or cycle through matching chapter names. -/
def destination (m : Model) : Option Nat := do
  let query := m.query.trimAscii.toString.toLower
  if m.panel == some .go then
    let n ← Decimal.nat? pageCount query
    guard (n > 0)
    return n-1
  guard (m.panel == some .find && !query.isEmpty)
  let hits := (chapters.filter fun (name,_) => name.toLower.contains query).map Prod.snd
  (hits.find? (· > m.canvas.layout.page)) <|> hits.head?

private def dismiss (m : Model) : Model :=
  {m with panel := none,menu := none,dialog := none,context := none,overflow := false}

private def link (m : Model) := s!"https://example.invalid/atlas#page={m.canvas.layout.page+1}"

private def invoke (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  let l := m.canvas.layout
  let m := match msg with
    | .tile _ | .window _ | .scale _ | .query _ | .edit _ | .undo | .redo | .choose _ => m
    | _ => {m with overflow := false,menu := none,context := none,status := ""}
  match msg with
  | .tile r => applyPlan m (m.canvas.receive r.job r.image)
  | .window (.resized size) =>
    let v := viewport size
    let layout := {l with viewport := v,zoom := ratio m.zoom v}
    let (m,work) := applyPlan {m with window := size} (m.canvas.update layout)
    ({m with sidebarOffset := scroll m m.sidebarOffset},work)
  | .window .closeRequested =>
    if m.note.isEmpty then (m,[.quit]) else ({dismiss m with panel := some .confirm},[])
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
  | .pinch e =>
    -- The point of the page under the fingers keeps its place, except at an edge of the page.
    let z := e.zoom l.zoom leastZoom mostZoom
    if z == l.zoom then (m,[]) else
      applyPlan {m with zoom := .factor z} (m.canvas.update (l.zoomAt z e.position))
  | .pan delta => applyPlan m (m.canvas.update (l.pan delta))
  | .sidebar offset => ({m with sidebarOffset := scroll m offset},[])
  | .outline visible => ({m with outline := visible},[])
  | .overflow visible => ({m with overflow := visible},[])
  | .marks => ({m with marked := !m.marked},[])

  | .quit => (m,[.quit])
  | .full => ({m with full := !m.full},[])
  | .menu menu => ({dismiss m with menu},[])
  | .panel panel => ({dismiss m with panel,query := ""},[])
  | .query query => ({m with query,status := ""},[])
  | .edit note =>
    if note == m.note then (m,[]) else
    ({m with note,undo := (m.note :: m.undo).take Limits.default.undo,redo := []},[])
  | .undo =>
    match m.undo with
    | [] => (m,[])
    | note :: undo => ({m with note,undo,redo := m.note :: m.redo},[])
  | .redo =>
    match m.redo with
    | [] => (m,[])
    | note :: redo => ({m with note,redo,undo := m.note :: m.undo},[])
  | .file mode =>
    let title := if mode == .openFile then "Open sample" else "Save sample"
    match FileChooser.start {id := m.nextDialog,mode := mode,title := title} "/Samples" with
    | .ok out => (chooser {dismiss m with nextDialog := m.nextDialog+1} out,[])
    | .error e => ({m with error := some e},[])
  | .choose input =>
    match m.dialog with
    | some d => (chooser m (FileChooser.step d input),[])
    | none => (m,[])
  | .submit | .gesture .. => (m,[])

private def submit (m : Model) : Model × List (Cmd Msg Fx) :=
  match destination m with
  | some page => invoke (.jump page) (if m.panel == some .go then dismiss m else m)
  | none => ({m with status := "No match"},[])

/-- Resolve shortcuts only on genuine gestures. A menu selection offers
the URI and only the explicit copy chord can request a clipboard write. -/
def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) := Id.run do
  if let .submit := msg then return submit m
  let .gesture e token := msg | return invoke msg m
  if e.synthetic then return (m,[])
  if let .pointer {action := .down 3,position,..} := e.raw then
    if m.dialog.isSome || m.panel == some .confirm then return (m,[])
    return ({dismiss m with context := some position},[])
  let .key k := e.raw | return (m,[])
  if !k.down || k.repeat || k.composition != .plain then return (m,[])
  if k.logical == .escape then return (dismiss m,[])
  if let some d := m.dialog then
    if k.logical != .enter then return (m,[])
    let a := if d.name.isEmpty then FileChooser.Action.select "Atlas.pdf" else .confirm d.name
    return invoke (.choose (.user d.ticket a)) m
  if m.panel == some .confirm then return (m,[])
  if k.logical == .enter && (m.panel == some .find || m.panel == some .go) then return submit m
  let some b := Shortcut.resolve (commands m).shortcuts [.window] k | return (m,[])
  if let .panel (some .link) := b.message then
    if m.panel == some .note || m.panel == some .find || m.panel == some .go then return (m,[])
    return ({dismiss m with status := "Copy requested"},[.clipboardWrite token (link m)])
  return invoke b.message m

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

private def decorate (place : ContentOverlay.Placement) (hit : Bool) : DisplayList :=
  let hitBox : Rect := ⟨38,62,290,84⟩
  let marks := if hit then (hitBox,ContentOverlay.Mark.highlight hitBox
    (.ofStraight ⟨240,195,20,116⟩)) :: regions else regions
  .container (marks.map fun (r,mark) =>
    let a := place.toScreen ⟨r.x0.toRat,r.y0.toRat⟩
    let b := place.toScreen ⟨r.x1.toRat,r.y1.toRat⟩
    let clip : IRect := ⟨a.x.floor-1,a.y.floor-1,b.x.floor+2,b.y.floor+2⟩
    .clip (.rect clip) (place.draw [mark]))

/-- Transparent marks use ContentOverlay.placement from the same tile state. -/
def pages (m : Model) : View Msg :=
  let page := TiledCanvas m.canvas Msg.pan (label := s!"Page {m.canvas.layout.page+1}")
  let place := ContentOverlay.placement m.canvas
  let marked := m.marked
  let hit := m.panel == some .find && !m.query.trimAscii.isEmpty &&
    chapters.any fun (name,page) =>
      page == m.canvas.layout.page && name.toLower.contains m.query.trimAscii.toString.toLower
  -- The place of a pinch is relative to the page, so it is the anchor of the zoom.
  (page.onMagnify Msg.pinch).overlay (.emit {kind := .custom "Atlas annotations", props := {
    minimum := m.canvas.layout.viewport,clipped := true
    draw := some fun frame _ _ => if marked then decorate (place frame) hit else .container []}})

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
        Button "Headlands" (.jump 3072)
        Text "Attachments"
        Button "Atlas.pdf" (.file .openFile)
        Text "Layers"
        Button (if m.marked then "Hide marks" else "Show marks") .marks).frame (width := some size.w) (height := some size.h) |>.clipped
    else
      LazyVStack pageCount pitch size (thumbnail l.page) offset (some adjust) "Page thumbnails"

/-- Main workspace, including progress while the worker fills placeholders. -/
def workspace (m : Model) : View Msg :=
  let l := m.canvas.layout
  let state := if !m.status.isEmpty then m.status else if m.error.isSome then "Render error"
    else if m.canvas.cache.pending.isEmpty then "Ready" else "Rendering"
  VStack (spacing := 0) do
    HStack (spacing := 0) do
      sidebar m
      (pages m).background (.ofRgb 222 229 233)
    (Text s!"Page {l.page+1} / {pageCount}   {snap (l.zoom*100)}%   {state}").monospacedDigits

private def layers (m : Model) : Array (Layer Msg) := Id.run do
  let table := commands m
  if let some p := m.context then
    let items := table.items (·.group == "Edit")
    return #[ContextMenu "context" "Page actions" ⟨p.x,p.y,p.x+1,p.y+1⟩ ⟨224,200⟩ items]
  let anchor := fun key =>
    let x := Len.ofPx ((table.groups.findIdx (·.key == key))*56)
    some (⟨x,0,x+56,28⟩ : Rect)
  if let some menu := MenuBar.popup m.menu table.groups anchor ⟨240,340⟩ then return #[menu]
  let atPage : Rect := ⟨162,56,198,60⟩
  match m.panel with
  | some .find | some .go =>
    let label := if m.panel == some .go then "Page number" else "Find chapter"
    let field := HStack do
      TextField.singleLine label ⟨m.query,Msg.query⟩
      Button (if m.panel == some .go then "Go" else "Find") Msg.submit
      Button "Done" (.panel none)
    return #[.popover "search" atPage ⟨352,56⟩ (field.padding 8)]
  | some .note =>
    let editor := VStack do
      TextField.singleLine "Atlas note" ⟨m.note,Msg.edit⟩
      HStack do
        Button "Undo" Msg.undo |>.disabled m.undo.isEmpty
        Button "Redo" Msg.redo |>.disabled m.redo.isEmpty
        Button "Done" (.panel none)
    return #[.popover "note" atPage ⟨300,104⟩ (editor.padding 8)]
  | some .hint =>
    return #[.tooltip "hint" atPage ⟨320,34⟩ "Page Up / Down to browse. Esc closes panels." .below]
  | some .link =>
    let content := VStack do
      Text (link m)
      Text (if m.mac then "Press Command+C to copy" else "Press Ctrl+C to copy")
      Button "Done" (Msg.panel none)
    return #[.popover "link" atPage ⟨360,112⟩ content]
  | _ => return #[]

/-- Measure the toolbar with the runtime fonts and constrain all overlays to the window. -/
def view (fonts : LayoutFonts .default) (m : Model) : View Msg := Id.run do
  let .ok bar := Toolbar.measure fonts (tools m) | return Text "Toolbar measurement failed"
  let body := VStack (spacing := 0) (alignment := .leading) do
    (MenuBar ⟨m.menu,Msg.menu⟩ (commands m).groups).frame (height := some 28)
    Toolbar.window ⟨m.window.w,max 1 (m.window.h-28)⟩ ⟨m.overflow,Msg.overflow⟩ bar (workspace m)
  let base := Layer.stack m.window (body.background .canvas) (layers m)
  if let some s := m.dialog then return Sheet m.window base "sample" ⟨360,304⟩ (s.view .choose 130)
  if m.panel == some .confirm then
    let choice := VStack do
      Text "Save your atlas note?"
      HStack do
        Button "Save" (Msg.file .saveFile)
        Button "Discard" .quit
        Button "Cancel" (.panel none)
    return Sheet m.window base "confirm" ⟨328,126⟩ (choice.padding 12 |>.background .surface)
  return base

private def title (m : Model) : String :=
  let status := match m.dialog with
    | some d => if d.name.isEmpty then d.ticket.dialog.title else "Selected"
    | none => match m.panel with
      | some .find => "Find"
      | some .go => "Go to page"
      | some .note => "Note"
      | some .confirm => "Confirm"
      | _ => if m.status.isEmpty then s!"Page {m.canvas.layout.page+1}" else m.status
  "Coast atlas - " ++ status

/-- Start a viewer with one independent, bounded tile cache. The window tells its scale with the first
view. A host that knows it before can pass it, and the first pages are then requested only once. -/
def program (fonts : LayoutFonts .default) (size : Size := opening) (scale := Scale.one)
    (mac := false) :
    Result (Program Model Msg Fx Reply) := do
  let v := viewport size
  let (canvas,work) ← TiledCanvas.start .default budget {
    page := 0,content := paper,viewport := v,zoom := ratio .page v,scale}
  return {
    init := ({canvas,window := size,mac},jobs work)
    update,scene := fun m => {Window (title m) (view fonts m) with options := {initial := some size,fullScreen := m.full}}
    subscriptions := fun _ => [.windowEvents Msg.window,.activated Msg.gesture,.scale Msg.scale]
    onEffect := fun _ reply => some (.tile reply)}

/-- Desktop hosts can schedule the mock provider on background tasks. Embedded
hosts keep the unmodified program and interpret each render operation themselves. -/
def background (p : Program Model Msg Fx Reply) : Program Model Msg Fx Reply :=
  let schedule := fun (result : Model × List (Cmd Msg Fx)) =>
    (result.1,result.2.map fun
      | .app fx => Cmd.task ⟨fun _ => Msg.tile (render fx)⟩
      | cmd => cmd)
  {p with init := schedule p.init,update := fun msg m => schedule (p.update msg m)}

end LeanGtk.PdfShell
