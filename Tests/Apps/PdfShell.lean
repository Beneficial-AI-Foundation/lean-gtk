import LeanGtk.App.PdfShell
import LeanGtk.Backend.Headless
import LeanGtk.App.Embed
import LeanGtk.Backend.Mac.Menu
import Tests.Kit.Suite

/-! # Document consumer replay (Plan.md §1.4 R-PDF-1–12, §5.8)

Render effects are supplied by the mock worker after publication. Separate
model tests deliberately deliver an old image after a page change.
-/
namespace Tests.Apps.PdfShell
open LeanGtk LeanGtk.PdfShell

private def navigation (fonts : LayoutFonts .default) : Bool := Id.run do
  let .ok p := program fonts | return false
  let (m,[.app (.render first)]) := p.init | return false
  let (n,[.app (.render current)]) := update (.jump 2048) m | return false
  if current.request.key.page != 2048 || current.request.generation == first.request.generation ||
      n.sidebarOffset != 172032 then return false
  let late : Reply := ⟨first, Image.ofFn 1 1 fun _ _ => .transparent⟩
  let (n,[]) := update (.tile late) n | return false
  if n.error.isSome || !n.canvas.cache.entries.isEmpty ||
      n.canvas.cache.pending != [current.request] then return false
  let (n,_) := update (.jump pageCount) n
  if n.canvas.layout.page+1 != pageCount || (tools n)[1]?.any (·.enabled) then return false
  let (n,_) := update (.outline true) n
  let (n,_) := update (.jump 0) n
  return n.outline && n.sidebarOffset == 0 && !(tools n).head?.any (·.enabled)

private def zooming (fonts : LayoutFonts .default) : Bool := Id.run do
  let .ok p := program fonts | return false
  let (m,work) := update (.zoom .width) p.init.1
  let l := m.canvas.layout
  if l.zoom != 13/12 || work.length != 2 || l.offset != ⟨0,0⟩ then return false
  let (m,_) := update (.pan ⟨24,999⟩) m
  if m.canvas.layout.offset != ⟨0,234⟩ then return false
  let (m,work) := update (.zoom (.factor 16)) m
  if work.isEmpty || m.canvas.tiles.any (fun t => t.width != 512 || t.height != 512) ||
      m.canvas.layout.zoom != 16 || m.error.isSome then return false
  let (m,_) := update (.pan ⟨-20000,-20000⟩) m
  let (m,_) := update (.zoom .page) m
  let (m,_) := update (.window (.resized ⟨640,376⟩)) m
  let some scale := Scale.ofRat? (3/2) | return false
  let (m,[.app (.render job)]) := update (.scale scale) m | return false
  return m.canvas.layout.zoom == 1/2 && m.canvas.layout.offset == ⟨0,0⟩ &&
    job.density == 3/4 && job.request.width == 360 && job.request.height == 450

-- Width and height in device pixels of what the window shows of the page's paper, right of the
-- sidebar with its thumbnails.
private def paperBox (scale : Scale) (b : Surface) : Nat × Nat := Id.run do
  let left := (scale.edge (Len.ofPx 160)).toNat
  let mut box := (b.w,0,b.h,0)
  for y in [:b.h] do
    for x in [left:b.w] do
      let i := 4*(y*b.w + x)
      if b.bytes[i]? == some 255 && b.bytes[i+1]? == some 253 && b.bytes[i+2]? == some 247 then
        let (x0,x1,y0,y1) := box
        box := (min x0 x,max x1 (x+1),min y0 y,max y1 (y+1))
  return (box.2.1 - box.1,box.2.2.2 - box.2.2.1)

-- Send an input, and then the reply to every render request that it leads to.
private def serve (p : Program Model Msg Fx Reply) (m : Headless.Machine Model Msg Fx .default)
    (input : HostInput Msg Reply) : Result (Headless.Machine Model Msg Fx .default) := do
  let mut m ← Headless.send p m input
  for (id,fx) in m.steps.flatMap (·.output.effects) do
    m ← Headless.send p m (.effectDone id (render fx))
  return m

/-- Issue #44. The window alone has the scale; the program is started without it. The page covers the
same logical size at every scale, also when the scale changes while the sample runs. -/
private def scales (fonts : LayoutFonts .default) : Bool := Id.run do
  let size : Size := ⟨420,320⟩
  let some half := Scale.ofRat? (3/2) | return false
  let some two := Scale.ofRat? 2 | return false
  let .ok p := program fonts size | return false
  let opened (scale : Scale) : Result (Headless.Machine Model Msg Fx .default) := do
    let m ← Headless.start p {
      context := {fonts,scale,constraints := .tight size}
      target := {w := (scale.edge size.w).toNat,h := (scale.edge size.h).toNat}}
    let mut m := m
    for (id,fx) in m.steps.flatMap (·.output.effects) do
      m ← Headless.send p m (.effectDone id (render fx))
    return m
  let sharp (scale : Scale) (tile box : Nat × Nat) (m : Headless.Machine Model Msg Fx .default) : Bool :=
    m.state.model.canvas.layout.scale == scale && m.state.model.canvas.cache.pending.isEmpty &&
      TileCache.bytes m.state.model.canvas.cache.entries == 4*tile.1*tile.2 &&
      m.state.model.error.isNone && m.surface.toOption.map (paperBox scale) == some box
  -- The image that the worker makes, and what the window shows of it above the status line.
  let boxes := [(Scale.one,(195,244),(195,242)),(half,(293,366),(293,362)),(two,(390,488),(390,484))]
  for (scale,tile,box) in boxes do
    let .ok m := opened scale | return false
    unless sharp scale tile box m do return false
  -- The window goes to a screen with another scale and keeps its logical size.
  let .ok start := opened .one | return false
  let mut m := start
  for (scale,tile,box) in boxes.tail ++ boxes do
    let .ok moved := serve p m (.scale scale) | return false
    let .ok next := serve p moved (.native (.window (.resized size))) | return false
    unless sharp scale tile box next do return false
    m := next
  -- On X11 the scale alone changes: the device pixels stay, and the page follows the new logical size
  -- at once. A later `.resized` with this size changes nothing.
  let .ok dense := serve p start (.scale two) | return false
  let .ok again := serve p dense (.native (.window (.resized ⟨210,160⟩))) | return false
  unless dense.state.model.window == ⟨210,160⟩ && dense.state.model.canvas.layout.scale == two &&
      dense.state.model.canvas.layout.viewport == again.state.model.canvas.layout.viewport &&
      dense.png.toOption.isSome && dense.png.toOption == again.png.toOption do return false
  return m.png.toOption == ((opened two).bind (·.png)).toOption

private def marks (fonts : LayoutFonts .default) : Bool := Id.run do
  let .ok p := program fonts | return false
  let (m,_) := update (.zoom (.factor 2)) p.init.1
  let (m,_) := update (.pan ⟨2000,0⟩) m
  let place := ContentOverlay.placement m.canvas ⟨160,38,680,454⟩
  let position := place.toScreen ⟨412,328⟩
  let (n,work) := update .marks m
  return place.noteAt annotations position == some 1 && !n.marked && work.isEmpty &&
    n.canvas.cache.generation == m.canvas.cache.generation

private def replay (fonts : LayoutFonts .default) : Bool := Id.run do
  let size : Size := ⟨420,320⟩
  let .ok p := program fonts size | return false
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight size},target := {w := 420,h := 320}}
  let [.task worker] := (PdfShell.background p).init.2 | return false
  let .tile tile := worker.run () | return false
  if tile.job.request.key.page != 0 || tile.image.w != 195 then return false
  let .ok pending := Headless.start p cfg | return false
  let .ok placeholder := pending.surface | return false
  let #[(id,fx)] := pending.steps.flatMap (·.output.effects) | return false
  let .ok ready := Headless.send p pending (.effectDone id (render fx)) | return false
  let .ok page := ready.surface | return false
  let some tree := ready.state.accessibility | return false
  let cache := ready.state.model.canvas.cache
  return ready.steps.all (·.output.errors.isEmpty) && ready.state.model.error.isNone &&
    page.bytes != placeholder.bytes && cache.pending.isEmpty && cache.entries.length == 1 &&
    TileCache.bytes cache.entries == 4*195*244 && TileCache.bytes cache.entries ≤ budget &&
    tree.entries.any (fun e => e.name == "Page thumbnails" && e.role == .list) &&
    tree.entries.any (fun e => e.name == "More commands" && e.role == .button) &&
    tree.entries.any (fun e => e.name == "Page 1" && e.role == .image)

private def key (k : LogicalKey) (control := false) (mac := false) : Event :=
  ⟨.key {physical := 9,logical := k,down := true,modifiers := {control,«meta» := mac}},false⟩

private def press (m : Model) (e : Event) : Model × List (Cmd Msg Fx) :=
  match (Activation.State.initial.observe e).2 with
  | none => (m,[])
  | some token => update (.gesture e token) m

private def menus (m : Model) : Bool := Id.run do
  let t := commands m
  let (m,_) := press m ⟨.pointer {action := .down 3,position := ⟨212,170⟩},false⟩
  if m.context != some ⟨212,170⟩ || !t.shortcuts.conflicts.isEmpty || t.rows.length != 42 then return false
  let (m,_) := press m (key .pageUp)
  if m.context.isNone then return false
  let (m,_) := press m (key .pageDown)
  return m.context.isNone && m.canvas.layout.page == 1 && t.groups.length == 5

private def search (m : Model) : Bool := Id.run do
  let (m,_) := press m (key (.character 'f') true)
  let (m,_) := update (.query "ISLAND") m
  let (m,_) := press m (key .enter)
  if m.canvas.layout.page != 2048 || m.panel != some .find then return false
  let (m,_) := press m (key (.character 'g') true)
  for bad in ["4097","1_7","0",""] do
    let (m,_) := update (.query bad) m
    let (m,[]) := update .submit m | return false
    if m.status != "No match" then return false
  let (m,_) := update (.query "17") m
  let (m,_) := update .submit m
  let (m,_) := press m (key (.function 1))
  return m.panel == some .hint && m.canvas.layout.page == 16

private def dialogs (m : Model) : Bool := Id.run do
  let (m,_) := update (.file .openFile) m
  let some first := m.dialog | return false
  let (m,_) := press m (key .enter)
  let (m,_) := press m (key .enter)
  let some grant := m.grant | return false
  if grant.path != "/Samples/Atlas.pdf" || grant.dialog.mode != .openFile then return false
  let (m,_) := press m (key (.character 'w') true)
  if m.panel != some .confirm then return false
  let (_, [.quit]) := update .quit m | return false
  let (cancelled,[]) := press m (key .escape) | return false
  if cancelled.panel.isSome then return false
  let (m,_) := update (.file .saveFile) m
  let (m,_) := update (.choose (.user first.ticket .cancel)) m
  if m.dialog.isNone then return false
  let (m,_) := press m (key .enter)
  let (m,_) := press m (key .enter)
  return m.dialog.isNone && m.grant.any (fun g =>
    g.dialog.mode == .saveFile && g.dialog.id != grant.dialog.id && g.path == grant.path)

private def copyOnly (m : Model) : Bool := Id.run do
  let (m,[]) := update (.panel (some .link)) m | return false
  let e := key (.character 'c') true
  let (_,[]) := press m {e with synthetic := true} | return false
  let (_, [.clipboardWrite token value]) := press m e | return false
  return value == "https://example.invalid/atlas#page=1" &&
    (Activation.State.initial.observe e).1.accepts .default token

private def notes (m : Model) : Bool := Id.run do
  let (m,_) := press m (key (.character 'n') true)
  let (m,_) := update (.edit "Tide") m
  let (m,_) := update (.edit "Tide at noon") m
  let (m,_) := press m (key (.character 'z') true)
  if m.note != "Tide" then return false
  let (m,_) := press m (key (.character 'y') true)
  if m.note != "Tide at noon" then return false
  let (m,_) := update .undo m
  let (m,_) := update (.edit "New") m
  return m.panel == some .note && m.redo.isEmpty && m.note == "New"

private def nativeMenu (m : Model) : Bool := Id.run do
  let m := {m with mac := true}
  let .ok (snapshot,bytes) := (Mac.Menu.Snapshot.empty Msg .default).publish (commands m)
    | return false
  let some (.file .openFile) := snapshot.lookup snapshot.revision 1 | return false
  let (m,_) := press m (key (.character 'f') true)
  if m.panel.isSome then return false
  let (m,_) := press m (key (.character 'f') false true)
  return m.panel == some .find && bytes.size > 0

private def embedded (fonts : LayoutFonts .default) : Bool := Id.run do
  let size : Size := ⟨420,320⟩
  let .ok p := program fonts size | return false
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight size},target := {w := 420,h := 320}
    applicationName := "Trusted viewer"}
  let (m,_) := press p.init.1 (key (.function 11))
  -- Full-screen chrome belongs to coordinated windows. Embed delegates
  -- presentation and identity to its owner.
  let published := Runtime.publishWindow .ordinary {cfg,model := (),dirty := true}
    (p.scene m).toWindowSpec (p.subscriptions m)
  let some root := published.state.host.route.root | return false
  let (session,out) := Embed.start p cfg p.init.1 p.init.2
  let [.app _ (.render job)] := out.ops | return false
  -- The scale of the first view is a message, so there is work left before the next input.
  let .ok (session,told) := session.step .resume | return false
  if session.more || !told.ops.isEmpty || session.state.model.canvas.layout.scale != .one then return false
  let .ok (dark,out') := session.step (.appearance {dark := true}) | return false
  let .ok .dark := dark.state.cfg.context.env.read .colorScheme | return false
  return m.full && published.errors.isEmpty && root.clip.any (·.y0 ≥ 32) && out.errors.isEmpty &&
    out'.errors.isEmpty && job.request.key.page == 0

/-- Document navigation, deep zoom, overlays and a real runtime round trip. -/
def suite : Suite where
  name := "apps.pdfShell"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "document font" false
    let fonts : LayoutFonts .default := .single face
    let a ← expect "R-PDF-1/4 page navigation, sidebar bounds and stale image" (navigation fonts)
    let b ← expect "R-PDF-2/9 deep zoom tiles, fit modes, clamped pan and fractional density" (zooming fonts)
    let l ← expect "R-PDF-9 the page has one logical size at scale 1, 3/2 and 2 and through a change" (scales fonts)
    let c ← expect "R-PDF-3 page-local marks survive scrolling and zoom" (marks fonts)
    let d ← expect "R-PDF-1/2/4/5 placeholder, render completion, resident bytes and overflow" (replay fonts)
    let .ok p := program fonts | return ← expect "atlas program" false
    let m := p.init.1
    let e ← expect "R-PDF-5 context menu, command set and shortcut enablement" (menus m)
    let f ← expect "R-PDF-6 find, go-to validation and tooltip" (search m)
    let g ← expect "R-PDF-7 grants, stale cancellation and three-way choice" (dialogs m)
    let h ← expect "R-PDF-8 link offer and genuine copy only" (copyOnly m)
    let i ← expect "R-PDF-9/10/11 full-screen clip, embedded render operation and dark mode" (embedded fonts)
    let j ← expect "R-PDF-11 native menu snapshot and Command shortcut" (nativeMenu m)
    let k ← expect "R-PDF-12 note undo, redo and history branch" (notes m)
    return a+b+c+d+e+f+g+h+i+j+k+l

end Tests.Apps.PdfShell
