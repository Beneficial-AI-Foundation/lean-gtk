import LeanGtk.App.PdfShell
import LeanGtk.Backend.Headless
import Tests.Kit.Suite

/-! # Document consumer replay (Plan.md §1.4 R-PDF-1–5, §5.8)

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

/-- Document navigation, deep zoom, overlays and a real runtime round trip. -/
def suite : Suite where
  name := "apps.pdfShell"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "document font" false
    let fonts : LayoutFonts .default := .single face
    let a ← expect "R-PDF-1/4 page navigation, sidebar bounds and stale image" (navigation fonts)
    let b ← expect "R-PDF-2/9 deep zoom tiles, fit modes, clamped pan and fractional density" (zooming fonts)
    let c ← expect "R-PDF-3 page-local marks survive scrolling and zoom" (marks fonts)
    let d ← expect "R-PDF-1/2/4/5 placeholder, render completion, resident bytes and overflow" (replay fonts)
    return a+b+c+d

end Tests.Apps.PdfShell
