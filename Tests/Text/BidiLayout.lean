import LeanGtk.Text.BidiLayout
import Tests.Kit.Suite

/-! # Visual editor boundaries and real glyph placement (Plan.md §4.4 T-3, T-8) -/

namespace Tests.Text.BidiLayout
open LeanGtk

private abbrev Fonts := Fallback .default
private abbrev Layout := LeanGtk.BidiLayout .default

private def layout (fonts : Fonts) (text : String) : Result Layout := do
  LeanGtk.BidiLayout.make fonts (← TextBuffer.ofString .default text) ⟨240,100⟩

private def mixed (fonts : Fonts) : Bool := Id.run do
  let .ok b := layout fonts "AאבB" | return false
  let some r := b.rows[0]? | return false
  let before := b.place 1 .upstream
  let after := b.place 1 .downstream
  let some a := before.current | return false
  let some z := after.current | return false
  let first := before.move .forward true
  let second := first.move .forward true
  let some p := second.current | return false
  let some hit := b.hit p.point | return false
  let #[left,right] := b.spans 0 2 | return false
  return r.order == [0,2,1,3] && r.stops.map (·.index) == #[0,1,3,2,1,3,4] &&
    a.point.x < z.point.x && a.affinity == .upstream && z.affinity == .downstream &&
    first.buffer.selected == "אב" && second.buffer.selected == "א" && hit.index == 2 &&
    (second.move .backward).current == first.current && first.buffer.anchor == 1 &&
    left.x1 < right.x0

private def wrapped (fonts : Fonts) : Bool := Id.run do
  let .ok b := layout fonts "abc אב\r\nאב ג" | return false
  let #[_,r] := b.rows | return false
  let next := (b.place 6).move .forward
  let left := next.move .backward
  let some a := next.current | return false
  let some z := left.current | return false
  let narrow := b.resize ⟨40,24⟩
  let one := narrow.place 4 .upstream
  let two := narrow.place 4 .downstream
  let some box := two.caret | return false
  return b.paragraphs.map (·.source.start) == #[0,7,8] && r.source.start == 7 &&
    r.rtl && r.order == [3,2,1,0] && next.row == 1 && next.buffer.caret == 7 &&
    left.buffer.caret == 8 && z.point.x < a.point.x && (next.move .forward).buffer.caret == 6 &&
    one.row == 0 && two.row == 1 && one.buffer.caret == two.buffer.caret &&
    two.scroll.y > 0 && box.y0 ≥ 0 && box.y1 ≤ 24 && (two.resize b.viewport).rows.size == 2

private def marks (fonts : Fonts) : Bool := Id.run do
  let .ok b := layout fonts "א\u05b0ב\n" | return false
  let #[r,empty] := b.rows | return false
  let .ok blank := layout fonts "" | return false
  return r.visual.clusters.map ShapedCluster.text == ["\n","ב","א\u05b0"] &&
    r.levels == #[1,1,1] && empty.stops.map (·.index) == #[3] &&
    b.row == 1 && b.buffer.caret == 3 && blank.caret.isSome &&
    (blank.move .backward).buffer.caret == 0

-- A directional override exercises two distinct bundled outlines, independent
-- of any particular font's Hebrew coverage. X9 cells consume no paint width.
private def painting (fonts : Fonts) : Bool := Id.run do
  let .ok b := layout fonts "\u202EAB\u202C" | return false
  let .ok expected := layout fonts "BA" | return false
  let ink := Paint.solid (Rgba.ofRgb 0 0 0)
  let .ok actual := b.paint ink | return false
  let .ok visual := expected.source.paint ink | return false
  let .ok logical := b.source.paint ink | return false
  let .ok canvas := Surface.new .default 40 32 | return false
  let raster := fun (p : TextPaint) => (p.render (.ofRect canvas.bounds) canvas).bytes
  return actual.glyphs.size == 2 && raster actual == raster visual && raster actual != raster logical

/-- Affinities, visual arrows, wrapping, paragraph offsets, graphemes and paint. -/
def suite : Suite where
  name := "text.bidiLayout"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "bidi font" false
    let fonts : Fonts := {primary := font}
    let a ← expect "directional seams, hits and discontiguous highlights" (mixed fonts)
    let b ← expect "absolute CRLF offsets, soft-wrap affinity and visual arrows" (wrapped fonts)
    let c ← expect "marks, empty lines and terminal break" (marks fonts)
    let d ← expect "visual placement changes the actual raster" (painting fonts)
    return a+b+c+d

end Tests.Text.BidiLayout
