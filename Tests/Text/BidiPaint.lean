import LeanGtk.Text.BidiPaint
import Tests.Kit.Suite

/-! # Unicode 17 mirroring and real odd-level glyphs (Plan.md §4.4 T-8) -/

namespace Tests.Text.BidiPaint

open LeanGtk

private def hex (s : String) : Option Nat := do
  guard (4 ≤ s.length && s.length ≤ 6)
  let mut cp := 0
  for c in s do
    let n ← if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat-55)
      else none
    cp := 16*cp+n
  guard cp.isValidChar
  return cp

private def pinned (data : String) : Bool := Id.run do
  let mut pairs := 0
  let mut fallback := 0
  for line in data.splitOn "\n" do
    if line.startsWith "#" then
      let key := ((line.drop 2).toString.splitOn ";").headD ""
      if let some cp := hex key then
        if Bidi.mirror cp != some .reflect then return false
        fallback := fallback+1
    else if !line.isEmpty then
      let fields := (line.splitOn "#").headD ""
      let [x,y] := fields.splitOn ";" | return false
      let some cp := hex x.trimAscii.toString | return false
      let some mate := hex y.trimAscii.toString | return false
      if Bidi.mirror cp != some (.partner mate) then return false
      pairs := pairs+1
  return pairs == 428 && fallback == 126 && (Bidi.mirror 65).isNone

private def layout (face : Face .default) (text : String) : Result (BidiLayout .default) := do
  BidiLayout.make {primary := face} (← TextBuffer.ofString .default text) ⟨64,48⟩
    (fontSize := 24) (direction := .ltr)

private def ink := Paint.solid (Rgba.ofRgb 0 0 0)

private def partner (face : Face .default) : Bool := Id.run do
  let text := "\u202E(\u202C"
  let .ok rtl := layout face text | return false
  let .ok ltr := layout face "(" | return false
  let .ok expected := layout face ")" | return false
  let #[r] := rtl.rows | return false
  let [g] := r.mirrorPlan.filter (·.source.visible) | return false
  let some cell := r.cells.find? (·.index == 1) | return false
  if !cell.rtl || g.source.char != '(' || g.reflect || some g.gid != face.glyphOfUnicode 41 ||
      cell.right.units - cell.left.units != g.source.advance then return false
  let origin : Point := ⟨2,5⟩
  let .ok mirrored := rtl.paintMirrored ink origin | return false
  let .ok normal := expected.paint ink origin | return false
  let .ok unchanged := ltr.paintMirrored ink origin | return false
  let .ok plain := ltr.paint ink origin | return false
  let .ok canvas := Surface.new .default 64 48 | return false
  let raster := fun (p : TextPaint) => (p.render (.ofRect canvas.bounds) canvas).bytes
  return rtl.buffer.text == text && mirrored.glyphs == normal.glyphs &&
    unchanged.glyphs == plain.glyphs && raster mirrored != raster plain

private def reflection (face : Face .default) : Bool := Id.run do
  let some c := ['∑','√','∫','∂'].find? (fun c => (face.glyphOfUnicode c.toNat).isSome)
    | return false
  let .ok b := layout face (String.ofList ['\u202E',c,'\u202C']) | return false
  let #[r] := b.rows | return false
  let [g] := r.mirrorPlan.filter (·.source.visible) | return false
  let .ok actual := b.paintMirrored ink | return false
  let .ok plain := b.paint ink | return false
  let #[a] := actual.glyphs | return false
  let #[p] := plain.glyphs | return false
  let width : Len := ⟨g.source.advance⟩
  return g.reflect && a.outline == p.outline && a.placement.a == -p.placement.a &&
    a.placement.e == p.placement.e + width.toRat && a.placement.f == p.placement.f

private def mixed (face : Face .default) : Bool := Id.run do
  let .ok b := layout face "A\u202E[\u202CB\n(" | return false
  let #[r,s] := b.rows | return false
  let [a,bracket,last] := r.mirrorPlan.filter (·.source.visible) | return false
  let [ordinary] := s.mirrorPlan.filter (·.source.visible) | return false
  let .ok (pen,_) := r.placeMirrored 24 ⟨3,4⟩ | return false
  -- The two-line viewport may have scrolled to reveal the buffer end.
  -- Choose the first stop and convert its point into viewport coordinates.
  let first := b.place 0
  let some start := first.current | return false
  let some hit := first.hit (start.point - first.scroll) | return false
  return hit.index == start.index && start.index == 0 && pen == 3 + r.source.x + r.source.width &&
    a.gid == a.source.gid && last.gid == last.source.gid &&
    ordinary.gid == ordinary.source.gid && ordinary.source.char == '(' &&
    bracket.source.char == '[' && some bracket.gid == face.glyphOfUnicode 93

/-- Check all pinned mappings, reflection and the actual outlines painted at both parities. -/
def suite : Suite where
  name := "text.bidiPaint"
  run := do
    let data ← IO.FS.readFile "assets/unicode/BidiMirroring.txt"
    let mut failed ← expect "all Unicode 17 mirrored scalars" (pinned data)
    for name in ["Inter-Regular","Inter-Italic","JetBrainsMono-Regular"] do
      let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
      let .ok face := Face.parse .default bytes | return ← expect s!"parse {name}" false
      failed := failed + (← expect s!"{name} odd and even parentheses raster" (partner face))
      failed := failed + (← expect s!"{name} mixed levels, hit and pen" (mixed face))
      if name == "Inter-Regular" then
        failed := failed + (← expect "reflection about original advance" (reflection face))
    return failed

end Tests.Text.BidiPaint
