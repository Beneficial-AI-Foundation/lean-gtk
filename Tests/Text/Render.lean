import LeanGtk.Text.Render
import Tests.Kit.Suite

/-! # Glyph placement, ink and clipped text rendering (Plan.md §4.3 R-9, §4.4 T-7) -/

namespace Tests.Text.Render

open LeanGtk

private def black : Paint := .solid (.ofRgb 0 0 0)

private def positions (f : Face .default) : Bool := Id.run do
  let .ok run := shape { primary := f } 20 "A\tB\nC" | return false
  let para := Paragraph.layout run { width := some 96, alignment := .trailing, lineHeight := 40 }
  let .ok t := para.paint black ⟨2,3⟩ | return false
  let some a := t.glyphs[0]? | return false
  let some b := t.glyphs[1]? | return false
  let some c := t.glyphs[2]? | return false
  let y := para.metrics.baseline + 3
  let .ok s := Surface.new .default 104 88 | return false
  let ink := t.inkBounds
  let image := t.render (.ofRect s.bounds) s
  let mut painted := 0
  for row in [:image.h] do
    for col in [:image.w] do
      if (image.get col row).a > 0 then
        if !decide (ink.contains ⟨col,row⟩) then return false
        painted := painted + 1
  return painted > 0 && t.glyphs.size == 3 && a.placement.a == 1/50 &&
    a.placement.d == -(1/50) && a.placement.e == 26 && b.placement.e == 86 &&
    c.placement.e == 86 && a.placement.f == y.toRat && b.placement.f == y.toRat &&
    c.placement.f == (y + 40).toRat

private def spaces (f : Face .default) : Bool := Id.run do
  let .ok run := shape { primary := f } 20 " \t " | return false
  let .ok t := run.paint black ⟨4,10⟩ | return false
  let [line] := (Paragraph.layout run).lines | return false
  let .ok (pen,gs) := line.placeGlyphs 20 ⟨4,10⟩ | return false
  return t.glyphs.isEmpty && gs.isEmpty && decide t.inkBounds.IsEmpty && pen == 76

private def compareMasks : Bool := Id.run do
  let .ok s := Surface.new .default 8 6 | return false
  let clip : IRegion := ⟨[⟨1,1,5,5⟩,⟨3,2,7,4⟩]⟩
  let path := Path.ofRect ⟨-1,0,5,4⟩
  let g : OutlineGlyph := ⟨path, .translate (1/2) (3/4)⟩
  let t : TextPaint := ⟨#[g,g], .solid (.ofStraight ⟨20,120,240,128⟩)⟩
  let got := t.renderMasks clip s
  let ref := LeanGtk.render t.displayList clip s
  return got.bytes == ref.bytes && (got.get 3 2).a == 192 && (got.get 0 1).a == 0

/-- Check real outlines and compare overlapping translucent masks to direct rendering. -/
def suite : Suite where
  name := "text.render"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok f := Face.parse .default bytes | return ← expect "parse mono" false
    let mut failures := 0
    failures := failures + (← expect "baseline, tab and ink containment" (positions f))
    failures := failures + (← expect "whitespace moves pen without ink" (spaces f))
    failures := failures + (← expect "clipped overlapping masks" compareMasks)
    return failures

end Tests.Text.Render
