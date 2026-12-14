import LeanGtk.Text.Shape2
import LeanGtk.Text.Caret
import LeanGtk.Text.Render
import LeanGtk.Layout.TextLeaf
import Tests.Kit.Suite

/-! # Advanced LTR shaping on all bundled faces (Plan.md §4.4 T-6) -/

namespace Tests.Text.Shape2
open LeanGtk

private def black : Paint := .solid (.ofRgb 0 0 0)

private def marks (face : Face .default) (x y : Int) : Bool := Id.run do
  let .ok r := shape2 {primary := face} 23 "A\u0301\u0301" | return false
  let [a,m,n] := r.glyphs | return false
  let some u := m.position | return false
  let some v := n.position | return false
  if r.clusters.length != 1 || u.dx != x || u.dy != y || v.dy ≤ y ||
      m.advance + n.advance != 0 || a.advance == 0 then return false
  let scaled := (TextLeaf.scaled {run := r} {textScale := 3/2})
  let [b,s,t] := scaled.glyphs | return false
  if s.advance + t.advance != 0 || b.advance ≤ a.advance then return false
  let .ok ink := (Paragraph.layout scaled).paint black ⟨9,32⟩ | return false
  let #[base,acute,second] := ink.glyphs | return false
  let k := scaled.fontSize.toRat / (face.unitsPerEm : Rat)
  if acute.placement.e != base.placement.e + x*k || acute.placement.f != base.placement.f - y*k ||
      second.placement.f != base.placement.f - v.dy*k then return false
  let .ok surface := Surface.new .default 72 96 | return false
  let image := ink.render (.ofRect surface.bounds) surface
  let bounds := ink.inkBounds
  let mut seen := false
  for row in [:image.h] do
    for col in [:image.w] do
      if (image.get col row).a > 0 then
        if !decide (bounds.contains ⟨col,row⟩) then return false
        seen := true
  return seen

private def arrow (face : Face .default) (mono : Bool) : Bool := Id.run do
  let text := if mono then "->" else "--->"
  let .ok plain := shape {primary := face} 19 text | return false
  let .ok r := shape2 {primary := face} 19 text {singleLine := true} | return false
  if r.glyphs.map (·.gid) == plain.glyphs.map (·.gid) ||
      r.clusters.map ShapedCluster.text != plain.clusters.map ShapedCluster.text then return false
  if mono then return r.glyphs.length == 2 && r.glyphs.all (·.visible)
  let [g] := r.glyphs.filter (·.visible) | return false
  let some raw := face.advanceOfGlyph g.gid | return false
  if face.glyphOfUnicode 45 == some 1459 && g.gid != 1807 then return false
  for run in [r, TextLeaf.scaled {run := r} {textScale := 5/4}] do
    let p := Paragraph.layout run
    let .ok t := p.paint black ⟨0,0⟩ | return false
    if t.glyphs.size != 1 then return false
    let total := GlyphPosition.scaled run.fontSize face.unitsPerEm raw
    for i in [:5] do
      let some c := p.caretAt i .downstream | return false
      if p.indexOfCaret c != some i || c.point.x.units != (total*i/4 : Nat) then return false
  return true

private def budget (face : Face .default) : Bool := Id.run do
  let .ok (some d) := Sfnt.OpenTypeLayout.load .default .gsub face.tables | return false
  let .ok plan := d.select {features := ["liga","calt"]} | return false
  let some a := face.glyphOfUnicode 65 | return false
  let .ok (_,left) := Sfnt.Gsub.applyBudget plan #[a] | return false
  let cost := Limits.default.fontBytes - left
  let fonts : Fallback .default := {primary := face}
  return cost > 0 && (shape2 fonts 18 "A" {budget := some cost}).isOk &&
    !(shape2 fonts 18 "A\tA" {budget := some cost}).isOk &&
    (shape2 fonts 18 "A\tA" {budget := some (2*cost)}).isOk

private def wrapping (face : Face .default) : Bool := Id.run do
  let fonts : Fallback .default := {primary := face}
  let text := "---> ABCDE\nA\u0301\t--->"
  let .ok r := shape2 fonts 21 text | return false
  let p := Paragraph.layout r {width := some 1}
  if p.lines.length < 3 || String.ofList (r.glyphs.map (·.char)) != text then return false
  for line in p.lines do
    if line.glyphs.head?.any (fun g => g.position.any (·.part != 0)) then return false
    if line.glyphs.getLast?.any (fun g => g.position.any (fun v => v.part+1 != v.parts)) then
      return false
  return (shape2 fonts 20 "").isOk && !(shape2 fonts 0 "A").isOk

private def mixed (mono inter : Face .default) : Bool := Id.run do
  let some cp := (List.range 0x3000).find? (fun cp =>
    (mono.glyphOfUnicode cp).isNone && (inter.glyphOfUnicode cp).isSome &&
    Unicode.generalCategory cp == "Ll") | return false
  let text := String.ofList ['A',Char.ofNat cp,Char.ofNat 0x10ffff,'\t','\n']
  let .ok run := shape2 ⟨mono,#[inter]⟩ 16 text | return false
  let [a,b,c,t,n] := run.glyphs | return false
  return a.faceIndex == 0 && b.faceIndex == 1 && b.position.isSome &&
    c.missing && c.gid == 0 && !t.visible && !n.visible && t.advance > 0 && n.advance == 0

/-- Exercise actual substituted glyphs, carets, rescaling, positioned ink and work bounds. -/
def suite : Suite where
  name := "text.shape2"
  run := do
    let mut failed := 0
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok inter := Face.parse .default bytes | return ← expect "parse primary" false
    for (name,x,y) in [("Inter-Regular",459,372),("Inter-Italic",641,372),
        ("Inter-Medium",468,372),("Inter-SemiBold",475,372),("Inter-Bold",484,372),
        ("JetBrainsMono-Regular",610,180)] do
      let data ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
      let .ok face := Face.parse .default data | return ← expect s!"parse {name}" false
      let mono := name.startsWith "Jet"
      failed := failed + (← expect s!"{name} positioned marks and ink" (marks face x y))
      failed := failed + (← expect s!"{name} arrow glyphs and carets" (arrow face mono))
      failed := failed + (← expect s!"{name} shared budget" (budget face))
      failed := failed + (← expect s!"{name} paragraph boundaries" (wrapping face))
      if mono then failed := failed + (← expect "fallback and controls" (mixed face inter))
    return failed

end Tests.Text.Shape2
