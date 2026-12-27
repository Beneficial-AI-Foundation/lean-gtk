import LeanGtk.Graphics.Denote
import Tests.Kit.Suite

/-! # Display-list pixel and validation examples (Plan.md §3.7, §4.3 R-0, R-1, R-6 (d)) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Graphics.Denotation

open LeanGtk

private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255
private def clear := Rgba.transparent
private def tile (c : Rgba) : DisplayList := .fill (Path.rect 0 0 2 2) .nonzero (.solid c)

private def pixels : IO Nat := do
  let mut fails := 0
  let stack : DisplayList := .container [tile red, tile blue]
  let layer : DisplayList := .opacityGroup 128 stack
  fails := fails + (← expect "container order and half-open edge"
    (⟦stack⟧ (0, 0) clear == blue && ⟦stack⟧ (2, 0) red == red))
  fails := fails + (← expect "opacity applies once to overlapping opaque children"
    (⟦layer⟧ (1, 1) clear == Rgba.ofStraight ⟨0, 0, 255, 128⟩ &&
     ⟦layer⟧ (1, 1) red == Rgba.ofRgb 127 0 128))
  let half := Clip.mask (Mask.ofFn 0 0 1 1 fun _ _ => 128)
  let nested : DisplayList := .clip half (.clip half (tile red))
  fails := fails + (← expect "two half clips and zero outside the mask"
    (⟦nested⟧ (0, 0) clear == Rgba.ofStraight ⟨255, 0, 0, 64⟩ && ⟦nested⟧ (1, 0) blue == blue))
  let capped : DisplayList := .clip half layer
  fails := fails + (← expect "an outer mask clips the layer once"
    (⟦capped⟧ (0, 0) clear == Rgba.ofStraight ⟨0, 0, 255, 64⟩))
  let moved : DisplayList := .transform (.translate (-2) 4)
    (.transform (.scale 3 2) (.clip (.rect ⟨1, 0, 2, 1⟩) (tile blue)))
  fails := fails + (← expect "nested translation, anisotropic scale and local clip"
    (⟦moved⟧ (0, 4) clear == clear && ⟦moved⟧ (1, 4) red == blue &&
     ⟦moved⟧ (3, 5) red == blue && ⟦moved⟧ (4, 5) red == red && ⟦moved⟧ (2, 6) red == red))
  let collapsed : DisplayList := .transform (.scale 1 0) (tile red)
  fails := fails + (← expect "singular map paints nothing" (⟦collapsed⟧ (0, 0) blue == blue))
  let grad := Paint.linear ⟨0, 0⟩ ⟨2, 0⟩ [(0, red), (1, blue)]
  let sweep : DisplayList := .transform (.translate 10 0)
    (.fill (Path.rect 0 0 2 1) .nonzero grad)
  fails := fails + (← expect "gradient travels with the geometry"
    (⟦sweep⟧ (10, 0) clear == grad.color8 0 0 && ⟦sweep⟧ (11, 0) clear == grad.color8 1 0))
  let line : DisplayList := .stroke (Path.line ⟨1, 2⟩ ⟨4, 2⟩) {width := 2} (.solid blue)
  fails := fails + (← expect "stroke covers both sides of the centre line"
    (⟦line⟧ (2, 1) clear == blue && ⟦line⟧ (2, 2) clear == blue && ⟦line⟧ (2, 3) red == red))
  let rounded : DisplayList := .roundedRect ⟨0, 0, 10, 10⟩ 5 (.solid red)
  let ring : DisplayList := .border ⟨0, 0, 10, 10⟩ 3 2 (.solid blue)
  fails := fails + (← expect "rounded corner and inward border hole"
    (⟦rounded⟧ (0, 0) clear == clear && ⟦rounded⟧ (5, 4) clear == red &&
     ⟦ring⟧ (0, 4) clear == blue && ⟦ring⟧ (2, 4) red == red))
  let shadow : DisplayList := .shadow (Mask.ofRect ⟨0, 0, 3, 3⟩) ⟨2, -1, 1, red⟩
  fails := fails + (← expect "offset three-by-three box shadow"
    (⟦shadow⟧ (3, 0) clear == red && (⟦shadow⟧ (1, 0) clear).a == 85 &&
     ⟦shadow⟧ (0, 0) clear == clear))
  let img := Image.ofFn 2 1 fun x _ => if x == 0 then red else blue
  let scaled : DisplayList := .transform (.scale 2 1) (.image img .nearest)
  let mixed : DisplayList := .transform (.translate (1 / 2) 0) (.image img .bilinear)
  fails := fails + (← expect "nearest and bilinear image reconstruction with finite extent"
    (⟦scaled⟧ (1, 0) clear == red && ⟦scaled⟧ (2, 0) clear == blue &&
     ⟦mixed⟧ (1, 0) clear == Rgba.ofRgb 128 0 128 && ⟦mixed⟧ (2, 0) clear == clear))
  let glyph : OutlineGlyph := ⟨Path.rect 0 0 1 1, Aff.translate 2 1⟩
  let run : DisplayList := .transform (.scale 2 1) (.glyphRun #[glyph] (.solid red))
  fails := fails + (← expect "glyph placement precedes the run transform"
    (⟦run⟧ (2, 1) clear == clear && ⟦run⟧ (5, 1) clear == red))
  return fails

private def validation : IO Nat := do
  let lim := Limits.default
  let mut fails := 0
  let scene : DisplayList := .container [tile red, .clip (.rect ⟨0, 0, 1, 1⟩) (tile blue)]
  fails := fails + (← expect "scene and nested clip share a node budget"
    (decide (scene.WellFormed {lim with nodes := 5, treeDepth := 3}) &&
     !decide (scene.WellFormed {lim with nodes := 4}) &&
     !decide (scene.WellFormed {lim with treeDepth := 2}) &&
     !decide (scene.WellFormed {lim with children := 1})))
  let bad : DisplayList := .fill .empty .nonzero (.linear ⟨0, 0⟩ ⟨1, 0⟩ [(1, red), (0, blue)])
  let shadow : DisplayList := .shadow (Mask.ofRect ⟨0, 0, 3, 3⟩) ⟨0, 0, 1, red⟩
  fails := fails + (← expect "reject nonmonotone gradient and oversized blurred mask"
    (!decide (bad.WellFormed lim) && !decide (shadow.WellFormed {lim with side := 4})))
  return fails

/-- Pixel examples and executable well-formedness checks. -/
def suite : Suite where
  name := "graphics.denotation"
  run := do return (← pixels) + (← validation)

end Tests.Graphics.Denotation
