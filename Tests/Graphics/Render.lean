import LeanGtk.Graphics.Render
import Tests.Kit.Suite
import Tests.Kit.Prop

/-! # Renderer tests for region clipping and composition (Plan.md §4.3 R-0, R-1) -/

namespace Tests.Graphics.Render

open LeanGtk Tests.Kit

private abbrev RectCoords := Int × Int × Int × Int

private def genCase : Gen (Nat × Nat × List RectCoords) := do
  let w ← Gen.nat 8
  let h ← Gen.nat 8
  let coord := Gen.intRange (-3) 11
  let rs ← Gen.listOf 6 (do return (← coord, ← coord, ← coord, ← coord))
  return (w, h, rs)

private def checkCase (scene : Nat × Nat × List RectCoords) : Bool :=
  let (w, h, rs) := scene
  let clip : IRegion := ⟨rs.map fun (a,b,c,d) => ⟨a,b,c,d⟩⟩
  let col := Rgba.ofStraight ⟨234, 150, 7, 123⟩
  let d : DisplayList := .fill (Path.rect 0 0 8 8) .nonzero (.solid col)
  let bg := fun (x y : Nat) => Rgba.ofRgb (x * 27).toUInt8 0 (y * 21).toUInt8
  let out := render d clip (Image.ofFn w h bg)
  let expected := Image.ofFn w h fun x y =>
    if rs.any (fun (a,b,c,d) => a ≤ x && x < c && b ≤ y && y < d)
      then over₈ col (bg x y) else bg x y
  out.w == w && out.h == h && out.bytes == expected.bytes

private def examples : IO Nat := do
  let mut fails := 0
  let tile : DisplayList := .roundedRect ⟨0, 0, 5, 4⟩ 0 (.solid (.ofRgb 255 0 0))
  let scene : DisplayList := .transform (.translate 1 0) (.opacityGroup 128 (.container [tile, tile]))
  let bg := Rgba.ofRgb 0 0 255
  let s := Image.ofFn 5 4 (fun _ _ => bg)
  let clip : IRegion := ⟨[⟨-1,-1,3,2⟩, ⟨2,1,7,3⟩]⟩
  let result := render scene clip s
  fails := fails + (← expect "overlapping clips blend once, clip holes and off-scene pixels stay blue"
    (result.get 2 1 == Rgba.ofRgb 128 0 127 && result.get 0 0 == bg &&
     result.get 3 0 == bg && result.get 4 2 == Rgba.ofRgb 128 0 127 && result.get 1 3 == bg))
  fails := fails + (← expect "empty region keeps the input" ((render scene .empty s).bytes == s.bytes))
  let raw : Surface := ⟨2, 1, ⟨#[30, 50, 80, 0, 8, 9, 10, 0]⟩, rfl⟩
  let painted := render tile (.ofRect ⟨1, 0, 2, 1⟩) raw
  fails := fails + (← expect "outside the clip even noncanonical bytes are preserved"
    (painted.bytes.toList == [30, 50, 80, 0, 255, 0, 0, 255]))
  return fails

/-- Exercise the compiled renderer on overlapping, empty and out-of-range rectangles. -/
def suite : Suite where
  name := "graphics.render"
  run := do
    return (← examples) + (← checkWith "render versus pointwise source-over" genCase
      (fun _ => []) checkCase 100)

end Tests.Graphics.Render
