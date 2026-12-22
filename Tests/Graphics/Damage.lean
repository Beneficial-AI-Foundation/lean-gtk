import LeanGtk.Graphics.Damage
import Tests.Kit.Suite
import Tests.Kit.Prop

/-! # Incremental repaint versus full render (Plan.md §4.3 R-4) -/

namespace Tests.Graphics.Damage

open LeanGtk Tests.Kit

private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255

private def tile (x : Int) : DisplayList :=
  .opacityGroup 137 (.fill (Path.rect x 0 2 2) .nonzero (.solid blue))

private def scene (x : Int) : DisplayList :=
  .container [.roundedRect ⟨0, 0, 9, 1⟩ 0 (.solid red), tile x]

private def incremental (a b : DisplayList) : Bool :=
  let bg := Rgba.ofStraight ⟨55, 11, 33, 127⟩
  let s := Image.ofFn 9 2 (fun _ _ => blue)
  let out := repaint b (damage a b) bg (frame a bg s)
  out.bytes == (frame b bg s).bytes && out.w == s.w && out.h == s.h

/-- Test clips with holes, suffix removal, transparent layers and unknown raster extents. -/
def suite : Suite where
  name := "graphics.damage"
  run := do
    let mut fails := 0
    let moved := damage (scene 0) (scene 7)
    fails := fails + (← expect "gaps and unchanged backdrops are clean"
      (decide (moved.contains (0,0)) && decide (moved.contains (8,1)) &&
       !decide (moved.contains (3,0)) && !decide ((damage (scene 1) (scene 1)).contains (2,1))))
    let short : DisplayList := .container [tile 2]
    let long : DisplayList := .container [tile 2, tile 4]
    fails := fails + (← expect "added and removed suffix"
      (incremental short long && incremental long short &&
       !decide ((damage long short).contains (2,0))))
    let img := Image.ofFn 1 1 (fun _ _ => red)
    let shifted : DisplayList := .transform (.translate 2 1) (.image img .nearest)
    fails := fails + (← expect "unknown extents fall back to full repaint"
      (decide ((damage short shifted).contains (100,100)) && incremental short shifted))
    fails := fails + (← checkWith "moved translucent tile repaint" (do
      return (← Gen.intRange (-2) 10, ← Gen.intRange (-2) 10)) (fun _ => [])
      (fun (x,y) => incremental (scene x) (scene y)) 24)
    return fails

end Tests.Graphics.Damage
