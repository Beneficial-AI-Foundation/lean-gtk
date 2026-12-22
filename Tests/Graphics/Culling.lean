import LeanGtk.Graphics.Cull
import LeanGtk.Graphics.Opaque
import Tests.Kit.Suite

/-! # Bounds, culling and opaque-region examples (Plan.md §4.3 R-2, R-3, R-5, §9) -/

namespace Tests.Graphics.Culling

open LeanGtk DisplayList

private def tile (c : Rgba) : DisplayList := .fill (Path.rect 0 0 2 2) .nonzero (.solid c)

private def run : IO Nat := do
  let mut n := 0
  let red := Rgba.ofRgb 255 0 0
  let blue := Rgba.ofRgb 0 0 255
  let moved := transform (.translate (-2) 1) (tile red)
  n := n + (← expect "transformed edge bounds" (moved.bounds == some ⟨-2,1,0,3⟩))
  let shadow : DisplayList := .shadow (Mask.ofRect ⟨0,0,3,2⟩) ⟨2,-1,1,red⟩
  n := n + (← expect "shadow spread and offset" (shadow.bounds == some ⟨1,-2,6,2⟩))
  let img := Image.ofFn 3 2 (fun _ _ => blue)
  let movedImg := transform (.translate 1 1) (.image img .nearest)
  let clipped := clip (.rect ⟨2,1,3,2⟩) movedImg
  n := n + (← expect "outer clip bounds an unknown transformed image"
    (movedImg.bounds.isNone && clipped.bounds == some ⟨2,1,3,2⟩))
  let region : IRegion := ⟨[⟨0,0,1,2⟩, ⟨2,0,3,1⟩]⟩
  let scene := container [moved, tile red, clipped, tile blue]
  let kept := cull region scene
  n := n + (← expect "drop disjoint siblings at half-open edges"
    (match kept with | .container [_, _] => true | _ => false))
  let a := render scene region (Image.ofFn 3 2 (fun _ _ => red))
  let b := render kept region (Image.ofFn 3 2 (fun _ _ => red))
  n := n + (← expect "preserve order, untouched gaps and rendered bytes"
    (a.bytes == b.bytes && b.get 0 0 == blue && b.get 1 0 == red))
  let translucent := opacityGroup 128 (tile blue)
  let stack := container [tile red, translucent]
  n := n + (← expect "translucent paint above an opaque background"
    (!translucent.opaqueRegion (0,0) && stack.opaqueRegion (1,1) &&
     !stack.opaqueRegion (2,1)))
  n := n + (← expect "opaque transformed image masked by rectangular clip"
    (clipped.opaqueRegion (2,1) && !clipped.opaqueRegion (1,1)))
  return n

/-- Check conservative bounds, actual pruning, rendering and opaque membership. -/
def suite : Suite := ⟨"graphics.culling", run⟩

end Tests.Graphics.Culling
