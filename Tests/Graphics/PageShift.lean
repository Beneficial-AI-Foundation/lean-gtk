import LeanGtk.Graphics.Fast.PageShift
import LeanGtk.App.Snapshot
import Tests.Kit.Suite

/-! # Page displacement through the custom draw path (Plan.md §8.4 R-7, P-3) -/

namespace Tests.Graphics.PageShift

open LeanGtk PageShift

private def ink (i : Nat) : Image :=
  Image.ofFn 4 6 fun x y => .ofStraight ⟨(i+40).toUInt8,x.toUInt8,y.toUInt8,139⟩

private def paper (img : Image) (x y : Int) (w h : Int) (scale : Rat := 3/2)
    (offset : Rat := 0) (filter : ImageFilter := .nearest) : DisplayList :=
  .clip (.rect ⟨x,y,x+w,y+h⟩)
    (.transform ⟨scale,0,0,scale,x,y+offset⟩ (.image img filter))

-- Keep S4's actual viewport, geometry, nesting and zoom. Only the backing
-- images are small, since the detector never samples them.
private def snapshot (fonts : LayoutFonts .default) : Bool := Id.run do
  let images := (Array.range 4).map ink
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨1920,1080⟩}
  let program : Program Int Int Empty Unit := {
    init := (480,[])
    update := fun delta old => (old+delta,[])
    scene := fun off => Window "Four pages" (.emit {
      kind := .custom "Four pages"
      props := {minimum := ⟨1920,1080⟩, clipped := true
                draw := some fun _ _ _ => .container (images.mapIdx fun i img =>
                  paper img (48 + 924*(i%2 : Nat)) (1224*(i/2 : Nat)-off) 900 1200).toList}})}
  let .ok a := Snapshot.run cfg program none 480 [] | return false
  let .ok b := Snapshot.run cfg program (some a.tree) 480 [24] | return false
  let view : IRect := ⟨0,0,1920,1080⟩
  return detect view a.displayList b.displayList == some (-24) &&
    detect view b.displayList a.displayList == some 24

private def overlap : Bool := Id.run do
  let bg := Rgba.ofStraight ⟨110,60,80,170⟩
  let old := DisplayList.container [paper (ink 0) 1 (-2) 6 9,paper (ink 1) 3 0 7 9 (5/3) 0 .bilinear]
  let a := paper (ink 0) 1 0 6 9
  let b := paper (ink 1) 3 2 7 9 (5/3) 0 .bilinear
  let next := DisplayList.container [a,b]
  let canvas := Image.ofFn 10 8 fun _ _ => bg
  let prev := frame old bg canvas
  let some dy := detect prev.bounds old next | return false
  let shifted := Scroll.raster (Scroll.reference next) bg prev (frame_premul _ _ _) dy
  let misses : List DisplayList := [
    old, .container [a], .container [b,a], .container [a,b,b],
    .container [paper (ink 2) 1 0 6 9,b], .container [paper (ink 0) 1 0 6 9 (3/2) (1/2),b],
    .container [paper (ink 0) 1 0 6 9 2,b], .container [a,paper (ink 1) 3 2 7 9 (5/3)],
    .container [paper (ink 0) 1 0 6 8,b], .clip (.rect ⟨1,0,10,8⟩) next]
  return dy == 2 && shifted.bytes == (frame next bg canvas).bytes &&
    misses.all fun d => (detect prev.bounds old d).isNone

/-- Actual custom snapshots, ordered translucent overlap and invalidations. -/
def suite : Suite where
  name := "graphics.pageShift"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "page font" false
    let a ← expect "four page scroll in both directions" (snapshot (.single face))
    let b ← expect "ordered overlapping pages and stale inputs" overlap
    return a+b

end Tests.Graphics.PageShift
