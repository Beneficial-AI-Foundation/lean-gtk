import LeanGtk.Graphics.Fast.PageShift
import LeanGtk.App.Snapshot
import Tests.Kit.Suite

/-! # Page displacement through the custom draw path (Plan.md §8.4 R-7, P-3) -/

namespace Tests.Graphics.PageShift

-- Closed terms are computed when the program starts, also when it only opens a window for `--win-field`.
-- Here they would take seconds.
set_option compiler.extract_closed false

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

private def view : IRect := ⟨0,0,60,50⟩

-- What a clipped custom drawing compiles to: the root clip around the clip of the widget.
private def custom (drawing : DisplayList) (root widget : IRect := view) : DisplayList :=
  .clip (.rect root) (.container [.clip (.rect widget) drawing])

private def sheet : Image :=
  Image.ofFn 30 40 fun x y => .ofStraight ⟨(x*8).toUInt8,(y*6).toUInt8,(x*y).toUInt8,(90+4*y).toUInt8⟩

-- One page at (x,y), 70 wide and 90 high unless told otherwise.
private def leaf (x y : Int) (h : Int := 90) (img : Image := sheet) (scale : Rat := 5/2)
    (filter : ImageFilter := .nearest) : DisplayList :=
  paper img x y 70 h scale 0 filter

-- The bare drawing as a real view compiles it, moved by `d`.
private def bareSnapshot (fonts : LayoutFonts .default) (wrapped : Bool) (d : Int × Int) :
    Option (DisplayList × DisplayList) := do
  let cfg : Snapshot.Context .default := {fonts,constraints := .tight ⟨60,50⟩}
  let program : Program (Int × Int) (Int × Int) Empty Unit := {
    init := ((-5,-30),[])
    update := fun d m => ((m.1+d.1,m.2+d.2),[])
    scene := fun m => Window "One page" (.emit {
      kind := .custom "One page"
      props := {minimum := ⟨60,50⟩, clipped := true
                draw := some fun _ _ _ =>
                  let p := leaf m.1 m.2
                  if wrapped then .container [p] else p}})}
  let .ok a := Snapshot.run cfg program none (-5,-30) [] | none
  let .ok b := Snapshot.run cfg program (some a.tree) (-5,-30) [d] | none
  return (a.displayList,b.displayList)

private def bareMoves (fonts : LayoutFonts .default) : Bool :=
  [false,true].all fun wrapped =>
    [((0,24),some 24),((0,-24),some (-24)),((7,24),none),((0,0),none),((7,0),none),
     ((0,49),some 49),((0,50),none),((0,-50),none),((0,77),none)].all fun (d,want) =>
      match bareSnapshot fonts wrapped d with
      | some (a,b) => detect view a b == want
      | none => false

-- The shapes really are the ones that the detector names.
private def bareShape (fonts : LayoutFonts .default) : Bool :=
  match bareSnapshot fonts false (0,24) with
  | some (.clip (.rect root) (.container [.clip (.rect widget)
      (.clip (.rect r) (.transform m (.image _ .nearest)))]),_) =>
    root == view && widget == view && r == ⟨-5,-30,65,60⟩ && m == ⟨5/2,0,0,5/2,-5,-30⟩
  | _ => false

-- A detected shift with the old frame gives the bytes of a fresh frame.
private def reused (a b : DisplayList) (dy : Int) : Bool :=
  let bg := Rgba.ofStraight ⟨110,60,80,170⟩
  let canvas := Image.ofFn 60 50 fun _ _ => bg
  let old := frame a bg canvas
  detect old.bounds a b == some dy &&
    (Scroll.raster (Scroll.reference b) bg old (frame_premul _ _ _) dy).bytes ==
      (frame b bg canvas).bytes

private def bareFrames (_ : Unit) : Bool :=
  -- The page covers the view, ends inside it at the right, or leaves (part of) the strip open.
  [(-5,-30,90),(20,-30,90),(-5,-10,50),(-5,10,30),(-5,-30,40)].all fun (x,y,h) =>
    [24,-24,1,-1,49,-49].all fun dy =>
      reused (custom (leaf x y h)) (custom (leaf x (y+dy) h)) dy

private def bareMisses (_ : Unit) : Bool :=
  let a := custom (leaf (-5) (-30))
  let short : IRect := ⟨0,0,60,49⟩
  let other := Image.ofFn 30 40 fun x y => if x == 29 && y == 39 then .transparent else sheet.get x y
  let p := leaf (-5) (-6)
  let turned := .clip (.rect ⟨-5,-6,65,84⟩)
    (.transform ⟨5/2,0,0,5/2,-5,-6⟩ (.transform ⟨1,0,0,1,0,0⟩ (.image sheet .nearest)))
  let misses : List DisplayList := [
    a, custom p view short, custom p short, custom p view ⟨1,0,60,50⟩,
    custom (leaf (-5) (-6) 90 other), custom (leaf (-5) (-6) 90 sheet (5/2) .bilinear),
    custom (leaf (-5) (-6) 90 sheet 2), custom (leaf (-5) (-6) 89), custom turned,
    custom (.transform .id p), custom (.clip (.rect view) p),
    .clip (.rect view) (.container [.clip (.rect view) p,p])]
  detect view a (custom p) == some 24 && misses.all (fun b => (detect view a b).isNone) &&
    -- The widget clip fails to cover the view in both frames, or in the old one only.
    (detect view (custom (leaf (-5) (-30)) view short) (custom p view short)).isNone &&
    (detect view (custom (leaf (-5) (-30)) view short) (custom p)).isNone

-- Every shape that was taken before the bare page. In `direct` the inner clip is the page.
private def takenBefore (_ : Unit) : Bool :=
  let direct (y : Int) : DisplayList := .clip (.rect view) (.container [leaf (-5) y])
  let two (y : Int) := [leaf (-5) y 40,leaf 9 (y+20) 60 sheet 2 .bilinear]
  let shapes : List (Int → DisplayList) := [
    direct, fun y => .container [leaf (-5) y], fun y => custom (.container [leaf (-5) y]),
    fun y => .container (two y), fun y => .clip (.rect view) (.container (two y)),
    fun y => custom (.container (two y))]
  -- From -30 by 24 the page covers the view in both frames, as a widget clip does.
  shapes.all fun f => [24,-24,49].all fun dy => reused (f (-30)) (f (-30+dy)) dy

-- A program may put the same page in a container in one frame only.
private def mixed (_ : Unit) : Bool :=
  let a := leaf (-5) (-30)
  let b := leaf (-5) (-6)
  reused (custom a) (custom (.container [b])) 24 && reused (custom (.container [a])) (custom b) 24

/-- Actual custom snapshots, ordered translucent overlap and invalidations. -/
def suite : Suite where
  name := "graphics.pageShift"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "page font" false
    let a ← expect "four page scroll in both directions" (snapshot (.single face))
    let b ← expect "ordered overlapping pages and stale inputs" overlap
    let c ← expect "bare page compiles to two clips around it" (bareShape (.single face))
    let d ← expect "bare and wrapped page moved in a custom view" (bareMoves (.single face))
    let e ← expect "bare page reuses the old frame byte for byte" (bareFrames ())
    let f ← expect "bare page with stale input or a small widget clip" (bareMisses ())
    let g ← expect "shapes taken before the bare page" (takenBefore ())
    let h ← expect "bare page in one frame, wrapped in the other" (mixed ())
    return a+b+c+d+e+f+g+h

end Tests.Graphics.PageShift
