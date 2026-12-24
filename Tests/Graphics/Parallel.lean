import LeanGtk.Graphics.Fast.Parallel
import LeanGtk.Tree.Fast.Spans
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Parallel bands against the sequential renderers (Plan.md §4.12 P-4, §9)

The two sides are different code: the reference interprets the list once
per pixel, the bands run span kernels with a row offset in tasks.
-/

namespace Tests.Graphics.Parallel
open LeanGtk Tests.Kit

private abbrev G := Tests.Kit.Gen

private def genRgba : G Rgba := do
  let c ← Gen.nat 255
  let d ← Gen.nat 255
  let a ← Gen.oneOf (Gen.nat 255) [pure 255, pure 0]
  return .ofStraight ⟨c.toUInt8,d.toUInt8,(c+d).toUInt8,a.toUInt8⟩

private def genRect : G IRect := do
  let x ← Gen.intRange (-4) 20
  let y ← Gen.intRange (-4) 20
  return ⟨x,y,x+(← Gen.nat 16),y+(← Gen.nat 16)⟩

-- Subpixel edges, so that bands cut through partial coverage.
private def genFrame : G Rect := do
  let r ← genRect
  let j ← Gen.intRange 0 63
  return ⟨⟨r.x0*64+j⟩,⟨r.y0*64-j⟩,⟨r.x1*64+7⟩,⟨r.y1*64+j⟩⟩

private def genPaint : G Paint := do
  let a ← genRgba
  let b ← genRgba
  let stops : List (Rat × Rgba) := [(0,a),(1/3,b),(1,a)]
  Gen.oneOf (pure (.solid a)) [
    pure (.gradient {shape := .linear ⟨0,1⟩ ⟨9,20⟩,stops}),
    pure (.gradient {shape := .radial ⟨8,9⟩ 11,stops})]

private def genImage : G Image := do
  let w ← Gen.nat 9
  let h ← Gen.nat 9
  let a ← genRgba
  let b ← genRgba
  return Image.ofFn w h fun x y => if (x+2*y)%3 == 0 then a else b

private def outline (r : IRect) : Path :=
  Path.ofRoundedRect ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩ 90

private def genLeaf : G DisplayList := do
  let r ← genRect
  let f ← genFrame
  let p ← genPaint
  let c ← genRgba
  let img ← genImage
  let n ← Gen.nat 3
  Gen.oneOf (pure (.fill (outline r) .nonzero p)) [
    pure (.stroke (outline r) {width := n} p),
    pure (.roundedRect f (.ofPx n) p),
    pure (.border f (.ofPx n) ⟨n*40⟩ p),
    pure (.shadow (Mask.ofRect r) ⟨n,-1,n,c⟩),
    pure (.image img .nearest),
    pure (.glyphRun #[⟨outline ⟨0,0,4,7⟩,.translate r.x0 (r.y0+1/3)⟩,
      ⟨outline ⟨0,0,5,3⟩,.translate (r.x0+4) r.y0⟩] p),
    pure (.transform ⟨3/2,0,0,-(n : Rat)-1/2,r.x0,r.y1⟩ (.image img .bilinear)),
    pure (.transform ⟨1,1/3,-1/4,1,2,1⟩ (.fill (outline r) .evenOdd p))]

private def genScene : Nat → G DisplayList
  | 0 => genLeaf
  | n+1 => do
    let r ← genRect
    let a ← Gen.nat 255
    let cs ← Gen.listOf 3 (genScene n)
    let c : DisplayList := .container cs
    Gen.oneOf (pure c) [genLeaf, pure (.clip (.rect r) c), pure (.opacityGroup a.toUInt8 c),
      pure (.clip (.mask (Mask.ofRect r)) c),
      pure (.opacityGroup a.toUInt8 (.clip (.rect r) c)),
      pure (.transform (.translate 1 (1/2)) c)]

private structure Case where
  w : Nat
  h : Nat
  clip : IRegion
  scene : DisplayList
  workers : Nat
  grain : Nat
  heights : List Nat
  salt : Nat

private instance : ToString Case where
  toString c := s!"{c.w}x{c.h}, {c.clip.rects.length} clip rectangles, {c.workers} workers, " ++
    s!"grain {c.grain}, heights {c.heights}, {repr (c.clip.rects.map fun r => (r.x0,r.y0,r.x1,r.y1))}"

private def genCase : G Case := do
  let side := Gen.oneOf (Gen.nat 22) [Gen.nat 22, Gen.nat 2]
  let w ← side
  let h ← side
  let rs ← Gen.listOf 3 genRect
  let clip ← Gen.oneOf (pure ⟨rs⟩) [pure (.ofRect ⟨0,0,w,h⟩)]
  let scene ← genScene 2
  let workers ← Gen.nat 9
  let grain ← Gen.nat 12
  let heights ← Gen.listOf 6 (Gen.nat 7)
  let salt ← Gen.nat 250
  return {w,h,clip,scene,workers,grain,heights,salt}

private def same (a b : Surface) : Bool := a.w == b.w && a.h == b.h && a.bytes == b.bytes

private def tree (d : DisplayList) : PaintedTree :=
  let frame : IRect := ⟨-1,1,19,21⟩
  ⟨{id := default,frame,extent := frame,clips := true,own := [d],opacity := 201,children := #[]},none⟩

-- Colour channels may exceed alpha here.
private def rawSurface (c : Case) : Surface :=
  ⟨c.w,c.h,Buf.build (4*c.w*c.h) (fun i => (i*37+c.salt).toUInt8),(Buf.build_spec _ _).1⟩

private def raw (c : Case) : Bool :=
  let s := rawSurface c
  let expected := render c.scene c.clip s
  same (Parallel.render c.workers c.scene c.clip s c.grain) expected &&
    same (Parallel.raster (Parallel.anyBytes c.scene) c.heights c.clip s fun _ _ => trivial) expected

private def painted (c : Case) : Bool :=
  let pixel := fun x y : Nat => Rgba.ofStraight ⟨(x*9).toUInt8,(y*7).toUInt8,3,(c.salt+x+y).toUInt8⟩
  let s := Image.ofFn c.w c.h pixel
  have hp : s.Premul := Image.ofFn_premul _ _ _
  let t := tree c.scene
  let expected := Spans.renderPremul t c.clip s hp
  same (Parallel.renderPremul c.workers t.displayList c.clip s hp c.grain) expected &&
    same (Parallel.raster (Parallel.spans t.displayList) c.heights c.clip s
      (Parallel.slice_premul hp)) expected

private def partitions : Bool :=
  Parallel.bands [] 2 7 == [(2,5)] && Parallel.bands [2,0,2] 2 7 == [(2,2),(4,2),(6,1)] &&
    Parallel.bands [9,1] 2 7 == [(2,5)] && Parallel.bands [0,0] 3 3 == [] &&
    Parallel.bands [1,1,1] 0 3 == [(0,1),(1,1),(2,1)]

private def fixedScene : DisplayList :=
  .container [.roundedRect ⟨100,90,3500,2500⟩ 700 (.solid (.ofRgb 200 40 90)),
    .opacityGroup 120 (.container [.fill (outline ⟨9,3,50,44⟩) .nonzero
      (.gradient {shape := .linear ⟨0,0⟩ ⟨60,40⟩,stops := [(0,.ofRgb 1 2 250),(1,.ofRgb 250 9 9)]}),
      .border ⟨200,300,3000,2700⟩ 100 130 (.solid (.ofRgb 8 200 8))]),
    .clip (.rect ⟨5,20,60,31⟩) (.stroke (outline ⟨0,11,58,40⟩) {width := 3} (.solid (.ofRgb 0 0 0)))]

-- Edge sizes, one worker, more workers than rows, and grain selection.
private def sizes : Bool :=
  [(0,0),(0,9),(9,0),(1,1),(5,1),(1,5),(13,7),(64,48)].all fun (w,h) =>
    let s := FastSolid.image w h (.ofRgb 30 60 90)
    let clip : IRegion := .ofRect ⟨0,0,w,h⟩
    let expected := render fixedScene clip s
    [0,1,2,3,5,8,100].all fun workers =>
      same (Parallel.render workers fixedScene clip s 1) expected &&
      same (Parallel.render workers fixedScene clip s 0) expected &&
      same (Parallel.render workers fixedScene clip s) expected

private def policy : Bool :=
  let s := FastSolid.image 64 48 .transparent
  let clip : IRegion := .ofRect ⟨0,0,64,48⟩
  Parallel.count 8 1 clip s == 8 && Parallel.count 100 1 clip s == 48 &&
    Parallel.count 8 1024 clip s == 3 && Parallel.count 8 0 clip s == 0 &&
    Parallel.count 8 Parallel.defaultGrain clip s == 0 && Parallel.even 5 clip s == [10,10,10,10] &&
    Parallel.count 8 1 (.ofRect ⟨60,45,90,90⟩) s == 3

@[noinline] private def once (salt : Nat) (s : Surface) : ByteArray :=
  (Parallel.render (2 + salt % 9) fixedScene (.ofRect ⟨0,0,64,48⟩) s 1).bytes

private def stress (rounds : Nat) : Bool :=
  let s := FastSolid.image 64 48 (.ofRgb 30 60 90)
  let expected := (render fixedScene (.ofRect ⟨0,0,64,48⟩) s).bytes
  Fold.range 0 rounds true fun ok i => ok && once i s == expected &&
    Buf.rd s.bytes 0 == 30

/-- Random scenes, sizes, partitions and worker counts, with byte equality. -/
def suite : Suite where
  name := "graphics.parallel"
  run := do
    let a ← expect "band partitions, zero heights and cut-off rows" partitions
    let b ← expect "band count policy" policy
    let c ← expect "edge sizes and worker counts" sizes
    let d ← checkWith "parallel versus reference over arbitrary bytes" genCase (fun _ => []) raw 150
    let e ← checkWith "parallel versus sequential spans" genCase (fun _ => []) painted 150
    let f ← expect "repeated parallel renders are identical and keep a shared input" (stress 300)
    return a+b+c+d+e+f

end Tests.Graphics.Parallel
