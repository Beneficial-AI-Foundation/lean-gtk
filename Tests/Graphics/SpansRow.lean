import LeanGtk.Tree.Fast.Spans
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Closure-free mask and image rows (Plan.md §4.3 R-6, R-8, §4.12 P-1, §8.4)

The slow side of every comparison is a renamed copy of the reference folds, tied to
`Surface.mapRegion` by `rfl`, with the composited colours of the specification. Surfaces and
images hold random bytes, so most pixels are not premultiplied; a second arm uses
premultiplied bytes.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Graphics.SpansRow
open LeanGtk Tests.Kit Surface

private def slowMap (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) : Surface :=
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  Fold.range (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) s fun acc y =>
    Fold.range x0 x1 acc fun row x => mapPixel clip f x y row

example : @slowMap = @Surface.mapRegion := rfl

private def slowSolid (s : Surface) (r : IRect) (m : Mask) (c : Rgba) : Surface :=
  slowMap s (.ofRect r) fun p d => over₈ (c.modulate (m.get p.1 p.2)) d

private def slowImage (s : Surface) (r : IRect) (g : FastNearest.Grid) (img : Image) : Surface :=
  slowMap s (.ofRect r) fun p d => over₈ (g.sample p img) d

/-- `n` pseudo-random bytes; about half are 0 or 255, the ends of alpha and coverage. -/
private def noise (n seed : Nat) : ByteArray :=
  (Fold.range 0 n (ByteArray.emptyWithCapacity n,Rng.ofSeed seed) fun (b,r) _ =>
    let (x,r) := r.next
    let v := x.toNat / 65536
    (b.push (match v%4 with | 0 => 0 | 1 => 255 | _ => (v/4).toUInt8),r)).1

private def raw (w h seed : Nat) : Surface :=
  let b := noise (4*w*h) seed
  if ok : b.size = 4*w*h then ⟨w,h,b,ok⟩ else ⟨0,0,{},rfl⟩

/-- The same pixels with every channel clamped to alpha. -/
private def premul (s : Surface) : Surface := Image.ofFn s.w s.h fun x y => s.get x y

private def mask (x y : Int) (w h seed : Nat) : Mask :=
  let b := noise (w*h) seed
  if ok : b.size = w*h then ⟨x,y,w,h,b,ok⟩ else .empty

private def colour (seed : Nat) : Rgba := (raw 1 1 seed).get 0 0

private abbrev Case := ((Nat × Nat) × (Nat × Nat)) × ((Int × Int) × (Int × Int)) × Nat

private def cases : Gen Case :=
  let at' := Gen.pair (Gen.intRange (-6) 30) (Gen.intRange (-6) 14)
  Gen.pair (Gen.pair (Gen.pair (Gen.nat 28) (Gen.nat 9)) (Gen.pair (Gen.nat 24) (Gen.nat 9)))
    (Gen.pair (Gen.pair at' at') (Gen.nat 1000000))

private def boxes (s : Surface) (x0 y0 x1 y1 : Int) : List IRect :=
  [⟨x0,y0,x1,y1⟩,⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩,s.bounds]

private def same (a b : Surface) : Bool := a.w == b.w && a.h == b.h && a.bytes == b.bytes

private def sameSolid : Case → Bool
  | (((w,h),(mw,mh)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let m := mask (x0/2) (y0/2) mw mh (seed+1)
    let ink := colour (seed+2)
    let inks := [ink,.ofRgb ink.r ink.g ink.b,.transparent,ink.modulate 128]
    [s,premul s].all fun s => (m.bounds ∩ s.bounds :: boxes s x0 y0 x1 y1).all fun r =>
      inks.all fun c => same (SolidRow.rows s r m c) (slowSolid s r m c)

private def opaqueImage (img : Image) : Image :=
  Image.ofFn img.w img.h fun x y => let c := img.get x y; .ofRgb c.r c.g c.b

/-- Scale one, then enlarging, shrinking, shifted, reflected and constant axes. -/
private def grids (dx dy : Int) : List FastNearest.Grid :=
  ImageRow.identity ::
    ([⟨1,0,0,1,dx,dy⟩,⟨3/2,0,0,3/2,dx,dy⟩,⟨3,0,0,2,dx,dy⟩,⟨2/7,0,0,5/3,(dx : Rat)/3,(dy : Rat)/5⟩,
      ⟨-2,0,0,1,dx,dy⟩,⟨1,0,0,-3/2,dx,dy⟩] : List Aff).filterMap FastNearest.prepare? ++
    [⟨⟨0,1,2,by decide⟩,⟨1,0,1,by decide⟩⟩]

private def sameImage : Case → Bool
  | (((w,h),(iw,ih)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let img := raw iw ih (seed+1)
    [s,premul s].all fun s => (boxes s x0 y0 x1 y1).all fun r =>
      [img,premul img,opaqueImage img].all fun img => (grids x1 y0).all fun g =>
        same (ImageRow.rows s r g img) (slowImage s r g img)

/-- The whole renderer against the denotation, with one and with several clip rectangles. -/
private def sameRender : Case → Bool
  | (((w,h),(iw,ih)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let img := raw iw ih (seed+1)
    let frame : IRect := ⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩
    let box : Rect := ⟨⟨64*x0+13⟩,⟨64*y0+29⟩,⟨64*(x0+9)+40⟩,⟨64*(y0+5)+7⟩⟩
    let d : DisplayList := .container [
      .image img .nearest,
      .roundedRect box 0 (.solid (colour (seed+2))),
      .clip (.rect frame) (.transform ⟨3/2,0,0,3/2,x0,y0⟩ (.image img .nearest)),
      .transform ⟨-1,0,0,2,x1,y1⟩ (.image (opaqueImage img) .nearest),
      .roundedRect box (.ofPx 2) (.solid (.ofRgb 20 90 200))]
    let t : PaintedTree := ⟨{id := default, frame := s.bounds, extent := s.bounds, clips := true,
                              own := [d], opacity := 255, children := #[]},none⟩
    [(.ofRect s.bounds : IRegion),.ofRect frame,⟨[⟨0,0,9,4⟩,⟨5,2,20,7⟩]⟩].all fun clip =>
      same (Spans.render t clip s) (slowMap s clip ⟦t.displayList⟧)

/-- Literal bytes: a clear pixel is clamped, a half covered one is rounded, the rest is kept. -/
private def literal : Bool :=
  let s : Surface := ⟨4,1,⟨#[9,200,3,100, 10,20,30,255, 1,2,3,255, 9,200,3,100]⟩,rfl⟩
  let m : Mask := ⟨0,0,4,1,⟨#[0,128,255,255]⟩,rfl⟩
  (SolidRow.rows s ⟨0,0,3,1⟩ m (.ofRgb 200 100 0)).bytes ==
    ⟨#[9,100,3,100, 105,60,15,255, 200,100,0,255, 9,200,3,100]⟩

/-- Literal bytes of an image row over known pixels: opaque, translucent, translucent with
colours above alpha (they are clamped to 100), clear with colours (clamped to nothing), and opaque
over a destination that is not premultiplied. -/
private def literalImage : Bool :=
  let s : Surface := ⟨5,1,⟨#[9,9,9,255, 0,0,0,0, 0,0,0,0, 9,200,3,100, 9,200,3,100]⟩,rfl⟩
  let img : Image := ⟨5,1,⟨#[1,254,255,255, 10,99,100,100, 101,255,7,100, 9,8,7,0, 5,6,7,255]⟩,rfl⟩
  (ImageRow.rows s s.bounds ImageRow.identity img).bytes ==
    ⟨#[1,254,255,255, 10,99,100,100, 100,100,7,100, 9,100,3,100, 5,6,7,255]⟩

/-- Every colour byte (the column) with every alpha (the row), in a different channel order for
each channel. Over a clear destination the result is the minimum with alpha, computed here without
`clampTo`. A second image row over it as destination, and masked ink, read the same pixels. -/
private def everyPair : Bool :=
  let bytes := Buf.build (4*256*256) fun i =>
    let c := i/4 % 256
    (match i%4 with | 0 => c | 1 => 255-c | 2 => (c+128)%256 | _ => i/1024).toUInt8
  let least := Buf.build (4*256*256) fun i =>
    let c := i/4 % 256
    (min (i/1024) (match i%4 with | 0 => c | 1 => 255-c | 2 => (c+128)%256 | _ => 255)).toUInt8
  if ok : bytes.size = 4*256*256 then
    let img : Image := ⟨256,256,bytes,ok⟩
    let clear := Image.ofFn 256 256 fun _ _ => .transparent
    let r := img.bounds
    let half : Mask := mask 0 0 256 256 3
    (ImageRow.rows clear r ImageRow.identity img).bytes == least &&
      (ImageRow.rows img r ImageRow.identity clear).bytes == least &&
      same (ImageRow.rows img r ImageRow.identity img) (slowImage img r ImageRow.identity img) &&
      same (SolidRow.rows img r half (.ofRgb 200 100 0)) (slowSolid img r half (.ofRgb 200 100 0))
  else false

/-- Scales that repeat columns, rows, both or neither, with an offset. The last one is no whole
number, and the one before it has its corner between two pixels. -/
private def copyGrids (dx dy : Int) : List FastNearest.Grid :=
  ([⟨1,0,0,1,dx,dy⟩,⟨2,0,0,2,dx,dy⟩,⟨3,0,0,3,dx,dy⟩,⟨1,0,0,3,dx,dy⟩,⟨3,0,0,1,dx,dy⟩,
    ⟨1,0,0,1,(dx : Rat)+1/3,(dy : Rat)+1/2⟩,⟨2003/1000,0,0,2003/1000,dx,dy⟩] : List Aff).filterMap
    FastNearest.prepare?

/-- The image with the alpha of one pixel lowered, its colour bytes kept above it. -/
private def pierce (img : Image) (x y : Nat) : Image :=
  if x < img.w ∧ y < img.h then
    ⟨img.w,img.h,Buf.wr img.bytes (off img.w x y+3) 100,(Buf.size_wr ..).trans img.size_eq⟩
  else img

/-- Rows that are copies, for one image size, offset and clip: the opaque image, then one
translucent pixel at the first, a middle and the last visible source column, one column outside
them on both sides, and in the first, a middle and the last visible source row. -/
private def sameCopies (s : Surface) (img : Image) (dx dy : Int) (r : IRect) : Bool :=
  (copyGrids dx dy).all fun g =>
    let box := r ∩ s.bounds
    let clampTo (v : Int) (n : Nat) : Nat := min v.toNat (n-1)
    let x0 := clampTo (g.x.index box.x0) img.w
    let x1 := clampTo (g.x.index (box.x1-1)) img.w
    let y0 := clampTo (g.y.index box.y0) img.h
    let y1 := clampTo (g.y.index (box.y1-1)) img.h
    same (ImageRow.rows s r g img) (slowImage s r g img) &&
      [x0,(x0+x1)/2,x1,x0-1,x1+1].all fun x => [y0,(y0+y1)/2,y1].all fun y =>
        let img := pierce img x y
        same (ImageRow.rows s r g img) (slowImage s r g img)

/-- Clips at each edge, inside, and beyond the surface. The odd corners start in the middle of a
block of a scaled pixel. The offsets leave the image partly outside on each side. -/
private def everyCopy : Bool :=
  let s := raw 19 13 21
  let img := opaqueImage (raw 11 8 22)
  [((0 : Int),(0 : Int)),(-4,-5),(9,7),(-3,6),(5,-2)].all fun (dx,dy) =>
    ([s.bounds,⟨0,0,1,13⟩,⟨18,0,19,13⟩,⟨0,0,19,1⟩,⟨0,12,19,13⟩,⟨1,1,18,12⟩,⟨5,4,14,11⟩,⟨7,5,8,6⟩,
      ⟨-3,-3,30,30⟩,⟨6,3,6,9⟩] : List IRect).all fun r => sameCopies s img dx dy r

/-- The image is also the destination. The result is that of two separate images. -/
private def ownSource : Bool :=
  let img := opaqueImage (raw 17 12 23)
  [img,pierce img 0 3,pierce img 16 3,pierce img 8 0].all fun img =>
    [(0,0),(3,2),(-3,-2),(0,1),(1,0)].all fun ((dx,dy) : Int × Int) => (copyGrids dx dy).all fun g =>
      same (ImageRow.rows img img.bounds g img) (slowImage img img.bounds g img)

/-- Random opaque images with one translucent pixel, random offsets and clips. -/
private def randomCopies : Case → Bool
  | (((w,h),(iw,ih)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let img := opaqueImage (raw iw ih (seed+1))
    let r : IRect := ⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩
    [r,s.bounds].all fun r =>
      [img,pierce img (seed%24) (seed/24%9)].all fun img => (copyGrids x1 y0).all fun g =>
        [s,premul s].all fun s => same (ImageRow.rows s r g img) (slowImage s r g img)

/-- Literal bytes: two rows of an opaque page at 1:1, then at scale 2 in both directions. The
destination is not premultiplied, and its last column is outside the page. -/
private def literalCopies : Bool :=
  let img : Image := ⟨2,2,⟨#[1,2,3,255, 4,5,6,255, 7,8,9,255, 250,251,252,255]⟩,rfl⟩
  let s : Surface := ⟨3,2,⟨#[9,200,3,100, 0,0,0,0, 9,200,3,100, 1,1,1,1, 200,0,0,0, 9,200,3,100]⟩,rfl⟩
  (ImageRow.rows s s.bounds ImageRow.identity img).bytes ==
      ⟨#[1,2,3,255, 4,5,6,255, 9,100,3,100, 7,8,9,255, 250,251,252,255, 9,100,3,100]⟩ &&
    match FastNearest.prepare? ⟨2,0,0,2,-1,0⟩ with
    | some g => (ImageRow.rows s s.bounds g img).bytes ==
        ⟨#[1,2,3,255, 4,5,6,255, 4,5,6,255, 1,2,3,255, 4,5,6,255, 4,5,6,255]⟩
    | none => false

private unsafe def addressImpl (s : Surface) : Surface × USize := (s,ptrAddrUnsafe s.bytes)

/-- The surface and the address of its buffer in the compiled test. The surface passes through,
so the compiler cannot keep a second reference to the buffer. The logical value is irrelevant. -/
@[implemented_by addressImpl, noinline] private def located (s : Surface) : Surface × USize := (s,0)

@[noinline] private def inPlace (s : Surface) (m : Mask) (img : Image) (c : Rgba) : Bool :=
  let r := s.bounds
  let (s,start) := located s
  let (s,middle) := located (SolidRow.rows s r m c)
  let (_,last) := located <|
    (grids 3 2).take 4 ++ copyGrids 3 2 |>.foldl (fun s g => ImageRow.rows s r g img) s
  start != 0 && middle == start && last == start

/-- A second owner of the destination keeps its bytes, also when whole rows are copied. The
image that is drawn over itself is such an owner. -/
@[noinline] private def aliasedCopies (s img : Surface) (seed : Nat) : Bool :=
  (copyGrids 3 2).all fun g =>
    (ImageRow.rows s s.bounds g img).bytes != s.bytes &&
      (ImageRow.rows img img.bounds g img).bytes != img.bytes &&
      s.bytes == noise (4*s.w*s.h) seed && same img (opaqueImage (raw img.w img.h (seed+1)))

/-- A second owner of the destination keeps its bytes. -/
@[noinline] private def aliased (s : Surface) (m : Mask) (img : Image) (seed : Nat) : Bool :=
  let a := SolidRow.rows s s.bounds m (.ofRgb 1 2 3)
  let b := ImageRow.rows s s.bounds ImageRow.identity img
  a.bytes != s.bytes && b.bytes != s.bytes && s.bytes == noise (4*s.w*s.h) seed

/-- Differential, literal and in-place checks. A failure prints its seed. -/
def suite : Suite where
  name := "graphics.spansRow"
  run := do
    let a ← check "colour through a mask against the reference" cases sameSolid (trials := 300)
    let b ← check "image rows against the reference" cases sameImage (trials := 200)
    let c ← check "whole renderer against the denotation" cases sameRender (trials := 60)
    let d ← expect "literal bytes" literal
    let g ← expect "literal bytes of an image row" literalImage
    let h ← expect "every colour with every alpha" everyPair
    let exe ← IO.appPath
    let w := 200 + exe.toString.length
    -- The seed differs from the next test: an equal call would be shared and force a copy.
    let e ← expect "destination in place"
      (inPlace (raw w 40 9) (mask 0 0 w 40 6) (raw 90 30 7) (colour 8))
    let f ← expect "aliased destination unchanged"
      (aliased (raw w 40 5) (mask 0 0 w 40 6) (raw 90 30 7) 5)
    let i ← expect "rows that are copies, at every edge" everyCopy
    let j ← expect "rows that are copies, from the destination itself" ownSource
    let k ← check "rows that are copies against the reference" cases randomCopies (trials := 200)
    let l ← expect "literal bytes of copied rows" literalCopies
    let m ← expect "copied rows in place"
      (inPlace (raw w 40 11) (mask 0 0 w 40 6) (opaqueImage (raw 90 30 12)) (colour 8))
    let n ← expect "aliased destination unchanged by copied rows"
      (aliasedCopies (raw w 40 13) (opaqueImage (raw 90 30 14)) 13)
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n

end Tests.Graphics.SpansRow
