import LeanGtk.Graphics.Fast.Layers
import LeanGtk.Graphics.Fast.Parallel
import LeanGtk.Graphics.Fast.Scratch
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Rows over borrowed coverage and cached layers (Plan.md §4.3 R-6, R-7, §4.12 P-1, P-4, §8.4)

The slow side of every comparison is a renamed copy of the reference folds, tied to
`Surface.mapRegion` by `rfl`. Coverage lies in dirty random buffers with an offset, a gap
between the rows and bytes after the window; some buffers are too short. Destinations and layer
images hold random bytes, so most pixels are not premultiplied.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Graphics.SpansRowReuse
open LeanGtk Tests.Kit Surface

private def slowMap (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) : Surface :=
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  Fold.range (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) s fun acc y =>
    Fold.range x0 x1 acc fun row x => mapPixel clip f x y row

example : @slowMap = @Surface.mapRegion := rfl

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

private def colour (seed : Nat) : Rgba := (raw 1 1 seed).get 0 0

private def same (a b : Surface) : Bool := a.w == b.w && a.h == b.h && a.bytes == b.bytes

private abbrev Case := ((Nat × Nat) × (Nat × Nat)) × ((Int × Int) × (Int × Int)) × Nat

private def cases : Gen Case :=
  let at' := Gen.pair (Gen.intRange (-6) 30) (Gen.intRange (-6) 14)
  Gen.pair (Gen.pair (Gen.pair (Gen.nat 28) (Gen.nat 9)) (Gen.pair (Gen.nat 24) (Gen.nat 9)))
    (Gen.pair (Gen.pair at' at') (Gen.nat 1000000))

private def boxes (s : Surface) (x0 y0 x1 y1 : Int) : List IRect :=
  [⟨x0,y0,x1,y1⟩,⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩,s.bounds]

/-- Coverage read by plain list-style indexing, written apart from `Cover.get`. -/
private def plain (x0 y0 : Int) (w h : Nat) (b : ByteArray) (offset stride : Nat) (x y : Int) :
    UInt8 :=
  let i := x-x0
  let j := y-y0
  if 0 ≤ i && i < w && 0 ≤ j && j < h then
    b.data.getD (offset + j.toNat*stride + i.toNat) 0
  else 0

private def sameCover : Case → Bool
  | (((w,h),(mw,mh)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let ink := colour (seed+2)
    let inks := [ink,.ofRgb ink.r ink.g ink.b,.transparent,ink.modulate 128]
    let offset := seed % 11
    let mx := x0/2
    let my := y0/2
    -- Tight rows, rows with a gap and overlapping rows; long, exact and short storage.
    [mw,mw+seed%5,mw/2].all fun stride =>
      let exact := offset + mh*stride + mw
      [exact+37,exact,exact/2].all fun size =>
        let b := noise size (seed+1)
        let k : SolidRow.Cover := ⟨mx,my,mw,mh,b,offset,stride⟩
        [s,premul s].all fun s => (⟨mx,my,mx+mw,my+mh⟩ ∩ s.bounds :: boxes s x0 y0 x1 y1).all fun r =>
          inks.all fun c => same (SolidRow.rowsIn s r k c)
            (slowMap s (.ofRect r) fun p d =>
              over₈ (c.modulate (plain mx my mw mh b offset stride p.1 p.2)) d)

private def sameLayer : Case → Bool
  | (((w,h),(iw,ih)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let img := raw iw ih (seed+1)
    let ox := x1/2
    let oy := y1/2
    [s,premul s].all fun s => (⟨ox,oy,ox+iw,oy+ih⟩ ∩ s.bounds :: boxes s x0 y0 x1 y1).all fun q =>
      [img,premul img].all fun img => [0,255,1,(seed%256).toUInt8].all fun a =>
        same (Layers.layerRows s q ox oy img a) (slowMap s (.ofRect q) fun p d =>
          over₈ ((img.get (p.1-ox) (p.2-oy)).modulate a) d)

/-- Prepared layers under one, two overlapping and no clip rectangles. -/
private def sameComposite : Case → Bool
  | (((w,h),(iw,ih)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let img := raw iw ih (seed+1)
    let box : IRect := ⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩
    [0,255,(seed%256).toUInt8].all fun a =>
      let body : DisplayList := .container [.image img .nearest]
      let d : DisplayList := .clip (.rect box) (.opacityGroup a body)
      match Layers.prepare? .default 100000 none d with
      | none => false
      | some p => ([.ofRect s.bounds,.ofRect ⟨2,1,15,6⟩,⟨[⟨0,0,9,4⟩,⟨5,2,20,7⟩]⟩,⟨[]⟩] :
          List IRegion).all fun region =>
        same (p.composite region s) (slowMap s (region ∩ .ofRect box) fun q c =>
          over₈ ((⟦body⟧ q .transparent).modulate a) c)

/-- Antialiased solid shapes in bands of random heights, on raw destinations. -/
private def sameBands : Case → Bool
  | (((w,h),(a,b)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let frame : IRect := ⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩
    let box (x y : Int) : Rect := ⟨⟨64*x+13⟩,⟨64*y+29⟩,⟨64*(x+9)+40⟩,⟨64*(y+5)+7⟩⟩
    let d : DisplayList := .container [
      .roundedRect (box x0 y0) 0 (.solid (colour (seed+2))),
      .roundedRect (box x1 y1) (.ofPx 2) (.solid (.ofRgb 20 90 200)),
      .roundedRect (box 1 0) (.ofPx 3) (.solid ((colour (seed+3)).modulate 90))]
    [(.ofRect s.bounds : IRegion),.ofRect frame,⟨[⟨0,0,9,4⟩,⟨5,2,20,7⟩]⟩].all fun clip =>
      let expected := slowMap s clip ⟦d⟧
      same (Parallel.raster (Parallel.anyBytes d) [a%4,b,1] clip s fun _ _ => trivial) expected &&
        same (Parallel.render 3 d clip s 1) expected

/-- Shapes drawn through one dirty scratch, often larger than the mask, on raw destinations. -/
private def sameScratch : Case → Bool
  | (((w,h),(a,b)),((x0,y0),(x1,y1)),seed) =>
    let s := raw w h seed
    let point (x y : Int) (k : Nat) : Raster.FPt := ⟨256*x + (seed/k)%256,256*y + (seed/(3*k))%256⟩
    let shape (i : Nat) : RasterScratch.Draw :=
      let clip : IRegion := if i == 2 then ⟨[⟨0,0,9,4⟩,⟨5,2,20,7⟩]⟩ else .ofRect ⟨i,0,28,9-i⟩
      ⟨clip,.solid (if i == 1 then .ofRgb 20 90 200 else colour (seed+3+i)),
        Raster.polygonEdges #[point x0 y0 1,point x1 y0 7,point (x1+i) y1 11,point 3 b 13],.nonzero⟩
    let ds := [shape 0,shape 1,shape 2,shape 3]
    let expected := ds.foldl (fun t d =>
      let m := Raster.fill d.edges d.rule (d.clip.bounds ∩ t.bounds) {}
      slowMap t (d.clip ∩ .ofRect m.bounds) fun p c =>
        over₈ ((DisplayList.samplePaint Aff.id p d.paint).modulate (m.get p.1 p.2)) c) s
    [0,40*a,900].all fun len =>
      same (RasterScratch.drawAll .default {} ⟨noise len (seed+9)⟩ ds s).1 expected

/-- Literal bytes. A window of 2 × 2 in a buffer of 9: the bytes 7 and 77 are never read. The
clear pixel is clamped and the last column is outside the window. -/
private def literal : Bool :=
  let row := #[9,200,3,100, 10,20,30,255, 9,200,3,100]
  let s : Surface := ⟨3,2,⟨row ++ row⟩,rfl⟩
  let k : SolidRow.Cover := ⟨0,0,2,2,⟨#[7,0,128,77,77,255,0,77,77]⟩,1,4⟩
  let red := Rgba.ofRgb 200 100 0
  let img : Image := ⟨1,2,⟨#[255,0,0,255, 9,9,9,0]⟩,rfl⟩
  (SolidRow.rowsIn s ⟨0,0,3,2⟩ k red).bytes ==
      ⟨#[9,100,3,100, 105,60,15,255, 9,100,3,100, 200,100,0,255, 10,20,30,255, 9,100,3,100]⟩ &&
    (Layers.layerRows s ⟨0,0,2,2⟩ 1 0 img 128).bytes ==
      ⟨#[9,100,3,100, 133,10,15,255, 9,200,3,100, 9,100,3,100, 10,20,30,255, 9,200,3,100]⟩

private unsafe def addressImpl (s : Surface) : Surface × USize := (s,ptrAddrUnsafe s.bytes)

/-- The surface and the address of its buffer in the compiled test. The surface passes through,
so the compiler cannot keep a second reference to the buffer. The logical value is irrelevant. -/
@[implemented_by addressImpl, noinline] private def located (s : Surface) : Surface × USize := (s,0)

private def disc (w : Nat) : DisplayList :=
  .roundedRect ⟨.ofPx 2,.ofPx 3,.ofPx (w-2),.ofPx 30⟩ (.ofPx 9) (.solid ((Rgba.ofRgb 9 80 90).modulate 77))

private def group (w : Nat) (img : Image) : DisplayList :=
  .clip (.rect ⟨3,2,w-1,38⟩) (.opacityGroup 99 (.container [.image img .nearest]))

/-- Every user of the rows leaves the pixels in the buffer that it was given. -/
@[noinline] private def inPlace (s : Surface) (b : ByteArray) (img : Image) : Bool :=
  let r := s.bounds
  let w := s.w
  match Layers.prepare? .default 1000000 none (group w img) with
  | none => false
  | some p =>
    let (s,start) := located s
    let (s,a) := located (SolidRow.rowsIn s r ⟨1,-2,w,40,b,3,w+2⟩ (.ofRgb 7 8 9))
    let (s,b) := located (Layers.layerRows s r 4 5 img 130)
    let (s,c) := located (p.composite (.ofRect r) s)
    let (s,d) := located (Parallel.render 0 (disc w) (.ofRect r) s)
    let (_,e) := located (RasterScratch.draw .default {} ⟨noise 20000 3⟩ ⟨.ofRect r,
      .solid ((Rgba.ofRgb 90 8 9).modulate 200),
      Raster.polygonEdges #[⟨300,77⟩,⟨5000,900⟩,⟨700,5000⟩],.nonzero⟩ s).1
    start != 0 && [a,b,c,d,e].all (· == start)

/-- A second owner of the destination keeps its bytes. -/
@[noinline] private def aliased (s : Surface) (b : ByteArray) (img : Image) (seed : Nat) : Bool :=
  let x := SolidRow.rowsIn s s.bounds ⟨0,0,s.w,40,b,1,s.w⟩ (.ofRgb 1 2 3)
  let y := Layers.layerRows s s.bounds 0 0 img 100
  x.bytes != s.bytes && y.bytes != s.bytes && s.bytes == noise (4*s.w*s.h) seed

/-- Differential, literal and in-place checks. A failure prints its seed. -/
def suite : Suite where
  name := "graphics.spansRowReuse"
  run := do
    let a ← check "colour through a window of a dirty buffer" cases sameCover (trials := 150)
    let b ← check "layer rows against the reference" cases sameLayer (trials := 200)
    let c ← check "prepared layers under any clip" cases sameComposite (trials := 200)
    let d ← check "solid shapes in bands" cases sameBands (trials := 60)
    let e ← check "solid shapes through one dirty scratch" cases sameScratch (trials := 80)
    let f ← expect "literal bytes" literal
    let exe ← IO.appPath
    let w := 200 + exe.toString.length
    -- The seeds differ between the two tests: equal calls would be shared and force a copy.
    let g ← expect "destination in place" (inPlace (raw w 40 19) (noise 20000 16) (raw 90 30 17))
    let h ← expect "aliased destination unchanged"
      (aliased (raw w 40 15) (noise 20000 26) (raw 90 30 27) 15)
    return a+b+c+d+e+f+g+h

end Tests.Graphics.SpansRowReuse
