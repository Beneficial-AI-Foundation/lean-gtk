import LeanGtk.Graphics.Fast.Transfer
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # In-place conversion to server pixel formats (Plan.md §4.3 R-10, §4.12 P-1, §8.4)

`@[csimp]` replaces `PixelFormat.toServerRow` in this module too, so the slow side of every
comparison is a renamed copy of the reference, tied to it by `rfl`.
-/

namespace Tests.Graphics.PixelFormat
open LeanGtk Tests.Kit

private def slowRow (fmt : LeanGtk.PixelFormat) (row : ByteArray) : ByteArray :=
  Buf.build row.size fun j => fmt.encode (fun c => Buf.rd row (j - j % 4 + c)) (j % 4)

private def slowRect (fmt : LeanGtk.PixelFormat) (s : Surface) (r : IRect) : ByteArray :=
  let x0 := Surface.clipLo r.x0 s.w
  let y0 := Surface.clipLo r.y0 s.h
  let bw := Surface.clipHi r.x0 r.x1 s.w - x0
  let bh := Surface.clipHi r.y0 r.y1 s.h - y0
  Buf.buildRows bh (4 * bw) fun j i =>
    fmt.encode (fun c => Buf.rd s.bytes (Surface.off s.w (x0 + i / 4) (y0 + j) + c)) (i % 4)

private def slowAppend (fmt : LeanGtk.PixelFormat) (src : ByteArray) (base n : Nat)
    (dst : ByteArray) : ByteArray :=
  Fold.range 0 (4*n) dst fun out i =>
    out.push (fmt.encode (fun c => Buf.rd src (base + 4*(i/4) + c)) (i%4))

example : @slowRow = @PixelFormat.toServerRow := rfl
example : @slowRect = @Surface.rectBytes := rfl

/-- `n` pseudo-random bytes. -/
private def noise (n seed : Nat) : ByteArray :=
  (Fold.range 0 n (ByteArray.emptyWithCapacity n,Rng.ofSeed seed) fun (b,r) _ =>
    let (x,r) := r.next
    (b.push x.toUInt8,r)).1

private def surface (w h seed : Nat) : Surface :=
  let b := noise (4*w*h) seed
  if ok : b.size = 4*w*h then ⟨w,h,b,ok⟩ else ⟨0,0,{},rfl⟩

private def sameRect : (Nat × Nat × Nat) × (Int × Int) × (Int × Int) → Bool
  | ((w,h,seed),(x0,y0),(x1,y1)) =>
    let s := surface w h seed
    let rects : List IRect := [⟨x0,y0,x1,y1⟩,⟨min x0 x1,min y0 y1,max x0 x1,max y0 y1⟩,s.bounds]
    PixelFormat.all.all fun fmt => rects.all fun r =>
      Transfer.rectBytes fmt s r == slowRect fmt s r

private def sameRow : Nat × Nat → Bool
  | (n,seed) =>
    let b := noise n seed
    PixelFormat.all.all fun fmt => PixelFormat.Fast.toServerRow fmt b == slowRow fmt b

private def sameAppend : (Nat × Nat) × (Nat × Nat) × Nat → Bool
  | ((size,base),(n,old),seed) =>
    let src := noise size seed
    let dst := noise old (seed+1)
    PixelFormat.all.all fun fmt =>
      PixelFormat.Fast.appendRow fmt src base n dst == slowAppend fmt src base n dst

-- Every byte distinct, so a wrong order cannot pass.
private def literal : Bool :=
  let row : ByteArray := ⟨#[1,2,3,4,250,6,7,0]⟩
  let expected : List (LeanGtk.PixelFormat × ByteArray) := [
    (.rgba,⟨#[1,2,3,4,250,6,7,0]⟩),(.bgra,⟨#[3,2,1,4,7,6,250,0]⟩),
    (.bgrx,⟨#[3,2,1,255,7,6,250,255]⟩),(.argb,⟨#[4,1,2,3,0,250,6,7]⟩),
    (.xrgb,⟨#[255,1,2,3,255,250,6,7]⟩)]
  expected.all fun (fmt,bytes) => PixelFormat.Fast.toServerRow fmt row == bytes &&
    Transfer.rectBytes fmt ⟨2,1,⟨#[1,2,3,4,250,6,7,0]⟩,rfl⟩ ⟨0,0,2,1⟩ == bytes

private unsafe def addressImpl (b : @& ByteArray) : USize := ptrAddrUnsafe b

/-- Address of a buffer in the compiled test. The logical value is irrelevant. -/
@[implemented_by addressImpl, noinline] private def address (_ : @& ByteArray) : USize := 0

@[noinline] private def appendTwice (fmt : LeanGtk.PixelFormat) (src : ByteArray) (n : Nat) :
    Bool :=
  let out := ByteArray.emptyWithCapacity (8*n)
  let start := address out
  let out := PixelFormat.Fast.appendRow fmt src 0 n out
  let middle := address out
  let out := PixelFormat.Fast.appendRow fmt src 0 n out
  middle == start && address out == start && out == slowAppend fmt (src ++ src) 0 (2*n) {}

/-- An alias of the output must force a copy and keep its own bytes. -/
@[noinline] private def aliased (fmt : LeanGtk.PixelFormat) (src : ByteArray) (n : Nat) : Bool :=
  let old := PixelFormat.Fast.appendRow fmt src 0 n (ByteArray.emptyWithCapacity (8*n))
  let out := PixelFormat.Fast.appendRow fmt src 0 n old
  address out != address old && old == slowAppend fmt src 0 n {} && out.size == 8*n

/-- The output buffer keeps its address through every write, and the source keeps its bytes. -/
private def inPlace (n seed : Nat) : Bool :=
  let src := noise (4*n) seed
  let kept := PixelFormat.all.all fun fmt => appendTwice fmt src n && aliased fmt src n
  let s := surface n 3 seed
  let sent := PixelFormat.all.all fun fmt =>
    Transfer.rectBytes fmt s s.bounds == slowRect fmt s s.bounds &&
      PixelFormat.Fast.toServerRow fmt s.bytes == slowRow fmt s.bytes
  kept && sent && src == noise (4*n) seed && s.bytes == noise (12*n) seed

/-- Rows of 0 to 70 pixels from nine starts, appended to 0 to 5 older bytes. The source and the
older bytes have a second owner and must keep their bytes. -/
private def everyLength (seed : Nat) : Bool :=
  let src := noise 300 seed
  let same := (List.range 71).all fun n => (List.range 9).all fun base => (List.range 6).all fun k =>
    let old := noise k (seed+k)
    PixelFormat.all.all fun fmt =>
      PixelFormat.Fast.appendRow fmt src base n old == slowAppend fmt src base n old &&
        old == noise k (seed+k)
  same && src == noise 300 seed

/-- Rectangles of every width from 0 to 70 with a left edge before, at and after the surface's,
and some of its rows. The surface is shared and must not change. -/
private def everyWidth (seed : Nat) : Bool :=
  let s := surface 70 4 seed
  let same := (List.range 71).all fun w : Nat => [-3,0,1,2,5].all fun x : Int =>
    [(0,4),(1,3),(2,3),(-1,1),(3,9),(2,2)].all fun (y0,y1) => PixelFormat.all.all fun fmt =>
      Transfer.rectBytes fmt s ⟨x,y0,x+w,y1⟩ == slowRect fmt s ⟨x,y0,x+w,y1⟩
  same && s.bytes == noise (4*70*4) seed

/-- A row appended to the very buffer that it is read from. -/
private def ontoItself (seed : Nat) : Bool :=
  (List.range 71).all fun n => PixelFormat.all.all fun fmt =>
    let b := noise (4*n) seed
    PixelFormat.Fast.appendRow fmt b 0 n b == slowAppend fmt b 0 n b && b == noise (4*n) seed

/-- Differential, literal and in-place checks. A failure prints its seed. -/
def suite : Suite where
  name := "graphics.pixelFormat"
  run := do
    let coordinate := Gen.pair (Gen.intRange (-6) 40) (Gen.intRange (-6) 16)
    let a ← check "random surfaces and rectangles, all formats"
      (Gen.pair (Gen.pair (Gen.nat 34) (Gen.pair (Gen.nat 10) (Gen.nat 100000)))
        (Gen.pair coordinate coordinate)) sameRect (trials := 400)
    let b ← check "whole buffers of any length, all formats"
      (Gen.pair (Gen.nat 9000) (Gen.nat 100000)) sameRow (trials := 60)
    let c ← check "runs at any start, also past the end of the source"
      (Gen.pair (Gen.pair (Gen.nat 200) (Gen.nat 60))
        (Gen.pair (Gen.pair (Gen.nat 45) (Gen.nat 9)) (Gen.nat 100000))) sameAppend (trials := 400)
    let d ← expect "literal bytes in every format" literal
    let e ← expect "around the block size" <|
      [0,1,4,4092,4095,4096,4097,4100,8188,8192,8196,12288].all fun n => sameRow (n,n+5)
    let exe ← IO.appPath
    let f ← expect "output in place, aliases and source unchanged"
      (inPlace (4000 + exe.toString.length) 17)
    let g ← expect "rows of 0 to 70 pixels at every offset, source shared" (everyLength 2614)
    let h ← expect "rectangles of 0 to 70 pixels, some rows, surface shared" (everyWidth 2615)
    let i ← expect "a row appended to its own source" (ontoItself 2616)
    return a+b+c+d+e+f+g+h+i

end Tests.Graphics.PixelFormat
