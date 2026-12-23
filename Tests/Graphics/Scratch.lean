import LeanGtk.Graphics.Fast.Scratch
import Tests.Graphics.Fill

/-!
# Raster scratch checks (Plan.md §4.3 R-7, §8.4 P-1)

Compare draws that share one dirty scratch with reference draws, which fill a
fresh mask with the dense filler. A child process then checks natively that
each draw hands its storage to the next one unshared, with a positive control.
A draw that copied its storage would still return it unshared, so the child
also compares the buffer's address before and after each draw.
-/

namespace Tests.Graphics.Scratch
open LeanGtk LeanGtk.Raster LeanGtk.RasterScratch Tests.Kit

/-- Shapes, the length and seed of the incoming bytes, and the side limit. -/
private abbrev Case := List Fill.Case × (Nat × Nat × Nat)

private def genCase : Gen Case := do
  let n ← Gen.natRange 1 8
  let shapes ← Gen.vector n Fill.genCase
  let len ← Gen.natRange 0 300
  let seed ← Gen.natRange 0 255
  let side ← Gen.natRange 0 4
  return (shapes,len,seed,side)

private def dirty (len seed : Nat) : Scratch :=
  ⟨Buf.build len fun i => (seed + 37*i).toUInt8⟩

private def paintOf (i : Nat) : Paint :=
  .solid (if i % 3 == 0 then .ofRgb 200 30 90 else
    (Rgba.ofRgb 20 180 70).modulate (60 + 40*i).toUInt8)

/-- Alternate a single rectangle with a region of two rectangles. -/
private def drawOf (c : Fill.Case) (i : Nat) : Draw :=
  let r := Fill.clipOf c
  let clip : IRegion := if i % 2 == 0 then .ofRect r else ⟨[r,⟨2,2,9,5⟩]⟩
  ⟨clip,paintOf i,Fill.edgesOf c,Fill.ruleOf c⟩

/-- Check the surface and the exact storage size after every single draw. -/
private def sequence (c : Case) : Bool := Id.run do
  let (shapes,len,seed,side) := c
  let lim := {Limits.default with side}
  let cfg := {vSamples := 1 + seed % 5}
  let start := Image.ofFn 11 9 fun x y => .ofRgb (x*20).toUInt8 (y*25).toUInt8 77
  let mut scratch := dirty len seed
  let mut fast := start
  let mut slow := start
  for (shape,i) in shapes.zipIdx do
    let d := drawOf shape i
    let wanted := max scratch.bytes.size (need d fast)
    let (s,next) := draw lim cfg scratch d fast
    fast := s
    scratch := next
    slow := drawRef cfg d slow
    unless fast.bytes == slow.bytes do return false
    unless scratch.bytes.size == (if wanted ≤ 64*side then wanted else 0) do return false
  return true

private def box (r : IRect) (paint : Paint) : Draw :=
  ⟨.ofRect r,paint,Coverage.rectEdges r false,.nonzero⟩

/-- A large draw, small ones over its stale bytes, then a draw over the limit. -/
private def sizes : Bool := Id.run do
  let lim := {Limits.default with side := 40}
  let start := Image.ofFn 60 60 fun _ _ => .ofRgb 9 8 7
  let ds := [box ⟨0,0,50,50⟩ (paintOf 0),box ⟨3,4,5,9⟩ (paintOf 1),box ⟨7,7,7,7⟩ (paintOf 0)]
  let (s,kept) := drawAll lim {} (dirty 10 1) ds start
  let last := box ⟨0,0,60,60⟩ (paintOf 2)
  let (t,dropped) := draw lim {} kept last s
  return s.bytes == (drawAllRef {} ds start).bytes && kept.bytes.size == 2500 &&
    t.bytes == (drawRef {} last s).bytes && dropped.bytes.size == 0

private unsafe def addressImpl (b : @& ByteArray) : USize := ptrAddrUnsafe b

/-- Address of a buffer in the compiled probe. The logical value is irrelevant. -/
@[implemented_by addressImpl, noinline] private def address (_ : @& ByteArray) : USize := 0

@[noinline] private def step (label : String) (scratch : Scratch) (d : Draw) (s : Surface) :
    Surface × Scratch × Bool :=
  let ⟨b⟩ := scratch
  let ⟨w,h,p,sz⟩ := s
  let atMask := address b
  let atPixels := address p
  let (t,next) := draw .default {} ⟨dbgTraceIfShared label b⟩ d
    ⟨w,h,dbgTraceIfShared "SCRATCH_BAD_SURFACE" p,sz⟩
  let same := address next.bytes == atMask && address t.bytes == atPixels
  (t,next,same)

@[noinline] private def frames (n : Nat) : Bool := Id.run do
  let mut s := Image.ofFn n n fun _ _ => .ofRgb 1 2 3
  let mut scratch : Scratch := dirty (n*n) 5
  let mut inPlace := true
  for i in [0:12] do
    let k : Int := i
    -- Fractional edges take the blending path and whole pixels the solid path.
    let d := if i % 2 == 0 then box ⟨k,k,n,n⟩ (paintOf 0) else
      {box ⟨k,0,n,k+1⟩ (paintOf i) with
        edges := polygonEdges #[⟨k*256+40,0⟩,⟨n*256,90⟩,⟨k*256+77,900⟩]}
    let (t,next,same) := step "SCRATCH_BAD_STORAGE" scratch d s
    s := t
    scratch := next
    inPlace := inPlace && same
  -- An alias held across a draw must be reported and must keep its bytes.
  let saved := scratch
  let before := Buf.rd saved.bytes 0
  let (t,next,same) := step "SCRATCH_CONTROL" scratch
    ⟨.ofRect ⟨0,0,n,n⟩,paintOf 1,polygonEdges #[⟨200,0⟩,⟨n*256,0⟩,⟨200,n*256⟩],.nonzero⟩ s
  return inPlace && !same && Buf.rd saved.bytes 0 == before && Buf.rd next.bytes 0 != before &&
    saved.bytes.size == n*n && t.bytes.size == 4*n*n

/-- Child entry point: exercise unshared handoffs and the aliased control. -/
def probe : IO UInt32 := do
  let exe ← IO.appPath
  return if frames (32 + exe.toString.length % 32) then 0 else 1

/-- Differential sequences, storage sizes and native ownership. -/
def suite : Suite where
  name := "graphics.scratch"
  run := do
    let a ← checkWith "one dirty scratch through random draws equals fresh masks"
      genCase (fun _ => []) sequence (trials := 200)
    let b ← expect "large, small, empty and oversized draws" sizes
    let exe ← IO.appPath
    let result ← IO.Process.output {cmd := exe.toString,args := #["--scratch-probe"]}
    let ok := result.exitCode == 0 && result.stderr.contains "SCRATCH_CONTROL" &&
      !result.stderr.contains "SCRATCH_BAD"
    if !ok then IO.eprintln s!"scratch child exited {result.exitCode} {result.stderr}"
    let c ← expect "scratch and surface are handed over unshared" ok
    return a + b + c

end Tests.Graphics.Scratch
