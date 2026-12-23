import LeanGtk.Graphics.Fast.Scratch
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-! # Small arrays in the filler, differential checks (Plan.md §4.3 R-7, §8.4 P-1)

The references are `Raster.crossings`, `Raster.sortEdges` and `Raster.rowLoop`.
No `@[csimp]` replaces them, so both sides are different code. Widths lie on
both sides of `Sparse.denseWidth` and array sizes on both sides of
`SmallSort.insertionMax`.
-/

namespace Tests.Graphics.FillSmall
open LeanGtk LeanGtk.Raster Tests.Kit

/-- A mask to draw: width and height in pixels, sample count and edges `(x0,y0,x1,y1,wind)`. -/
structure Case where
  /-- Clip width. -/
  w : Nat
  /-- Clip height. -/
  h : Nat
  /-- Requested sample lines, also outside `1 … 16`. -/
  samples : Nat
  /-- Edge coordinates and windings. -/
  edges : List (Int × Int × Int × Int × Int)
  deriving Repr

instance : ToString Case := ⟨fun c => toString (repr c)⟩

private def edgesOf (c : Case) : Array Edge :=
  (c.edges.map fun (a,b,x,y,n) => (⟨a,b,x,y,n⟩ : Edge)).toArray

/-- Independent edges, not closed outlines. The x coordinates come from a coarse grid in half of
the cases, which gives equal crossings, and the short ones leave empty rows. -/
private def genCase (widths : List Nat) : Gen Case := do
  let w ← Gen.natRange 0 (widths.length-1)
  let w := widths.getD w 1
  let h ← Gen.natRange 0 9
  let samples ← Gen.oneOf (Gen.natRange 0 18) [pure 4, pure 1, pure 16]
  let coarse ← Gen.bool
  let n ← Gen.oneOf (Gen.natRange 0 6) [Gen.natRange 0 40, Gen.natRange 50 90]
  let edge : Gen (Int × Int × Int × Int × Int) := do
    let x : Gen Int := if coarse then do
        let k ← Gen.intRange (-1) 4
        return k * (w * 64)
      else Gen.intRange (-600) (w*256+600)
    let a ← x
    let b ← x
    let vertical ← Gen.bool
    let y ← Gen.intRange (-300) (h*256+200)
    let len ← Gen.oneOf (Gen.intRange 1 300) [Gen.intRange 1 2600]
    let wind ← Gen.oneOf (Gen.intRange (-1) 1) [Gen.intRange (-3) 3]
    return (a,y,if vertical then a else b,y+len,wind)
  let es ← Gen.vector n edge
  return ⟨w,h,samples,es⟩

private def byKey (xs : List Int) : Bool :=
  let tagged := (xs.zip (List.range xs.length)).toArray
  SmallSort.sortBy (·.1) tagged == tagged.mergeSort (fun a b => a.1 ≤ b.1)

private def lines (c : Case) : Bool :=
  let es := edgesOf c
  let sorted (a b : Array Edge) := a == b
  sorted (SmallSort.sortEdges es) (Raster.sortEdges es) &&
    (List.range (4*c.h)).all fun j =>
      let y : Int := j*64+32
      SmallSort.crossings es y == Raster.crossings es y

private def reference (rule : FillRule) (c : Case) : ByteArray :=
  (rowLoop rule (Raster.sortEdges (edgesOf c)) c.samples c.w 0 c.h 0 {}).out

private def dense (c : Case) : Bool :=
  [FillRule.nonzero, .evenOdd].all fun rule =>
    Dense.coverage rule (Raster.sortEdges (edgesOf c)) c.samples c.w 0 c.h 0 == reference rule c

private def sparse (c : Case) : Bool :=
  [FillRule.nonzero, .evenOdd].all fun rule =>
    Sparse.sparseCoverage rule (Raster.sortEdges (edgesOf c)) c.samples c.w 0 c.h 0 ==
      reference rule c

private def masks (c : Case) : Bool :=
  let es := edgesOf c
  let clip : IRect := ⟨0,0,c.w,c.h⟩
  let cfg : Config := { vSamples := c.samples }
  [FillRule.nonzero, .evenOdd].all fun rule =>
    let a := Sparse.fill es rule clip cfg
    let b := Raster.fill es rule clip cfg
    let s := RasterScratch.coverage cfg ⟨⟨#[9,8,7,6,5]⟩⟩ (Raster.sortEdges es) rule
      (maskRect (Raster.sortEdges es) clip)
    a.bounds == b.bounds && a.data == b.data && s.extract 0 b.data.size == b.data

private def around : List Nat :=
  let t := Sparse.denseWidth
  [0,1,2,3,7,t-1,t,t+1,t+40]

/-- Sorts, dense and sparse rows and whole masks against their references. -/
def suite : Suite where
  name := "graphics.fillSmall"
  run := do
    let m := SmallSort.insertionMax
    let mut fails := 0
    for n in [0,1,2,3,4,m-1,m,m+1,3*m] do
      fails := fails + (← checkWith s!"stable sort of {n} entries with many ties"
        (Gen.vector n (Gen.intRange (-3) 4)) (fun _ => []) byKey (trials := 60))
    fails := fails + (← checkWith "crossings and edge order, ties included"
      (genCase around) (fun _ => []) lines (trials := 150))
    fails := fails + (← checkWith "dense rows of any width"
      (genCase (around ++ [15,16,17,300])) (fun _ => []) dense (trials := 300))
    fails := fails + (← checkWith "sparse rows of any width"
      (genCase (around ++ [15,16,17,300,1100])) (fun _ => []) sparse (trials := 300))
    fails := fails + (← checkWith "whole masks around the width threshold"
      (genCase around) (fun _ => []) masks (trials := 300))
    return fails

end Tests.Graphics.FillSmall
