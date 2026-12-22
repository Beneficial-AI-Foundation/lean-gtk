import LeanGtk.Graphics.Fast.Fill
import Tests.Graphics.Fill

/-! # Sparse scanline differential checks (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace Tests.Graphics.FastFill
open LeanGtk LeanGtk.Raster Tests.Kit

private def collect (xs : Sparse.Changes) (S w : Nat) :=
  Sparse.foldRuns xs S w (#[] : Array (Nat × UInt8)) fun out len v => out.push (len,v)

private def runs : Bool :=
  let xs := Sparse.addSpan [] 10000 256 (9999*256)
  let twice := Sparse.addSpan xs 10000 256 (9999*256)
  xs.length == 2 && collect xs 1 10000 == #[(1,0),(9998,255),(1,0)] &&
    collect twice 2 10000 == #[(1,0),(9998,255),(1,0)] &&
    collect [] 8 50 == #[(50,0)] && collect [] 1 0 == #[] &&
    collect (Sparse.addSpan [] 5 128 384) 1 5 == #[(1,128),(1,128),(3,0)]

private def spans : Bool := Id.run do
  let intervals : List (Int × Int) :=
    [(2,7),(-509,5),(37,39),(37,39),(1000,0),(0,0),(255,257),(256,9000),(5000,9900)]
  let out := ByteArray.mk #[77,88,99]
  for w in [0,1,2,3,7,64] do
    let mut sparse : Sparse.Changes := []
    let mut dense := Array.replicate (w+2) (0 : Int)
    for (a,b) in intervals do
      sparse := Sparse.addSpan sparse w a b
      dense := addSpan dense w a b
      for samples in [1,3,16] do
        unless Sparse.pushRow sparse samples w out == pushRow dense samples w 0 0 out do
          return false
  return true

private def matchesMask (c : Fill.Case) : Bool :=
  let edges := Fill.edgesOf c
  let clip := Fill.clipOf c
  let cfg := Fill.cfgOf c
  [FillRule.nonzero, .evenOdd].all fun rule =>
    let a := Sparse.fill edges rule clip cfg
    let b := fill edges rule clip cfg
    a.bounds == b.bounds && a.data == b.data

/-- Long gaps, tied endpoints, output prefixes and random clipped polygons. -/
def suite : Suite where
  name := "graphics.fastFill"
  run := do
    let a ← expect "constant runs span empty and fully covered columns" runs
    let b ← expect "sparse and dense clipped spans preserve existing output" spans
    let d ← checkWith "sparse mask matches both reference winding rules"
      Fill.genCase (fun _ => []) matchesMask (trials := 200)
    return a + b + d

end Tests.Graphics.FastFill
