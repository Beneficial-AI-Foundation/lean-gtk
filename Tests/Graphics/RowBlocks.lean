import LeanGtk.Graphics.Fast.RowBlocks
import Tests.Kit.Suite

/-! # Patching changed scanline blocks (Plan.md §4.3 R-8, §8.4 S3, R-NES-8) -/

namespace Tests.Graphics.RowBlocks
open LeanGtk

private def matchesAll (lim : Limits) (old : Image) (frames : List Image) : Bool :=
  match h : Image.Fast.scaleNearestTriple lim 3 old with
  | .error _ => false
  | .ok scaled =>
    have cert : Image.scaleNearest lim 3 old = .ok scaled := by
      rw [← Image.Fast.scaleNearest_eq,Image.Fast.scaleNearest_eq_triple,h]
    frames.all fun img =>
      match Image.Fast.scaleNearestBlocks old scaled cert img,
          Image.Fast.scaleNearestTriple lim 3 img with
      | .ok a, .ok b => a.w == b.w && a.h == b.h && a.bytes == b.bytes
      | .error a, .error b => a == b
      | _, _ => false

private def console (seed : Nat) : Bool :=
  let old := Image.ofFn 256 240 fun x y =>
    .ofRgb (x+seed).toUInt8 (y+seed).toUInt8 (x+7*y).toUInt8
  let edges := (old.set 0 0 .transparent).set 255 239 .transparent
  let mid := (edges.set 10 100 .transparent).set 30 101 .transparent
  matchesAll .default old [old,edges,mid,old]

private def raw : Bool := Id.run do
  let some old := Surface.ofBytes? 1 3
    ⟨#[250,8,4,10,120,9,5,90,6,100,0,1]⟩ | return false
  let some alpha := Surface.ofBytes? 1 3
    ⟨#[250,8,4,10,120,9,5,3,6,100,0,1]⟩ | return false
  return matchesAll .default old [alpha, Image.ofFn 1 3 (fun _ _ => .transparent)]

private def dimensions : Bool :=
  let make := fun w h => Image.ofFn w h (fun _ _ => .transparent)
  let lim := {Limits.default with side := 12}
  matchesAll lim (make 2 2) [make 2 4,make 2 1,make 1 4,make 0 0,make 5 6,make 2 5] &&
    matchesAll lim (make 0 3) [make 0 3,make 2 3] &&
    matchesAll lim (make 3 0) [make 3 0,make 0 3]

/-- Compare the whole output to fresh expansion, retaining the same old front across edits. -/
def suite : Suite where
  name := "graphics.rowBlocks"
  run := do
    let a ← expect "256×240 identical, outermost and adjacent row edits" (console 13)
    let b ← expect "alpha-only change, raw clamping and complete replacement" raw
    let c ← expect "resizes, empty sides and exact limit errors" dimensions
    return a+b+c

end Tests.Graphics.RowBlocks
