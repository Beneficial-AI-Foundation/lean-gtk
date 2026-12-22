import LeanGtk.Tree.PixelStore
import Tests.Kit.Suite

/-! # Direct palette read tests (Plan.md §4.12 P-1, §8.4, R-NES-8) -/

namespace Tests.Tree.IndexedCursor
open LeanGtk

private def table (n : Nat) : Array Rgba :=
  Array.ofFn fun i : Fin n =>
    .ofStraight ⟨i.val.toUInt8, (255-i.val).toUInt8, 151, (i.val*71+17).toUInt8⟩

private def agrees (buffer : PixelBuffer) (success : Bool) (lim : Limits := .default) : Bool :=
  match PixelBuffer.Fast.decodeCursor buffer lim, PixelBuffer.Fast.decode buffer lim with
  | .ok a, .ok b => success && a.w == b.w && a.h == b.h && a.bytes == b.bytes
  | .error a, .error b => !success && a == b
  | _, _ => false

private def endpoints : Bool := Id.run do
  for n in [1:257] do
    let palette := table n
    let hi := (n-1).toUInt8
    unless agrees (.indexed ⟨#[hi, 0, hi]⟩ palette 3 1) true do return false
    if n < 256 then
      unless agrees (.indexed ⟨#[hi, 0, n.toUInt8]⟩ palette 3 1) false do return false
  return agrees (.indexed (Buf.build 256 Nat.toUInt8) (table 256) 16 16) true

private def frames : Bool := Id.run do
  let palette := table 64
  let n := 256*240
  let src := Buf.build n fun i => ((i*37) % 64).toUInt8
  unless agrees (.indexed src palette 256 240) true do return false
  for i in [0, 255, 256, n/2, n-1] do
    unless agrees (.indexed (Buf.wr src i 64) palette 256 240) false do return false
  return true

private def errors : Bool :=
  let multi := PixelBuffer.indexed ⟨#[255]⟩ #[] 2 1
  agrees multi false {Limits.default with imageSide := 1, side := 1} &&
    agrees multi false {Limits.default with side := 1} && agrees multi false &&
    agrees (.indexed .empty #[] 0 2) false && agrees (.indexed .empty #[] 1 0) false &&
    agrees (.indexed ⟨#[0]⟩ #[] 1 1) false &&
    agrees (.indexed ⟨#[255]⟩ (table 257) 1 1) false &&
    agrees (.indexed ⟨#[0,0]⟩ (table 1) 1 1) false

private def packed : Bool :=
  agrees (.rgb24 ⟨#[255,128,19]⟩ 1 1) true && agrees (.rgba ⟨#[255,128,19,0]⟩ 1 1) true &&
    agrees (.rgb24 .empty 1 1) false && agrees (.rgba ⟨#[1,2,3]⟩ 1 1) false

/-- Compare the candidate with the current conversion on valid frames and precise errors. -/
def suite : Suite where
  name := "tree.indexedCursor"
  run := do
    let mut n ← expect "palette endpoints across all 256 legal lengths" endpoints
    n := n + (← expect "256×240 console frames and invalid row boundaries" frames)
    n := n + (← expect "dimension, limit, length and palette error precedence" errors)
    n := n + (← expect "unchanged packed input handling" packed)
    return n

end Tests.Tree.IndexedCursor
