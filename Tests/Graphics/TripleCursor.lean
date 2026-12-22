import LeanGtk.Graphics.Fast.TripleCursor
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Compiled 3× cursor checks (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace Tests.Graphics.TripleCursor
open LeanGtk Tests.Kit

private def same (img : Image) (y : Nat) : Bool :=
  let fast := Image.Fast.TripleCursor.row img y
  fast.size == (if y < img.h then 12*img.w else 0) && fast == Image.Fast.Triple.row img y

-- Exact values exercise both sides of the opaque shortcut and the row boundary.
private def mixed : Bool := Id.run do
  let some img := Surface.ofBytes? 2 2
    ⟨#[1,2,3,255,200,12,43,17,255,0,1,0,255,254,253,255]⟩ | return false
  let first : ByteArray := ⟨#[1,2,3,255,1,2,3,255,1,2,3,255,17,12,17,17,17,12,17,17,17,12,17,17]⟩
  let last : ByteArray :=
    ⟨#[0,0,0,0,0,0,0,0,0,0,0,0,255,254,253,255,255,254,253,255,255,254,253,255]⟩
  return Image.Fast.TripleCursor.row img 0 == first && Image.Fast.TripleCursor.row img 1 == last &&
    same img 0 && same img 1 && same img 2 && same img USize.size

private def varied (w h seed : Nat) : Bool :=
  let b := Buf.build (4*w*h) fun i => (seed + i*73 + i/7).toUInt8
  let img : Image := ⟨w,h,b,(Buf.build_spec _ _).1⟩
  Fold.range 0 (h+1) true fun ok y => ok && same img y

private def console (seed : Nat) : Bool :=
  let img := Image.ofFn 256 240 fun x y =>
    .ofRgb (x+seed).toUInt8 y.toUInt8 (x+7*y).toUInt8
  Fold.range 0 240 true fun ok y => ok && same img y

/-- Compare every source row through the reference and checked cursor. -/
def suite : Suite where
  name := "graphics.tripleCursor"
  run := do
    let a ← expect "opaque, translucent and transparent bytes across two rows" mixed
    let b ← expect "empty sides and single-column rows"
      (varied 0 7 91 && varied 9 0 14 && varied 1 13 3)
    let c ← check "arbitrary raw bytes at all row offsets"
      (Gen.pair (Gen.nat 48) (Gen.pair (Gen.nat 11) (Gen.nat 255)))
      (fun (w,h,seed) => varied w h seed) (trials := 128)
    let d ← expect "256 by 240 opaque frame" (console 7)
    return a+b+c+d

end Tests.Graphics.TripleCursor
