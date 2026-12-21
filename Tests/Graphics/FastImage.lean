import LeanGtk.Graphics.Fast.Image
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Compiled row replication against nearest-neighbour scaling (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace Tests.Graphics.FastImage
open LeanGtk Tests.Kit

-- Construct raw bytes directly to cover inputs whose colour exceeds alpha.
private def raw (w h seed : Nat) : Image :=
  let f := fun i : Nat => (seed + i*73 + i/7).toUInt8
  ⟨w,h,Buf.build (4*w*h) f,(Buf.build_spec _ _).1⟩

private def same (side k : Nat) (img : Image) : Bool :=
  let lim := {Limits.default with side}
  match Image.Fast.scaleNearest lim k img, Image.scaleNearest lim k img with
  | .ok a,.ok b => a.w == b.w && a.h == b.h && a.bytes == b.bytes
  | .error e,.error f => e == f
  | _,_ => false

private def clamp : Bool := Id.run do
  let some src := Surface.ofBytes? 2 1 ⟨#[200,3,99,7,255,0,18,0]⟩ | return false
  let .ok img := Image.Fast.scaleNearest .default 2 src | return false
  let row : ByteArray := ⟨#[7,3,7,7,7,3,7,7,0,0,0,0,0,0,0,0]⟩
  return img.w == 4 && img.h == 2 && img.bytes == row ++ row && same 2 1 src

private def edges : Bool :=
  same 0 0 (raw 2 4 1) && same 30 5 (raw 0 6 2) && same 30 5 (raw 6 0 3) &&
  same 30 5 (raw 6 6 4) && same 29 5 (raw 6 7 5) && same 29 5 (raw 5 6 6) &&
  same 0 1000000 (raw 1 1 7)

/-- Compare exact output bytes, including clamping, empty images and the two side checks. -/
def suite : Suite where
  name := "graphics.fastImage"
  run := do
    let a ← expect "row copies preserve alpha clamping, including 1x" clamp
    let b ← expect "zero factor, empty sides, inclusive cap and refusal order" edges
    let c ← check "integer zoom preserves every byte or the exact rejection"
      (Gen.pair (Gen.nat 11) (Gen.pair (Gen.nat 9) (Gen.pair (Gen.nat 6) (Gen.nat 255))))
      (fun (w,h,k,seed) => same (seed%64) k (raw w h seed)) (trials := 200)
    let d ← expect "256 by 240 at 3x" (same 768 3 (raw 256 240 9))
    return a+b+c+d

end Tests.Graphics.FastImage
