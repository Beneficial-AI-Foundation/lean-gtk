import LeanGtk.Graphics.Fast.Image
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Compiled 3× scaling (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace Tests.Graphics.FastTriple
open LeanGtk Tests.Kit

private def raw (w h seed : Nat) : Image :=
  let f := fun i : Nat => (seed + i*73 + i/7).toUInt8
  ⟨w,h,Buf.build (4*w*h) f,(Buf.build_spec _ _).1⟩

private def same (side k : Nat) (img : Image) : Bool :=
  let lim := {Limits.default with side}
  match Image.Fast.scaleNearestTriple lim k img, Image.scaleNearest lim k img with
  | .ok a,.ok b => a.w == b.w && a.h == b.h && a.bytes == b.bytes
  | .error e,.error f => e == f
  | _,_ => false

private def clamp : Bool := Id.run do
  let some src := Surface.ofBytes? 1 2 ⟨#[200,3,99,7,255,0,18,0]⟩ | return false
  let .ok img := Image.Fast.scaleNearestTriple .default 3 src | return false
  let top : ByteArray := ⟨#[7,3,7,7,7,3,7,7,7,3,7,7]⟩
  let bottom : ByteArray := ⟨#[0,0,0,0,0,0,0,0,0,0,0,0]⟩
  return img.w == 3 && img.h == 6 && img.bytes == top ++ top ++ top ++ bottom ++ bottom ++ bottom

private def edges : Bool :=
  same 18 3 (raw 0 6 2) && same 18 3 (raw 6 0 3) && same 18 3 (raw 6 6 4) &&
  same 17 3 (raw 6 7 5) && same 17 3 (raw 5 6 6) && same 0 0 (raw 2 4 1) &&
  same 8 1 (raw 3 6 9) && same 12 2 (raw 3 6 9) && same 30 5 (raw 3 6 9)

/-- Compare bytes across row boundaries and exercise all size checks and fallback. -/
def suite : Suite where
  name := "graphics.fastTriple"
  run := do
    let a ← expect "clamp once and emit three copies across and down" clamp
    let b ← expect "empty sides, inclusive cap, refusal order and generic scales" edges
    let c ← check "3x raw pixels preserve reference bytes"
      (Gen.pair (Gen.nat 23) (Gen.pair (Gen.nat 15) (Gen.nat 255)))
      (fun (w,h,seed) => same 72 3 (raw w h seed)) (trials := 200)
    let d ← expect "S3 dimensions at 3x" (same 768 3 (raw 256 240 9))
    return a+b+c+d

end Tests.Graphics.FastTriple
