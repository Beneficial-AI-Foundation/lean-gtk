import LeanGtk.Graphics.Fast.Transfer
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Packed server upload checks (Plan.md §4.3 R-10, §8.4 P-1) -/

namespace Tests.Graphics.PackedTransfer
open LeanGtk Tests.Kit

section
attribute [local csimp] Transfer.rectBytes_eq_fast

private def upload (fmt : PixelFormat) (s : Surface) (r : IRect) : ByteArray :=
  Surface.rectBytes fmt s r
end

private def clipped : Bool := Id.run do
  let some s := Surface.ofBytes? 2 2
    ⟨#[1,2,3,255,200,12,43,17,255,0,1,0,91,78,42,0]⟩ | return false
  let r : IRect := ⟨1,-3,8,9⟩
  return upload .bgrx s r == (⟨#[43,12,200,255,42,78,91,255]⟩ : ByteArray) &&
    upload .bgra s r == (⟨#[43,12,200,17,42,78,91,0]⟩ : ByteArray)

private def compareAll (w h seed : Nat) : Bool :=
  let b := Buf.build (4*w*h) fun i => (seed + i*73 + i/7).toUInt8
  let s : Surface := ⟨w,h,b,(Buf.build_spec _ _).1⟩
  let rects : List IRect := [⟨0,0,w,h⟩, ⟨2,1,w,h⟩, ⟨-1,-1,4,7⟩, ⟨2,3,1,1⟩,
    ⟨0,0,0,2⟩, ⟨1,1,2,1⟩, ⟨w,h,w+2,h+3⟩, ⟨1,0,2,h⟩]
  PixelFormat.all.all fun fmt => rects.all fun r =>
    upload fmt s r == Surface.rectBytes fmt s r

/-- Compare compiled uploads against literal server bytes and the reference encoder. -/
def suite : Suite where
  name := "graphics.packedTransfer"
  run := do
    let a ← expect "clipped BGRX padding and BGRA raw channels" clipped
    let b ← expect "empty dimensions and long rows"
      (compareAll 0 4 19 && compareAll 3 0 41 && compareAll 8193 2 211)
    let c ← check "all formats on raw surfaces with full, clipped and empty damage"
      (Gen.pair (Gen.nat 48) (Gen.pair (Gen.nat 11) (Gen.nat 255)))
      (fun (w,h,seed) => compareAll w h seed) (trials := 128)
    return a+b+c

end Tests.Graphics.PackedTransfer
