import LeanGtk.Tree.Fast.PixelBuffer
import Tests.Kit.Suite

/-! # Byte and error comparisons for fused pixel conversion (Plan.md §4 P-1, §8.4) -/

namespace Tests.Tree.FastPixelBuffer
open LeanGtk

private def sameImage (src : PixelBuffer) : Bool :=
  match PixelBuffer.Fast.decode src, src.decode with
  | .ok actual, .ok expected =>
    actual.w == expected.w && actual.h == expected.h && actual.bytes == expected.bytes
  | _, _ => false

private def sameError (src : PixelBuffer) (lim : Limits := .default) : Bool :=
  match PixelBuffer.Fast.decode src lim, src.decode lim with
  | .error actual, .error expected => actual == expected
  | _, _ => false

private def packed : Bool := Id.run do
  let rgb := Buf.build (3*7*9) fun i => (i*37).toUInt8
  let rgba := Buf.build (4*256) fun i =>
    if i % 4 == 3 then (i / 4).toUInt8 else (i*59+127).toUInt8
  let .ok first := PixelBuffer.Fast.decode (.rgb24 ⟨#[1,2,3]⟩ 1 1) | return false
  let .ok second := PixelBuffer.Fast.decode (.rgba ⟨#[255,128,0,128]⟩ 1 1) | return false
  return first.bytes == ⟨#[1,2,3,255]⟩ && second.bytes == ⟨#[128,64,0,128]⟩ &&
    sameImage (.rgb24 rgb 7 9) && sameImage (.rgba rgba 16 16)

private def table (n : Nat) : Array Rgba :=
  Array.ofFn fun i : Fin n =>
    .ofStraight ⟨i.val.toUInt8, (255-i.val).toUInt8, 91, (i.val*31).toUInt8⟩

private def indexed : Bool :=
  let frame := Buf.build (256*240) fun i => (i % 64).toUInt8
  sameImage (.indexed frame (table 64) 256 240) &&
    sameImage (.indexed (Buf.build 256 Nat.toUInt8) (table 256) 16 16) &&
    sameImage (.indexed ⟨#[0]⟩ (table 1) 1 1)

private def errors : Bool :=
  let src := PixelBuffer.indexed ⟨#[255]⟩ #[] 2 1
  sameError src {Limits.default with imageSide := 1, side := 1} &&
    sameError src {Limits.default with side := 1} && sameError src &&
    sameError (.rgb24 .empty 0 1) && sameError (.rgba .empty 1 0) &&
    sameError (.rgba ⟨#[1,2,3]⟩ 1 1) && sameError (.rgb24 ⟨#[1,2,3,4]⟩ 1 1) &&
    sameError (.indexed ⟨#[0]⟩ #[] 1 1) &&
    sameError (.indexed ⟨#[255]⟩ (table 257) 1 1) &&
    [#[64,0,0,0], #[0,255,0,0], #[0,0,0,64]].all (fun bytes =>
      sameError (.indexed ⟨bytes⟩ (table 64) 2 2))

/-- Compare all alpha bytes, full indexed frames and failure precedence. -/
def suite : Suite where
  name := "tree.fastPixelBuffer"
  run := do
    let mut n ← expect "RGB24 row boundaries and all straight alpha values" packed
    n := n + (← expect "256×240 indexed frame and palette endpoints" indexed)
    n := n + (← expect "limits, length, palette and early or late index errors" errors)
    return n

end Tests.Tree.FastPixelBuffer
