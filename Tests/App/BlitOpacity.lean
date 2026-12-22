import LeanGtk.App.Fast.Blit
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Machine-word opacity cursor (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace Tests.App.BlitOpacity
open LeanGtk LeanGtk.Presentation.BlitOpacity Tests.Kit

private def source (pixels : Nat) : ByteArray :=
  Buf.build (4*pixels) fun i => if i%4 == 3 then 255 else (17*i).toUInt8

private def checkScan (b : ByteArray) (n : Nat) (expected : Bool) : Bool :=
  scanFast b n == expected && scan b n == expected

private def limits : Bool :=
  let b : ByteArray := ⟨#[0,0,0,255,255,255,255]⟩
  checkScan .empty 0 true && checkScan .empty 1 false &&
    checkScan b 0 true && checkScan b 1 true && checkScan b 2 false &&
    checkScan (b.push 254) 2 false && checkScan (b.push 255) 2 true &&
    checkScan b (USize.size/4) false && checkScan b (USize.size+1) false

private def frame (n : Nat) : Bool :=
  let b := source n
  checkScan b n true && [0,n/2,n-1].all fun i =>
    let changed := Buf.wr b (4*i+3) 254
    checkScan changed n false && checkScan changed i true

private def varied (n i asked : Nat) : Bool :=
  let b := Buf.wr (source n) i 0
  let opaquePrefix := asked ≤ n && (i%4 != 3 || i ≥ 4*asked)
  checkScan b asked opaquePrefix

/-- Compare both implementations with expected alpha positions, including
RGB edits, prefix queries, invalid ranges and complete console frames. -/
def suite : Suite where
  name := "app.blitOpacity"
  run := do
    let a ← expect "empty, truncated, trailing and unaddressable inputs" limits
    let b ← expect "256 by 240 first, middle and last alpha" (frame (256*240))
    let c ← check "opaque prefixes after single-channel mutations"
      (Gen.pair (Gen.nat 128) (Gen.pair (Gen.nat 512) (Gen.nat 129)))
      (fun (n,i,k) => varied n i k) (trials := 400)
    return a+b+c

end Tests.App.BlitOpacity
