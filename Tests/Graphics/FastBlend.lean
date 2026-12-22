import LeanGtk.Graphics.Fast.Blend
import Tests.Graphics.Composite

/-! # Packed blend lane and shortcut tests (Plan.md §4.3 R-6, §4.12 P-1, §8.4) -/

namespace Tests.Graphics.FastBlend
open LeanGtk Tests.Kit Tests.Graphics.Composite

-- Compare with Nat arithmetic directly, even when the compiler substitutes
-- the existing scalar kernel for the reference colour operation.
private def exactBytes (s d : Rgba) : Bool :=
  let p := Blend.packed s d
  let channel := fun (sc dc : UInt8) => overChan sc.toNat dc.toNat s.a.toNat
  p.r.toNat == channel s.r d.r && p.g.toNat == channel s.g d.g &&
    p.b.toNat == channel s.b d.b && p.a.toNat == channel s.a d.a &&
    Blend.over s d == p

-- Run every alpha × destination byte product in the bottom lane while
-- the opposite lane uses the complementary byte. Exercise maximal carries
-- and empty contributions with the same inputs in the reverse lane order.
private def products : Bool := Id.run do
  for a in [:256] do
    let s := mkColour a 0 0 a
    let t := mkColour 0 a a a
    for b in [:256] do
      let d := Rgba.ofRgb b.toUInt8 (255-b).toUInt8 (255-b).toUInt8
      let e := Rgba.ofRgb (255-b).toUInt8 b.toUInt8 b.toUInt8
      unless exactBytes s d && exactBytes t e do return false
  return true

private def endpoints : Bool :=
  let d := mkColour 14 112 3 127
  let s := Rgba.ofRgb 0 255 127
  Blend.over .transparent d == d && Blend.over s d == s &&
    Blend.over d .transparent == d && Blend.over .transparent .transparent == .transparent

/-- Exhaust the rounded product range and test independent random channel pairs. -/
def suite : Suite where
  name := "Graphics.FastBlend"
  run := do
    let mut n ← expect "two packed lane orders across all 256×256 products" products
    n := n + (← expect "transparent and opaque source shortcuts" endpoints)
    n := n + (← check "packed blend equals the rational definition" genRaw
      (roundedOk Blend.packed) (trials := 5000))
    n := n + (← check "packed and shortcut blend equal Nat channels" genRaw
      (fun x => let (s,d) := colours x; exactBytes s d) (trials := 5000))
    return n

end Tests.Graphics.FastBlend
