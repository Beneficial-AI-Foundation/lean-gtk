import LeanGtk.Text.Fast.Atlas
import Tests.Kit.Suite

/-! # Glyph atlas placement and device reads (Plan.md §4.12 P-6, §8.4) -/

namespace Tests.Text.Atlas
open LeanGtk

private def matchesMask {w h n : Nat} (a : GlyphAtlas w h n) (r : GlyphAtlas.Region)
    (m : Mask) : Bool := Id.run do
  for j in [:m.h + 2] do
    for i in [:m.w + 2] do
      let x := m.x0 + i - 1
      let y := m.y0 + j - 1
      if a.get r x y != m.get x y then return false
  return true

private def shelves : Bool := Id.run do
  let a := GlyphAtlas.empty 5 5 5
  let tall := Mask.ofFn (-3) 4 2 3 fun x y => (x + 10 * y).toNat.toUInt8
  let short := Mask.ofFn 8 (-6) 3 1 fun x _ => x.toNat.toUInt8
  let wide := Mask.ofFn 0 0 5 2 fun x y => (100 + x + 5 * y).toNat.toUInt8
  let some (r, a) := a.pack tall | return false
  let some (s, a) := a.pack short | return false
  let some (t, a) := a.pack wide | return false
  return r.x == 0 && r.y == 0 && s.x == 2 && s.y == 0 && t.x == 0 && t.y == 3 &&
    a.data.size == 25 && a.data[7]? == some 0 && (a.pack short).isNone &&
    matchesMask a r tall && matchesMask a s short && matchesMask a t wide

private def limits : Bool := Id.run do
  let a := GlyphAtlas.empty 2 2 3
  let small := Mask.ofFn 0 0 1 1 fun _ _ => 17
  let some (_, a) := a.pack small | return false
  if (a.pack (Mask.ofFn 0 0 3 1 fun _ _ => 1)).isSome ||
      (a.pack (Mask.ofFn 0 0 1 3 fun _ _ => 1)).isSome then return false
  let z := GlyphAtlas.empty 0 0 1
  let some (r, z) := z.pack Mask.empty | return false
  return matchesMask z r Mask.empty && (z.pack Mask.empty).isNone &&
    ((GlyphAtlas.empty 1 1 0).pack small).isNone

/-- Exercise shelf transitions, neighbours, device offsets, capacity and empty pages. -/
def suite : Suite where
  name := "text.atlas"
  run := do
    let n ← expect "wrap below tallest, exact edges and clipped reads" shelves
    return n + (← expect "oversize, empty page and slot limit" limits)

end Tests.Text.Atlas
