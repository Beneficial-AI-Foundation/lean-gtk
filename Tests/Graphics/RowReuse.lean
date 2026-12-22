import LeanGtk.Graphics.Fast.RowReuse
import LeanGtk.Graphics.Fast.Image
import Tests.Kit.Suite

/-! # Compiled 3× row reuse (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8) -/

namespace Tests.Graphics.RowReuse
open LeanGtk

private def raw : Bool := Id.run do
  let some old := Surface.ofBytes? 2 2
    ⟨#[255,3,100,6,255,16,1,0,16,8,22,21,19,0,0,255]⟩ | return false
  let some current := Surface.ofBytes? 2 2
    ⟨#[255,3,100,6,255,16,1,0,16,8,22,21,19,0,0,8]⟩ | return false
  match cert : Image.scaleNearest .default 3 old with
  | .error _ => return false
  | .ok scaled =>
    let reuse := Image.Fast.reuseRow old scaled cert current
    let first : ByteArray := ⟨#[6,3,6,6,6,3,6,6,6,3,6,6,0,0,0,0,0,0,0,0,0,0,0,0]⟩
    return reuse 0 == first && reuse 0 == scaled.row 0 && reuse 1 != scaled.row 3 &&
      reuse 1 == Image.Fast.Triple.row current 1 && reuse 2 == .empty

private def dimensions (seed : Nat) : Bool :=
  let pixel := fun x y : Nat => Rgba.ofRgb x.toUInt8 y.toUInt8 (x+y+seed).toUInt8
  let old := Image.ofFn 7 3 pixel
  match cert : Image.scaleNearest .default 3 old with
  | .error _ => false
  | .ok scaled =>
    let reuse := Image.Fast.reuseRow old scaled cert
    [(7,1),(7,5),(8,3),(2,7),(0,3),(7,0)].all fun (w,h) =>
      let img := Image.ofFn w h pixel
      [0,1,2,3,4,h,USize.size].all fun y => reuse img y == Image.Fast.Triple.row img y

private def console (seed : Nat) : Bool :=
  let old := Image.ofFn 256 240 fun x y =>
    .ofRgb (x+seed).toUInt8 (y+seed).toUInt8 (x+7*y).toUInt8
  let img := (old.set 0 0 .transparent).set 255 239 .transparent
  match h : Image.Fast.scaleNearestTriple .default 3 old with
  | .error _ => false
  | .ok scaled =>
    have cert : Image.scaleNearest .default 3 old = .ok scaled := by
      rw [← Image.Fast.scaleNearest_eq, Image.Fast.scaleNearest_eq_triple,h]
    let reuse := Image.Fast.reuseRow old scaled cert img
    Fold.range 0 240 true fun ok y =>
      ok && reuse y == Image.Fast.Triple.row img y &&
        ((reuse y == scaled.row (3*y)) == (y != 0 && y != 239))

/-- Cover exact raw bytes and alpha-only changes, new dimensions and
a mostly unchanged opaque frame with edits on its first and last rows. -/
def suite : Suite where
  name := "graphics.rowReuse"
  run := do
    let a ← expect "noncanonical RGBA match and alpha-only miss" raw
    let b ← expect "overlap, width changes, empty dimensions and invalid rows" (dimensions 5)
    let c ← expect "256 by 240 with two edited rows" (console 13)
    return a+b+c

end Tests.Graphics.RowReuse
