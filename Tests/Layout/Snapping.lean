import LeanGtk.Layout.Snap
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Absolute edge snapping in nested layouts (Plan.md §4.5 L-13) -/

namespace Tests.Layout.Snapping

open LeanGtk Tests.Kit

private structure Inset where
  extent : Len

private instance : Layout Inset where
  layout k xs _ :=
    ⟨xs.map (fun _ => .unbounded), fun bs =>
      { size := ⟨k.extent,k.extent⟩
        children := bs.map fun child => ⟨⟨0.375,0.375⟩, child⟩ }⟩

private def nested : Bool := Id.run do
  let leaf := LayoutNode.leaf { natural := ⟨1,1⟩ } (some 0.5)
  let sub := LayoutNode.ofLayout (Layout.clamped.mk (Inset.mk 2)) [leaf]
  let node := LayoutNode.ofLayout (Layout.clamped.mk (Inset.mk 3)) [sub]
  let b := layout node {} .unbounded
  let d := b.snap .one
  let some a := d.locate [0] | return false
  let some z := d.locate [0,0] | return false
  return a.frame == ⟨0,0,2,2⟩ && z.frame == ⟨1,1,2,2⟩ && z.baseline == some 1 &&
    (d.locate [0,1]).isNone && !d.overflow

private def adjacent (s : Scale) (start w h : Len) : Bool := Id.run do
  let child := Box.leaf .unbounded ⟨w,h⟩
  let b : Box := {size := ⟨w+w,h⟩, children := #[⟨⟨0,0⟩,child⟩,⟨⟨w,0⟩,child⟩]}
  let d := b.snap s ⟨start,start⟩
  let some a := d.children[0]? | return false
  let some z := d.children[1]? | return false
  return a.frame.x0 == d.frame.x0 && a.frame.x1 == z.frame.x0 && z.frame.x1 == d.frame.x1 &&
    a.frame.y0 == z.frame.y0 && z.frame.y1 == d.frame.y1 && a.frame.y1 == d.frame.y1

/-- Real layout traversal, clipped overflow and adjacent edges at fractional scales. -/
def suite : Suite where
  name := "layout.snapping"
  run := do
    let mut fails := 0
    fails := fails + (← expect "fractional translations accumulate before any rounding" nested)
    let x := Box.leaf .unbounded ⟨2,2⟩
    let b : Box := {size := ⟨1,1⟩, children := #[⟨⟨-1,0⟩,x⟩], clip := true}
    let d := (b.constrain .unbounded).snap ⟨3/2,by decide +kernel⟩
    fails := fails + (← expect "clipping, overflow and signed half-pixel ties"
      (d.clip && d.overflow && d.frame == ⟨0,0,2,2⟩ &&
        (d.children.map DeviceBox.frame) == #[⟨-1,0,2,3⟩]))
    fails := fails + (← checkWith "shared edges including collapsed children"
      (do return (← Gen.intRange (-2048) 2048, ← Gen.intRange 0 256, ← Gen.intRange 0 256))
      (fun _ => []) (fun (o,w,h) =>
        adjacent ⟨5/4,by decide +kernel⟩ ⟨o⟩ ⟨w⟩ ⟨h⟩ && adjacent ⟨7/4,by decide +kernel⟩ ⟨o⟩ ⟨w⟩ ⟨h⟩) 512)
    return fails

end Tests.Layout.Snapping
