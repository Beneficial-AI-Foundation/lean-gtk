import LeanGtk.Graphics.Fast.Tiles
import LeanGtk.Graphics.Fast.Scroll
import Tests.Kit.Suite

/-! # Clipped pixel tiles, scroll capture and replacement (Plan.md §8.4 P-2, P-3) -/

namespace Tests.Graphics.Tiles
open LeanGtk LeanGtk.Tiles

private def source := Image.ofFn 5 3 fun x y => Rgba.ofRgb x.toUInt8 y.toUInt8 255

private theorem premul : source.Premul := Image.ofFn_premul _ _ _

private def corner : Bool := Id.run do
  let some e := capture source premul 2 (by decide) (2,1) | return false
  let c := (Cache.empty _ _ 1).insert e
  return e.image.w == 1 && e.image.h == 1 && c.read 4 2 == some (source.get 4 2) &&
    (c.read 5 2).isNone && (c.read 4 3).isNone && (c.read (-1) 1).isNone &&
    (capture source premul 2 (by decide) (3,1)).isNone

private def replace : Bool := Id.run do
  let some a := capture source premul 2 (by decide) (0,0) | return false
  let some b := capture source premul 2 (by decide) (1,0) | return false
  let some d := capture source premul 2 (by decide) (2,0) | return false
  let c := (((Cache.empty _ _ 2).insert a).insert b).insert a
  let next := c.insert d
  let kept := next.retain source.get (fun k => k == a.key) (fun _ _ _ _ _ => rfl)
  return (c.read 2 0).isSome && (next.read 2 0).isNone &&
    next.read 4 1 == some (source.get 4 1) && kept.read 1 1 == some (source.get 1 1) &&
    (kept.read 4 1).isNone && ((Cache.empty _ _ 0).insert a).entries.isEmpty

private def scrolled : Bool := Id.run do
  let paint := Scroll.reference (.container [])
  let out := Scroll.raster paint Rgba.transparent source premul 1
  have hp : out.Premul := by
    simp only [out, Scroll.raster, Scroll.Painter.correct, FastSolid.fillRect_eq]
    exact render_premul _ _ (Surface.fillRect_premul (Scroll.shift_premul premul _) _ _)
  let some tile := capture out hp 2 (by decide) (1,0) | return false
  let c := (Cache.empty _ _ 1).insert tile
  return c.read 3 0 == some Rgba.transparent && c.read 3 1 == some (source.get 3 0)

/-- Edge clipping, capacity, retention and capture across the scroll seam. -/
def suite : Suite where
  name := "graphics.tiles"
  run := do
    let a ← expect "clipped bottom-right tile and invalid coordinates" corner
    let b ← expect "replacement refreshes order and retention drops changed keys" replace
    let d ← expect "tile spans new and reused rows after scrolling" scrolled
    return a + b + d

end Tests.Graphics.Tiles
