import LeanGtk.Graphics.Fast.Flatten
import Tests.Kit.Suite

/-! # Integer flattening checks (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace Tests.Graphics.FastFlatten
open LeanGtk LeanGtk.Raster

private def agrees (n : Nat) (p0 p1 p2 p3 : FPt) : Bool :=
  let es : Array Edge := #[⟨11, -3, 9, 4, -1⟩]
  Raster.FastFlatten.cubic n p0 p1 p2 p3 es == cubicLoop n p0 p1 p2 p3 n 1 p0 es

private def counts : Bool := Id.run do
  for n in [0, 1, 2, 3, 4, 7, 31, 128, 511, 512, 513] do
    unless agrees n ⟨-9, 121⟩ ⟨17, -127⟩ ⟨-103, 49⟩ ⟨81, -1⟩ &&
        agrees n ⟨0, 1⟩ ⟨33, 1⟩ ⟨-99, 1⟩ ⟨1, 1⟩ do return false
  return true

private def limits : Bool :=
  let a : FPt := ⟨1073741824, -1073741824⟩
  let b : FPt := ⟨-1073741824, 1073741824⟩
  let c : FPt := ⟨-1073741825, 1073741825⟩
  bezOk 512 a b a b && agrees 512 a b a b &&
    !bezOk 513 a b a b && agrees 513 a b a b &&
    !bezOk 512 a c a b && agrees 512 a c a b && agrees 1 c a b a

private def paths : Bool := Id.run do
  let q := ((Path.empty.moveTo ⟨-3, 2⟩).quadTo ⟨13, 8⟩ ⟨23, -7⟩).close
  let p := ((q.moveTo ⟨0, 5⟩).lineTo ⟨3, 4⟩).cubicTo ⟨2, 9⟩ ⟨7, -8⟩ ⟨8, 1⟩
  for t in [Aff.id, Aff.scale (-3/2) (7/3), Aff.translate 500 500] do
    let clip : IRect := ⟨-25, -25, 25, 25⟩
    unless Raster.FastFlatten.flattenPath {} clip t p == flattenPath {} clip t p do
      return false
  return true

/-- Compare explicit vertices, direct evaluation, fallback and complete path processing. -/
def suite : Suite where
  name := "Graphics.FastFlatten"
  run := do
    let mut n ← expect "negative midpoint rounds up, exact descending endpoint"
      (Raster.FastFlatten.cubic 2 ⟨-1, 2⟩ ⟨-1, 2⟩ ⟨0, 0⟩ ⟨0, 0⟩ #[] ==
        #[⟨0, 1, -1, 2, -1⟩, ⟨0, 0, 0, 1, -1⟩])
    n := n + (← expect "step counts, prefix, winding and horizontal omission" counts)
    n := n + (← expect "64-bit guard boundaries and exact fallback" limits)
    n := n + (← expect "transform, culling, elevation and subpath closure" paths)
    return n

end Tests.Graphics.FastFlatten
