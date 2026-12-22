import LeanGtk.Graphics.Fast.Solid
import Tests.Kit.Suite

/-! # Solid row and rectangle checks (Plan.md §4.3, §8.4 P-1) -/

namespace Tests.Graphics.FastSolid
open LeanGtk

private def colours : List Rgba :=
  [.transparent, .ofRgb 250 225 187, .ofStraight ⟨25,131,208,127⟩]

private def same (a b : Surface) : Bool := a.w == b.w && a.h == b.h && a.bytes == b.bytes

private def rows : Bool := Id.run do
  for c in colours do
    for w in [0,1,2,3,4,5,7,15,16,17,128,257,3840] do
      unless FastSolid.row w c == (Image.ofFn w 1 (fun _ _ => c)).bytes do return false
  return true

private def images : Bool := Id.run do
  for c in colours do
    for (w,h) in [(0,0),(0,9),(7,0),(1,1),(3,7),(127,5),(256,11),(769,3)] do
      unless same (FastSolid.image w h c) (Image.ofFn w h (fun _ _ => c)) do return false
  return true

-- Alpha zero with nonzero RGB catches reconstruction outside the requested span.
private def raw : Surface :=
  ⟨9,6,Buf.build (4*9*6) fun i => if i%4 == 3 then 0 else (i+1).toUInt8,
    (Buf.build_spec ..).1⟩

private def rectangles : Bool := Id.run do
  for c in colours do
    for r in ([⟨-5,-5,15,15⟩,⟨-8,2,3,4⟩,⟨4,-1,8,3⟩,⟨3,1,8,5⟩,⟨8,5,9,6⟩,
        ⟨7,4,14,13⟩,⟨3,1,3,5⟩,⟨7,1,5,6⟩,⟨0,5,9,2⟩,⟨10,0,12,6⟩] : List IRect) do
      unless same (FastSolid.fillRect raw r c) (raw.fillRect r c) do return false
  return true

/-- Compare all raw bytes against the reference constructors and replacement loop. -/
def suite : Suite where
  name := "graphics.fastSolid"
  run := do
    let a ← expect "row doubling and truncated final copy" rows
    let b ← expect "constant surfaces including zero extents" images
    let d ← expect "clipped, inverted and empty fills on noncanonical input" rectangles
    return a + b + d

end Tests.Graphics.FastSolid
