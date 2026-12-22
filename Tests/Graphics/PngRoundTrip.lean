import LeanGtk.Graphics.Png.RoundTrip
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # Large PNG round trips across IDAT boundaries (Plan.md §7 phase 2, §9) -/

namespace Tests.Graphics.PngRoundTrip

open LeanGtk LeanGtk.Png

-- A deterministic, poorly compressible image. Width 601 keeps IDAT boundaries
-- independent of row boundaries. Include all possible alpha values.
private def fixture (_ : Unit) := Image.ofFn 601 512 fun x y =>
  let bits := Tests.Kit.mix64 (601*y + x).toUInt64
  Rgba.ofStraight ⟨bits.toUInt8, (bits >>> 8).toUInt8, (bits >>> 16).toUInt8,
    (bits >>> 24).toUInt8⟩

private def check (mode : Compression) : Bool := Id.run do
  let image := fixture ()
  let .ok file := encode image mode | return false
  let .ok parsed := parseChunks .default file | return false
  if parsed.idat.size ≤ idatMax then return false
  let .ok result := decode .default file | return false
  return result.w == image.w && result.h == image.h && result.bytes == image.bytes

/-- Decode a multi-IDAT file with each mode and compare all surface bytes. -/
def suite : Suite where
  name := "graphics.pngRoundTrip"
  run := do
    let stored ← expect "stored DEFLATE across multiple IDAT chunks" (check .stored)
    let fixed ← expect "fixed Huffman across multiple IDAT chunks" (check .fixed)
    return stored + fixed

end Tests.Graphics.PngRoundTrip
