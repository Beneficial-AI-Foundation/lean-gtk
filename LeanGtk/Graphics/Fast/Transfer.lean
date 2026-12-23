import LeanGtk.Graphics.Fast.PixelFormat

/-!
# Packed server uploads (Plan.md §4.3 R-10, §4.12 P-1, §8.4)

Each clipped row is copied in bulk to the end of the preallocated output. Its channels are
then exchanged in place (`PixelFormat.Fast.appendRow`). The surface is only read.
The reference loop covers rows outside the machine address range.
-/

namespace LeanGtk.Transfer
open Surface

/-- Clip exactly once, then append whole pixels in server byte order row by row. -/
def rectBytes (fmt : PixelFormat) (s : Surface) (r : IRect) : ByteArray :=
  let x0 := clipLo r.x0 s.w
  let y0 := clipLo r.y0 s.h
  let bw := clipHi r.x0 r.x1 s.w - x0
  let bh := clipHi r.y0 r.y1 s.h - y0
  Fold.range 0 bh (ByteArray.emptyWithCapacity (bh * (4*bw))) fun dst j =>
    PixelFormat.Fast.appendRow fmt s.bytes (off s.w x0 (y0+j)) bw dst

/-- P-1 and R-10. Local compiler selector for packed uploads of arbitrary surfaces. -/
theorem rectBytes_eq_fast : Surface.rectBytes = rectBytes := by
  funext fmt s r
  simp only [rectBytes, Surface.rectBytes, Buf.buildRows, PixelFormat.Fast.appendRow_eq,
    off, ← Nat.add_assoc, Nat.mul_add]

end LeanGtk.Transfer
