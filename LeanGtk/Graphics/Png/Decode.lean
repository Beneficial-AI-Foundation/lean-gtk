import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Graphics.Png.Pixels
import LeanGtk.Graphics.Inflate

/-!
# Bounded PNG decoding (Plan.md §3.4, §3.5, §3.7, §4.1 S-7, §9)

Validate framing and metadata before calculating the exact inflation budget, including
Adam7 pass geometry. Inflate only the first zlib stream in the concatenated IDAT payloads,
checking its Adler-32. Bytes after that trailer within IDAT are ignored, as permitted for
PNG decoders. Extra *inflated* bytes and bytes after IEND are errors.

Colour is interpreted in the toolkit's encoded space. Ancillary colour profiles and
animation frames are ignored. The result is the default image in premultiplied RGBA8.
-/

namespace LeanGtk.Png

/-- Translate validated PNG metadata into the scanline decoder's format. -/
def Chunks.format (c : Chunks) : Pixels.Format :=
  { width := c.w, height := c.h, colorType := c.colorType, bitDepth := c.depth,
    interlaced := c.interlace == 1, palette := c.palette, transparency := c.transparency }

/-- Decode a PNG into a premultiplied surface. Check both image and surface side limits
before inflation and never allocate the entire claimed output size on the header alone. -/
def decode (lim : Limits) (input : ByteArray) : Result Surface := do
  let c ← parseChunks lim input
  let f := c.format
  let n ← Pixels.expectedSize lim f
  let raw ← Inflate.zlibDecode .imageSide n c.idat
  Pixels.decode lim f raw

/-- Isolate the scanline stage after successful framing and bounded decompression. -/
theorem decode_of_parse {lim : Limits} {input raw : ByteArray} {c : Chunks} {n : Nat}
    (hp : parseChunks lim input = .ok c)
    (hn : Pixels.expectedSize lim c.format = .ok n)
    (hz : Inflate.zlibDecode .imageSide n c.idat = .ok raw) :
    decode lim input = Pixels.decode lim c.format raw := by
  simp only [decode, hp, hn, hz, Bind.bind, Except.bind]

/-- For stored compression and validated metadata the pipeline reduces to
decoding the original scanlines, for arbitrary numbers of DEFLATE blocks. -/
theorem decode_stored_of_parse {lim : Limits} {input raw : ByteArray} {c : Chunks}
    (hp : parseChunks lim input = .ok c)
    (hz : c.idat = Deflate.zlibStored raw)
    (hn : Pixels.expectedSize lim c.format = .ok raw.size) :
    decode lim input = Pixels.decode lim c.format raw := by
  apply decode_of_parse hp hn
  rw [hz]
  exact Inflate.zlibDecode_zlibStored _ _ _ (Nat.le_refl _)

end LeanGtk.Png
