import LeanGtk.Graphics.Png.Decode
import LeanGtk.Graphics.Png.ParseLemmas
import LeanGtk.Graphics.Png.PixelLemmas

/-!
# PNG round trip through the public API (Plan.md §3.7, §7 phase 2, §9)

PNG requires strictly positive dimensions below 2³¹. Decoding also checks the configured
image and surface limits. A premultiplied surface is necessary for byte equality because
the encoder clamps invalid channel values. No opacity restriction or bound on the number
of IDAT chunks is required.

Stored DEFLATE has a proved zlib inverse, giving an unconditional codec theorem on this
domain. For the default fixed-Huffman mode the framing and pixel proofs apply unchanged.
The remaining obligation is inversion of the fixed bit writer, Huffman codes and LZ77
matches by the bounded zlib decoder. That obligation is tested, not proved here.
-/

namespace LeanGtk.Png

/-- For either compression mode, the public round trip follows from successful
bounded zlib inversion on this image's filtered bytes. -/
theorem decode_encode_of_zlib (lim : Limits) (s : Surface) (mode : Compression)
    (hw : sideOk s.w) (hh : sideOk s.h)
    (hi : max s.w s.h ≤ lim.imageSide) (hs : s.Bounded lim) (hp : s.Premul)
    (hz : Inflate.zlibDecode .imageSide (scanlines s).size (compress mode (scanlines s)) =
      .ok (scanlines s)) :
    (encode s mode >>= decode lim) = .ok s := by
  have h := parseChunks_encodeWith lim mode s.w s.h (scanlines s) hw hh (by omega) (by omega)
  rw [encode_ok s mode hw hh]
  change decode lim (encodeWith mode s.w s.h (scanlines s)) = _
  rw [decode_of_parse h (expectedSize_scanlines lim s hw hh hi hs) hz]
  exact decode_scanlines lim s hw hh hi hs hp

/-- Stored PNG encoding followed by decoding recovers the complete premultiplied surface
for any valid in-limit dimensions and any number of IDAT chunks or DEFLATE blocks. -/
theorem decode_encode_stored (lim : Limits) (s : Surface)
    (hw : sideOk s.w) (hh : sideOk s.h)
    (hi : max s.w s.h ≤ lim.imageSide) (hs : s.Bounded lim) (hp : s.Premul) :
    (encode s .stored >>= decode lim) = .ok s :=
  decode_encode_of_zlib lim s .stored hw hh hi hs hp
    (Inflate.zlibDecode_zlibStored _ _ _ (Nat.le_refl _))

/-- The default encoder has the same round trip conditional on a fixed-Huffman
zlib inverse for this particular scanline stream. -/
theorem decode_encode_fixed_of_zlib (lim : Limits) (s : Surface)
    (hw : sideOk s.w) (hh : sideOk s.h)
    (hi : max s.w s.h ≤ lim.imageSide) (hs : s.Bounded lim) (hp : s.Premul)
    (hz : Inflate.zlibDecode .imageSide (scanlines s).size (Deflate.zlibFixed (scanlines s)) =
      .ok (scanlines s)) :
    (encode s >>= decode lim) = .ok s :=
  decode_encode_of_zlib lim s .fixed hw hh hi hs hp hz

end LeanGtk.Png
