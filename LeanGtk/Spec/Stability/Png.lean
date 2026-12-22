import LeanGtk.Graphics.Png.RoundTrip

/-! # Public PNG codec guarantees (Plan.md §4.1 S-7, §7 phase 2) -/

namespace LeanGtk.Spec

open Png

/-- PRIMARY SPEC
For every premultiplied surface whose dimensions are valid for PNG and within both
image and surface limits, encoding with stored compression and decoding recovers the
original surface byte for byte, including translucent pixels (S-7, phase 2). -/
def png_stored_round_trip : Prop :=
  ∀ (lim : Limits) (s : Surface), sideOk s.w → sideOk s.h →
    max s.w s.h ≤ lim.imageSide → s.Bounded lim → s.Premul →
    (encode s .stored >>= decode lim) = .ok s

/-- SECONDARY SPEC
For both encoder modes, parsing the encoded file recovers the exact compressed stream
and the RGBA8 metadata across any number of IDAT chunks, when dimensions are valid
and within the image limit (S-7, phase 2). -/
def png_framing_round_trip : Prop :=
  ∀ (lim : Limits) (mode : Compression) (w h : Nat) (raw : ByteArray),
    sideOk w → sideOk h → w ≤ lim.imageSide → h ≤ lim.imageSide →
    parseChunks lim (encodeWith mode w h raw) =
      .ok { Chunks.rgbaHeader w h with idat := compress mode raw }

/-- SECONDARY SPEC
The default PNG round trip follows if the bounded zlib decoder inverts fixed-Huffman
compression on the filtered image. This statement assumes that inverse (S-7, phase 2). -/
def png_default_of_zlib : Prop :=
  ∀ (lim : Limits) (s : Surface), sideOk s.w → sideOk s.h →
    max s.w s.h ≤ lim.imageSide → s.Bounded lim → s.Premul →
    Inflate.zlibDecode .imageSide (scanlines s).size (Deflate.zlibFixed (scanlines s)) =
      .ok (scanlines s) →
    (encode s >>= decode lim) = .ok s

end LeanGtk.Spec
