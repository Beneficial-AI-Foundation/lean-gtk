import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.Deflate

/-!
# PNG encoder, RGBA8 (Plan.md §3.4, §9: golden images, PNG against an independent decoder)

Encodes a `Surface` as a PNG file (PNG specification, ISO/IEC 15948): colour type 6 (RGBA),
bit depth 8, no interlace. It is what `lgtk-snap` (task 1.11) writes for golden images, so
the output is **deterministic**: it depends on the pixels and the chosen `Compression` only.

## The file

`signature ++ IHDR ++ IDAT … ++ IEND`, nothing else: no `tIME` (no timestamps), no `gAMA`,
`sRGB`, `pHYs` or text chunks.

* `IHDR`: width, height (big-endian), bit depth 8, colour type 6, compression 0, filter 0,
  interlace 0.
* Image data: every scanline is filter type 0 (None) followed by the row's pixels as straight
  (non-premultiplied) `R, G, B, A` (`scanlines`). The zlib stream of all scanlines
  (`Deflate.zlibFixed` by default, `Deflate.zlibStored` on request) is cut into `IDAT` chunks
  of at most `idatMax = 2²⁰` bytes.
* Every chunk carries the CRC-32 of its type and data (`Checksum.crc32`).

## Pixels: premultiplied to straight alpha

Surfaces hold premultiplied colour; PNG stores straight alpha. Each pixel is read as
`Surface.get` reads it (colour channels clamped to alpha) and divided back with
`Rgba.toStraight` (round half up; transparent pixels become `0, 0, 0, 0`): `straight_eq`
proves the bytes written are those of `Rgba.toStraight (s.get x y)`. For opaque pixels this is
the identity (`Rgba.unpremulChan_opaque`), which is also the fast path (no division). A
premultiplied colour with `0 < alpha < 255` does not in general survive the trip exactly:
PNG, like any straight-alpha format, cannot represent every premultiplied value.

## Guarantees

* `scanlines_spec`: size `h · (1 + 4w)`; byte 0 of each row is filter 0, byte `1 + 4x + k`
  of row `y` is channel `k` of `Rgba.toStraight (s.get x y)`.
* `chunk_size`, `idatGo_size`, `encodeWith_size`: exact sizes; with stored compression the whole
  file size is a closed formula of `w` and `h` (`encodeWith_stored_size`).
* `encode` fails (`Error.invalidArgument`) exactly when a side is `0` or at least `2³¹`,
  which PNG forbids.

The independent check is `scripts/png-check.py` (Python's `zlib`), see
`Tests/Graphics/Png.lean`. Decoding in Lean is task 2.12.
-/

namespace LeanGtk
namespace Png

open Deflate Checksum

/-- How the image data is compressed. Both are deterministic. -/
inductive Compression where
  /-- Stored DEFLATE blocks (no compression; output size is a formula of the image size). -/
  | stored
  /-- One fixed-Huffman block with greedy LZ77 (the default). -/
  | fixed
  deriving DecidableEq, Repr, Inhabited

/-! ## Chunks -/

/-- The 8-byte PNG signature. -/
def signature : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

/-- Four big-endian bytes of `v`. -/
def be32 (v : UInt32) : ByteArray := pushBE32 ByteArray.empty v

/-- `be32` has four bytes. -/
theorem be32_size (v : UInt32) : (be32 v).size = 4 := by
  simp [be32, size_pushBE32]

/-- A chunk: length (big-endian), the 4-byte type, the data, and the CRC-32 of type and
data. -/
def chunk (type data : ByteArray) : ByteArray :=
  be32 data.size.toUInt32 ++ type ++ data ++ be32 (crc32 (type ++ data))

/-- A chunk with a 4-byte type has 12 bytes besides its data. -/
theorem chunk_size (type data : ByteArray) (ht : type.size = 4) :
    (chunk type data).size = data.size + 12 := by
  simp only [chunk, ByteArray.size_append, be32_size, ht]
  omega

/-- The chunk type `IHDR`. -/
def tIHDR : ByteArray := ⟨#[73, 72, 68, 82]⟩
/-- The chunk type `IDAT`. -/
def tIDAT : ByteArray := ⟨#[73, 68, 65, 84]⟩
/-- The chunk type `IEND`. -/
def tIEND : ByteArray := ⟨#[73, 69, 78, 68]⟩

/-- The 13 data bytes of `IHDR` for a `w × h` RGBA8 image. -/
def ihdrData (w h : Nat) : ByteArray :=
  (pushBE32 (be32 w.toUInt32) h.toUInt32).push 8 |>.push 6 |>.push 0 |>.push 0 |>.push 0

/-- `IHDR` data has 13 bytes. -/
theorem ihdrData_size (w h : Nat) : (ihdrData w h).size = 13 := by
  simp [ihdrData, size_pushBE32, be32_size, ByteArray.size_push]

/-- The largest `IDAT` chunk written, `2²⁰` bytes. -/
def idatMax : Nat := 1048576

/-- `IDAT` chunks for the bytes of `z` from `start` on, at most `idatMax` each, appended to
`acc` (tail-recursive, in place). There is always at least one chunk. -/
def idatGo (z : ByteArray) (start : Nat) (acc : ByteArray) : ByteArray :=
  if z.size ≤ start + idatMax then acc ++ chunk tIDAT (z.extract start z.size)
  else idatGo z (start + idatMax) (acc ++ chunk tIDAT (z.extract start (start + idatMax)))
termination_by z.size - start
decreasing_by unfold idatMax at *; omega

/-- The number of `IDAT` chunks for `n` bytes of image data: `⌈n / idatMax⌉`, at least 1. -/
def idatCount (n : Nat) : Nat := if n = 0 then 1 else (n + (idatMax - 1)) / idatMax

/-- Size of the `IDAT` chunks: the data plus 12 bytes per chunk. -/
theorem idatGo_size (z : ByteArray) (start : Nat) (acc : ByteArray) (hs : start ≤ z.size) :
    (idatGo z start acc).size =
      acc.size + (z.size - start) + 12 * idatCount (z.size - start) := by
  rw [idatGo]
  have ht : tIDAT.size = 4 := rfl
  by_cases h : z.size ≤ start + idatMax
  · simp only [h, ↓reduceIte, ByteArray.size_append, chunk_size _ _ ht, ByteArray.size_extract]
    unfold idatCount idatMax at *
    by_cases h0 : z.size - start = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have : (z.size - start + (1048576 - 1)) / 1048576 = 1 := by omega
      omega
  · simp only [h, ↓reduceIte]
    rw [idatGo_size z (start + idatMax) _ (by unfold idatMax at *; omega)]
    simp only [ByteArray.size_append, chunk_size _ _ ht, ByteArray.size_extract]
    unfold idatCount idatMax at *
    have h1 : ¬ z.size - start = 0 := by omega
    by_cases h2 : z.size - (start + 1048576) = 0
    · omega
    · simp only [h1, h2, ↓reduceIte]
      have : (z.size - start + (1048576 - 1)) / 1048576 =
          (z.size - (start + 1048576) + (1048576 - 1)) / 1048576 + 1 := by omega
      omega
termination_by z.size - start
decreasing_by unfold idatMax at *; omega

/-! ## Scanlines -/

/-- Straight channel `k` (`0` R, `1` G, `2` B, `3` A) of pixel `(x, y)`, read from the raw
bytes: alpha as stored; a colour channel clamped to alpha (as `Surface.get`), then divided
back (`Rgba.unpremulChan`), with opaque pixels copied unchanged. -/
@[inline] def straightAt (s : Surface) (x y k : Nat) : UInt8 :=
  let o := Surface.off s.w x y
  let a := Buf.rd s.bytes (o + 3)
  if k = 3 then a
  else if a = 255 then Buf.rd s.bytes (o + k)
  else Rgba.unpremulChan (Surface.clampTo (Buf.rd s.bytes (o + k)) a) a

/-- Byte `c` of the filtered scanline `y`: `0` (filter None) at `c = 0`, then the straight
`R, G, B, A` of each pixel. -/
@[inline] def scanByte (s : Surface) (y c : Nat) : UInt8 :=
  if c = 0 then 0 else straightAt s ((c - 1) / 4) y ((c - 1) % 4)

/-- The PNG image data before compression: `h` rows of `1 + 4w` bytes. One pre-sized
buffer, filled by pushing (`Buf.buildRows`). -/
def scanlines (s : Surface) : ByteArray := Buf.buildRows s.h (1 + 4 * s.w) (scanByte s)

/-- Channel `k` of a straight colour: `0` R, `1` G, `2` B, `3` (and above) A. -/
def chanOf (c : Straight) : Nat → UInt8
  | 0 => c.r
  | 1 => c.g
  | 2 => c.b
  | _ => c.a

/-- **The bytes written are the straight colour of `Surface.get`**: for a pixel inside the
surface, `straightAt` is channel `k` of `Rgba.toStraight (s.get x y)`. -/
theorem straight_eq (s : Surface) {x y : Nat} (hx : x < s.w) (hy : y < s.h) {k : Nat}
    (hk : k < 4) : straightAt s x y k = chanOf (Rgba.toStraight (s.get x y)) k := by
  have hin : s.InB (x : Int) (y : Int) := by
    unfold Surface.InB; omega
  have hc : ∀ j, s.chanAt (x : Int) (y : Int) j = Buf.rd s.bytes (Surface.off s.w x y + j) := by
    intro j; rw [Surface.chanAt_of_inB hin]; rfl
  unfold straightAt Rgba.toStraight Surface.get
  simp only [hc]
  generalize Buf.rd s.bytes (Surface.off s.w x y + 3) = a
  by_cases ha : a = 255
  · subst ha
    have hcl : ∀ c : UInt8, Surface.clampTo c 255 = c := by
      intro c; apply Surface.clampTo_of_le; have := c.toNat_lt; simp; omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [chanOf, hcl, Rgba.unpremulChan_opaque]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [chanOf, ha]

/-- **Scanline specification**: `h · (1 + 4w)` bytes; each row starts with filter type `0`
and byte `1 + 4x + k` of row `y` is channel `k` of `Rgba.toStraight (s.get x y)`. -/
theorem scanlines_spec (s : Surface) :
    (scanlines s).size = s.h * (1 + 4 * s.w) ∧
      (∀ y, y < s.h → Buf.rd (scanlines s) (y * (1 + 4 * s.w)) = 0) ∧
      ∀ y x k, y < s.h → x < s.w → k < 4 →
        Buf.rd (scanlines s) (y * (1 + 4 * s.w) + (1 + 4 * x + k)) =
          chanOf (Rgba.toStraight (s.get x y)) k := by
  have ⟨hs, hb⟩ := Buf.buildRows_spec s.h (1 + 4 * s.w) (scanByte s)
  refine ⟨hs, fun y hy => ?_, fun y x k hy hx hk => ?_⟩
  · have := hb y 0 hy (by omega)
    simpa [scanlines, scanByte] using this
  · have := hb y (1 + 4 * x + k) hy (by omega)
    rw [scanlines, this, ← straight_eq s hx hy hk]
    unfold scanByte
    have e1 : (1 + 4 * x + k - 1) / 4 = x := by omega
    have e2 : (1 + 4 * x + k - 1) % 4 = k := by omega
    simp only [show ¬ (1 + 4 * x + k = 0) by omega, ↓reduceIte, e1, e2]

/-! ## The file -/

/-- The zlib stream of `raw` with the chosen compression. -/
def compress (mode : Compression) (raw : ByteArray) : ByteArray :=
  match mode with
  | .stored => zlibStored raw
  | .fixed => zlibFixed raw

/-- A PNG file from its size and its filtered scanlines (no checks). -/
def encodeWith (mode : Compression) (w h : Nat) (raw : ByteArray) : ByteArray :=
  let out := signature ++ chunk tIHDR (ihdrData w h)
  let out := idatGo (compress mode raw) 0 out
  out ++ chunk tIEND ByteArray.empty

/-- **Exact file size**: 8 (signature) + 25 (`IHDR`) + the zlib stream with 12 bytes per
`IDAT` chunk + 12 (`IEND`). -/
theorem encodeWith_size (mode : Compression) (w h : Nat) (raw : ByteArray) :
    (encodeWith mode w h raw).size =
      45 + (compress mode raw).size + 12 * idatCount (compress mode raw).size := by
  unfold encodeWith
  simp only [ByteArray.size_append]
  rw [idatGo_size _ 0 _ (Nat.zero_le _)]
  simp only [ByteArray.size_append, chunk_size _ _ (rfl : tIHDR.size = 4),
    chunk_size _ _ (rfl : tIEND.size = 4), ihdrData_size, Nat.sub_zero]
  have : signature.size = 8 := rfl
  have : ByteArray.empty.size = 0 := rfl
  omega

/-- **Exact file size with stored compression**, from the size `n` of the scanlines:
`45 + z + 12 · idatCount z` with `z = n + 5 · storedBlockCount n + 6`. -/
theorem encodeWith_stored_size (w h : Nat) (raw : ByteArray) :
    (encodeWith .stored w h raw).size =
      45 + (raw.size + 5 * storedBlockCount raw.size + 6) +
        12 * idatCount (raw.size + 5 * storedBlockCount raw.size + 6) := by
  rw [encodeWith_size]
  simp only [compress, zlibStored_size]

/-- A side PNG can record: between 1 and `2³¹ - 1`. -/
def sideOk (n : Nat) : Bool := 0 < n && n < 2147483648

/-- **Encode a surface as PNG** (RGBA8, straight alpha, filter None, deterministic).
Fails when a side is `0` or at least `2³¹` (PNG forbids both). -/
def encode (s : Surface) (mode : Compression := .fixed) : Except Error ByteArray :=
  if sideOk s.w && sideOk s.h then .ok (encodeWith mode s.w s.h (scanlines s))
  else .error (.invalidArgument s!"png: image size {s.w} × {s.h} (each side must be 1 … 2³¹ - 1)")

/-- `encode` succeeds exactly on surfaces PNG can record, with `encodeWith` of the
scanlines. -/
theorem encode_ok (s : Surface) (mode : Compression) (hw : sideOk s.w) (hh : sideOk s.h) :
    encode s mode = .ok (encodeWith mode s.w s.h (scanlines s)) := by
  simp [encode, hw, hh]

end Png
end LeanGtk
