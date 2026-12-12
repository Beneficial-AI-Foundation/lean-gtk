import LeanGtk.Graphics.Surface

/-!
# Server pixel formats (Plan.md §3.2 "present", §4.3 R-10, §4.10 B-8)

A display server wants 32-bit pixels in its own byte order. `PixelFormat` names the orders
the backends meet, as the order of the four bytes **in memory**:

| Format | Bytes in memory | Where |
|---|---|---|
| `rgba` | R, G, B, A | the surface's own order; Wayland `ABGR8888`; PNG |
| `bgra` | B, G, R, A | X11 depth-32 ARGB, `LSBFirst` (LE `0xAARRGGBB`); Wayland `ARGB8888` |
| `bgrx` | B, G, R, X | X11 depth-24 TrueColor, `LSBFirst`, 32 bits per pixel; Wayland `XRGB8888` |
| `argb` | A, R, G, B | X11 depth-32, `MSBFirst` (big-endian `0xAARRGGBB`) |
| `xrgb` | X, R, G, B | X11 depth-24, `MSBFirst` |

`X` is a padding byte: it is sent as `255` and ignored when read back (the pixel is then
opaque). Colour stays premultiplied (what X11 RENDER, Wayland and Core Graphics expect).

* `toServerRow` / `fromServerRow` convert a row (or any whole number of pixels) byte by byte;
  `fromServerRow (toServerRow row) = row` when every pixel is opaque, and for every row in a
  format with alpha (`fromServerRow_toServerRow`; R-10, first half). Opacity is needed for
  the `X` formats, which drop alpha.
* `rectBytes fmt s r` is what is sent for a damaged rectangle: the rows of `r ∩ s.bounds`,
  top to bottom, each converted, and nothing else (`rectBytes_spec`; R-10, second half).

The loops are the pre-sized push loops of `Buf.build`/`Buf.buildRows`; reading a source byte
costs a shift and a mask. A faster table-free swizzle can replace them later under `@[csimp]`
(Plan.md §3.6, P-1).
-/

namespace LeanGtk

/-- A 32-bit server pixel format, named by its bytes in memory (see the module doc). -/
inductive PixelFormat where
  /-- R, G, B, A. -/
  | rgba
  /-- B, G, R, A (little-endian ARGB). -/
  | bgra
  /-- B, G, R, X (little-endian xRGB, depth 24). -/
  | bgrx
  /-- A, R, G, B (big-endian ARGB). -/
  | argb
  /-- X, R, G, B (big-endian xRGB, depth 24). -/
  | xrgb
  deriving DecidableEq, Repr, Inhabited

namespace PixelFormat

/-- Every format. -/
def all : List PixelFormat := [rgba, bgra, bgrx, argb, xrgb]

/-- The surface channel (`0` R, `1` G, `2` B, `3` A) carried by server byte `k < 4` of a
pixel, or `none` for a padding byte. -/
def src : PixelFormat → Nat → Option Nat
  | rgba, 0 => some 0 | rgba, 1 => some 1 | rgba, 2 => some 2 | rgba, _ => some 3
  | bgra, 0 => some 2 | bgra, 1 => some 1 | bgra, 2 => some 0 | bgra, _ => some 3
  | bgrx, 0 => some 2 | bgrx, 1 => some 1 | bgrx, 2 => some 0 | bgrx, _ => none
  | argb, 0 => some 3 | argb, 1 => some 0 | argb, 2 => some 1 | argb, _ => some 2
  | xrgb, 0 => none | xrgb, 1 => some 0 | xrgb, 2 => some 1 | xrgb, _ => some 2

/-- The server byte holding surface channel `c < 4`, or `none` when the format does not
store it (alpha in the `X` formats: such pixels read back opaque). -/
def dst : PixelFormat → Nat → Option Nat
  | rgba, 0 => some 0 | rgba, 1 => some 1 | rgba, 2 => some 2 | rgba, _ => some 3
  | bgra, 0 => some 2 | bgra, 1 => some 1 | bgra, 2 => some 0 | bgra, _ => some 3
  | bgrx, 0 => some 2 | bgrx, 1 => some 1 | bgrx, 2 => some 0 | bgrx, _ => none
  | argb, 0 => some 1 | argb, 1 => some 2 | argb, 2 => some 3 | argb, _ => some 0
  | xrgb, 0 => some 1 | xrgb, 1 => some 2 | xrgb, 2 => some 3 | xrgb, _ => none

/-- Server byte `k` of a pixel whose surface channels are `ch 0 … ch 3`. Padding is `255`. -/
@[inline] def encode (fmt : PixelFormat) (ch : Nat → UInt8) (k : Nat) : UInt8 :=
  match fmt.src k with
  | some c => ch c
  | none => 255

/-- Server byte `k` of a colour. -/
def encodeRgba (fmt : PixelFormat) (c : Rgba) (k : Nat) : UInt8 := fmt.encode c.chan k

/-- Surface channel `c` of a pixel whose server bytes are `sb 0 … sb 3`. A channel the
format does not store (alpha in the `X` formats) is `255`. -/
@[inline] def decode (fmt : PixelFormat) (sb : Nat → UInt8) (c : Nat) : UInt8 :=
  match fmt.dst c with
  | some k => sb k
  | none => 255

/-- Converts a run of surface pixels (`R, G, B, A` bytes, e.g. `Surface.row`) to the server
format. Byte `j` reads byte `j % 4` of its pixel. -/
def toServerRow (fmt : PixelFormat) (row : ByteArray) : ByteArray :=
  Buf.build row.size fun j => fmt.encode (fun c => Buf.rd row (j - j % 4 + c)) (j % 4)

/-- Converts a run of server pixels back to surface byte order. -/
def fromServerRow (fmt : PixelFormat) (row : ByteArray) : ByteArray :=
  Buf.build row.size fun j => fmt.decode (fun k => Buf.rd row (j - j % 4 + k)) (j % 4)

/-- Conversion keeps the length. -/
theorem size_toServerRow (fmt : PixelFormat) (row : ByteArray) :
    (fmt.toServerRow row).size = row.size := (Buf.build_spec _ _).1

/-- Conversion back keeps the length. -/
theorem size_fromServerRow (fmt : PixelFormat) (row : ByteArray) :
    (fmt.fromServerRow row).size = row.size := (Buf.build_spec _ _).1

/-- Byte `k` of pixel `p` of a converted row. -/
theorem rd_toServerRow (fmt : PixelFormat) (row : ByteArray) {p k : Nat} (hk : k < 4)
    (h : 4 * p + k < row.size) :
    Buf.rd (fmt.toServerRow row) (4 * p + k) = fmt.encode (fun c => Buf.rd row (4 * p + c)) k := by
  rw [toServerRow, (Buf.build_spec _ _).2 _ h]
  have e1 : (4 * p + k) % 4 = k := by omega
  have e2 : 4 * p + k - k = 4 * p := by omega
  rw [e1, e2]

/-- Channel `c` of pixel `p` of a row converted back. -/
theorem rd_fromServerRow (fmt : PixelFormat) (row : ByteArray) {p c : Nat} (hc : c < 4)
    (h : 4 * p + c < row.size) :
    Buf.rd (fmt.fromServerRow row) (4 * p + c) =
      fmt.decode (fun k => Buf.rd row (4 * p + k)) c := by
  rw [fromServerRow, (Buf.build_spec _ _).2 _ h]
  have e1 : (4 * p + c) % 4 = c := by omega
  have e2 : 4 * p + c - c = 4 * p := by omega
  rw [e1, e2]

/-- Decoding an encoded pixel gives its channels back, alpha excepted in the `X` formats
(where it reads `255`). -/
theorem decode_encode (fmt : PixelFormat) (ch : Nat → UInt8) {c : Nat} (hc : c < 4) :
    fmt.decode (fun k => fmt.encode ch k) c =
      if fmt.dst c = none then 255 else ch c := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> cases fmt <;> rfl

/-- **R-10, first half (bytes).** Converting a whole number of opaque pixels to any server
format and back gives the same bytes. -/
theorem fromServerRow_toServerRow (fmt : PixelFormat) (row : ByteArray)
    (h4 : row.size % 4 = 0)
    (hop : ∀ p, 4 * p + 3 < row.size → Buf.rd row (4 * p + 3) = 255) :
    fmt.fromServerRow (fmt.toServerRow row) = row := by
  apply Buf.ext_rd (by rw [size_fromServerRow, size_toServerRow])
  intro j hj
  rw [size_fromServerRow, size_toServerRow] at hj
  have hjq : j = 4 * (j / 4) + j % 4 := by omega
  rw [hjq, rd_fromServerRow _ _ (by omega) (by rw [size_toServerRow]; omega)]
  have hdec : (fun k => Buf.rd (fmt.toServerRow row) (4 * (j / 4) + k)) =
      fun k => if k < 4 then fmt.encode (fun c => Buf.rd row (4 * (j / 4) + c)) k
        else Buf.rd (fmt.toServerRow row) (4 * (j / 4) + k) := by
    funext k
    split
    · exact rd_toServerRow _ _ (by omega) (by omega)
    · rfl
  rw [hdec]
  have hq : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  have h3 := hop (j / 4) (by omega)
  rcases hq with hq | hq | hq | hq <;> rw [hq] <;>
    cases fmt <;> simp [decode, encode, dst, src, h3]

end PixelFormat

namespace Surface

/-- **R-10, first half (surfaces).** Converting a row of opaque pixels to the server format
and back is the identity. -/
theorem fromServerRow_toServerRow_row (fmt : PixelFormat) (s : Surface) {y : Nat}
    (hy : y < s.h) (hop : ∀ x : Nat, x < s.w → (s.get x y).a = 255) :
    fmt.fromServerRow (fmt.toServerRow (s.row y)) = s.row y := by
  have ⟨hs, hb⟩ := s.row_spec hy
  apply PixelFormat.fromServerRow_toServerRow _ _ (by rw [hs]; omega)
  intro p hp
  rw [hb p 3 (by omega) (by decide)]
  exact hop p (by omega)

/-- The bytes sent for the rectangle `r`: the rows of `r ∩ bounds`, top to bottom, each
converted to `fmt`. The pre-sized push loop of `Buf.buildRows`, one row of `4 · width` bytes
at a time. -/
def rectBytes (fmt : PixelFormat) (s : Surface) (r : IRect) : ByteArray :=
  let x0 := clipLo r.x0 s.w
  let y0 := clipLo r.y0 s.h
  let bw := clipHi r.x0 r.x1 s.w - x0
  let bh := clipHi r.y0 r.y1 s.h - y0
  Buf.buildRows bh (4 * bw) fun j i =>
    fmt.encode (fun c => Buf.rd s.bytes (off s.w (x0 + i / 4) (y0 + j) + c)) (i % 4)

/-- **R-10, second half (raw bytes).** `rectBytes` holds `4 · bw · bh` bytes, and the bytes of
column `i`, row `j` of the clipped rectangle are the server encoding of the raw bytes of
pixel `(x0 + i, y0 + j)`; the clipped rectangle is exactly `r ∩ bounds`. -/
theorem rectBytes_spec_raw (fmt : PixelFormat) (s : Surface) (r : IRect) :
    let x0 := clipLo r.x0 s.w
    let y0 := clipLo r.y0 s.h
    let bw := clipHi r.x0 r.x1 s.w - x0
    let bh := clipHi r.y0 r.y1 s.h - y0
    (rectBytes fmt s r).size = 4 * bw * bh ∧
      (∀ i j k, i < bw → j < bh → k < 4 →
        Buf.rd (rectBytes fmt s r) (4 * (j * bw + i) + k) =
          fmt.encode (s.chanAt (↑(x0 + i)) (↑(y0 + j))) k) ∧
      (∀ x y : Nat, (x0 ≤ x ∧ x < x0 + bw ∧ y0 ≤ y ∧ y < y0 + bh) ↔
        (r.contains ⟨x, y⟩ ∧ s.InB x y)) := by
  intro x0 y0 bw bh
  have ⟨hs, hb⟩ := Buf.buildRows_spec bh (4 * bw) fun j i =>
    fmt.encode (fun c => Buf.rd s.bytes (off s.w (x0 + i / 4) (y0 + j) + c)) (i % 4)
  have hx1 : clipHi r.x0 r.x1 s.w ≤ s.w := by unfold clipHi clipLo; omega
  have hy1 : clipHi r.y0 r.y1 s.h ≤ s.h := by unfold clipHi clipLo; omega
  have hx0 : x0 ≤ clipHi r.x0 r.x1 s.w := by unfold clipHi; omega
  have hy0 : y0 ≤ clipHi r.y0 r.y1 s.h := by unfold clipHi; omega
  refine ⟨by show (Buf.buildRows _ _ _).size = _; rw [hs]; rw [Nat.mul_comm bh],
    fun i j k hi hj hk => ?_, fun x y => ?_⟩
  · have e : 4 * (j * bw + i) + k = j * (4 * bw) + (4 * i + k) := by
      rw [Nat.mul_left_comm, Nat.mul_add]; omega
    show Buf.rd (Buf.buildRows _ _ _) _ = _
    rw [e, hb j (4 * i + k) hj (by omega)]
    have e1 : (4 * i + k) / 4 = i := by omega
    have e2 : (4 * i + k) % 4 = k := by omega
    simp only [e1, e2]
    have hin : s.InB (↑(x0 + i)) (↑(y0 + j)) := ⟨by omega, by omega, by omega, by omega⟩
    unfold PixelFormat.encode
    split
    · next c hc =>
      rw [chanAt_of_inB hin]
      simp only [Int.toNat_natCast]
    · rfl
  · constructor
    · intro hh
      by_cases hxw : x < s.w
      · by_cases hyh : y < s.h
        · have mx := (clip_mem (a := r.x0) (b := r.x1) hxw).mp ⟨hh.1, by omega⟩
          have my := (clip_mem (a := r.y0) (b := r.y1) hyh).mp ⟨hh.2.2.1, by omega⟩
          exact ⟨by simp only [GRect.contains]; omega, by unfold InB; omega⟩
        · omega
      · omega
    · intro ⟨hc, hin⟩
      have ⟨_, _, _, _⟩ := hin
      simp only [GRect.contains] at hc
      have mx := (clip_mem (a := r.x0) (b := r.x1) (n := s.w) (xN := x) (by omega)).mpr
        ⟨by omega, by omega⟩
      have my := (clip_mem (a := r.y0) (b := r.y1) (n := s.h) (xN := y) (by omega)).mpr
        ⟨by omega, by omega⟩
      omega

/-- **R-10, second half.** On a premultiplied surface, the bytes sent for column `i`, row `j`
of the clipped rectangle are the server encoding of the colour `get` reads at
`(x0 + i, y0 + j)`. -/
theorem rectBytes_spec (fmt : PixelFormat) (s : Surface) (r : IRect) (hp : s.Premul) :
    let x0 := clipLo r.x0 s.w
    let y0 := clipLo r.y0 s.h
    let bw := clipHi r.x0 r.x1 s.w - x0
    let bh := clipHi r.y0 r.y1 s.h - y0
    (rectBytes fmt s r).size = 4 * bw * bh ∧
      (∀ i j k, i < bw → j < bh → k < 4 →
        Buf.rd (rectBytes fmt s r) (4 * (j * bw + i) + k) =
          fmt.encodeRgba (s.get (↑(x0 + i)) (↑(y0 + j))) k) ∧
      (∀ x y : Nat, (x0 ≤ x ∧ x < x0 + bw ∧ y0 ≤ y ∧ y < y0 + bh) ↔
        (r.contains ⟨x, y⟩ ∧ s.InB x y)) := by
  intro x0 y0 bw bh
  have ⟨h1, h2, h3⟩ := rectBytes_spec_raw fmt s r
  refine ⟨h1, fun i j k hi hj hk => ?_, h3⟩
  rw [h2 i j k hi hj hk]
  unfold PixelFormat.encodeRgba PixelFormat.encode
  split
  · next c hc =>
    have hc4 : c < 4 := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> cases fmt <;>
        simp [PixelFormat.src] at hc <;> omega
    exact (get_chan_of_premul hp _ _ hc4).symm
  · rfl

end Surface

end LeanGtk
