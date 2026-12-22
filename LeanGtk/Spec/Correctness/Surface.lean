import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.PixelFormat

/-!
# Surfaces and presentation formats (Plan.md §3.7, §4.1 S-7, §4.3 R-10)

Statements about `Surface` (Graphics/Surface.lean) and the server pixel formats
(Graphics/PixelFormat.lean).

* S-7, surface part: a surface is created only within `Lim.side`, so its buffer holds
  `4·w·h ≤ 4·Lim.side²` bytes, and no operation changes its size. (The queue and cache parts
  of S-7 belong to later tasks.)
* R-10: the round trip through every server format is the identity on opaque rows, and the
  bytes sent for a rectangle are exactly that rectangle's pixels, converted.

The pixel-level laws (`get_set`, `get_fillRect`, `get_copyRows`, preservation of the
premultiplied invariant) are lemmas next to the code.
-/

namespace LeanGtk.Spec

open LeanGtk

/-- PRIMARY SPEC
A surface can only be created within the side limit: creating a `w × h` surface succeeds
exactly when both sides are at most `Lim.side`; on success it has the requested size and is
within the limit, and on failure the error is "limit exceeded" for the surface side, naming
the offending side (S-7). -/
def surface_new_respects_side_limit : Prop :=
  ∀ (lim : Limits) (w h : Nat),
    ((∃ s, Surface.new lim w h = .ok s) ↔ w ≤ lim.side ∧ h ≤ lim.side) ∧
    (∀ s, Surface.new lim w h = .ok s → s.w = w ∧ s.h = h ∧ s.Bounded lim) ∧
    (∀ e, Surface.new lim w h = .error e →
      e = .limitExceeded .side w lim.side ∨ e = .limitExceeded .side h lim.side)

/-- PRIMARY SPEC
A surface within the side limit holds exactly `4·w·h` bytes, at most `4·Lim.side²` (S-7). -/
def surface_size_bounded : Prop :=
  ∀ (lim : Limits) (s : Surface), s.Bounded lim →
    s.bytes.size = 4 * s.w * s.h ∧ s.bytes.size ≤ 4 * lim.side * lim.side

/-- PRIMARY SPEC
Setting a pixel, filling a rectangle and copying rows into a surface never change its
width or height, so a surface within the side limit stays within it (S-7). -/
def surface_ops_keep_size : Prop :=
  ∀ (lim : Limits) (s : Surface), s.Bounded lim →
    (∀ (x y : Int) (c : Rgba), (s.set x y c).w = s.w ∧ (s.set x y c).h = s.h ∧
      (s.set x y c).Bounded lim) ∧
    (∀ (r : IRect) (c : Rgba), (s.fillRect r c).w = s.w ∧ (s.fillRect r c).h = s.h ∧
      (s.fillRect r c).Bounded lim) ∧
    (∀ (src : Surface) (r : IRect) (d : IPoint), (Surface.copyRows src r s d).w = s.w ∧
      (Surface.copyRows src r s d).h = s.h ∧ (Surface.copyRows src r s d).Bounded lim)

/-- PRIMARY SPEC
Converting a surface row whose pixels are all opaque to any server pixel format and back
gives the same bytes (R-10). -/
def surface_row_server_round_trip : Prop :=
  ∀ (fmt : PixelFormat) (s : Surface) (y : Nat), y < s.h →
    (∀ x : Nat, x < s.w → (s.get x y).a = 255) →
    fmt.fromServerRow (fmt.toServerRow (s.row y)) = s.row y

/-- PRIMARY SPEC
The bytes sent for a rectangle are exactly that rectangle's rows: for a premultiplied
surface, the rectangle is clipped to the surface (the clipped box holds exactly the pixels
of the rectangle that lie on the surface), the output has four bytes per pixel of the
clipped box and nothing more, and the four bytes at column `i`, row `j` are the server
encoding of the colour at pixel `(x0 + i, y0 + j)` (R-10). -/
def surface_rect_bytes_exact : Prop :=
  ∀ (fmt : PixelFormat) (s : Surface) (r : IRect), s.Premul →
    let x0 := Surface.clipLo r.x0 s.w
    let y0 := Surface.clipLo r.y0 s.h
    let bw := Surface.clipHi r.x0 r.x1 s.w - x0
    let bh := Surface.clipHi r.y0 r.y1 s.h - y0
    (Surface.rectBytes fmt s r).size = 4 * bw * bh ∧
      (∀ i j k, i < bw → j < bh → k < 4 →
        Buf.rd (Surface.rectBytes fmt s r) (4 * (j * bw + i) + k) =
          fmt.encodeRgba (s.get (↑(x0 + i)) (↑(y0 + j))) k) ∧
      (∀ x y : Nat, (x0 ≤ x ∧ x < x0 + bw ∧ y0 ≤ y ∧ y < y0 + bh) ↔
        (r.contains ⟨x, y⟩ ∧ s.InB x y))

end LeanGtk.Spec
