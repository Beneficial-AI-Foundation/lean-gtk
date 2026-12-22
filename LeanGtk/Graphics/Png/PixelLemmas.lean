import LeanGtk.Graphics.Png.Encode
import LeanGtk.Graphics.Png.Pixels
import LeanGtk.Graphics.Render

/-!
# PNG scanline round trip (Plan.md §3.5, §3.7, §7 phase 2)

A valid premultiplied pixel maps exactly through the encoder's rounded unpremultiplication
and the decoder's premultiplication. Surface equality also needs the original raw channels
to satisfy the premultiplied invariant, since the encoder reads clamped colours.
-/

namespace LeanGtk.Png

/-- The exact inflation budget computed for the encoder's dimensions is the byte length
of its scanlines, including every row's filter byte. -/
theorem expectedSize_scanlines (lim : Limits) (s : Surface)
    (hw : sideOk s.w) (hh : sideOk s.h)
    (hi : max s.w s.h ≤ lim.imageSide) (hs : s.Bounded lim) :
    Pixels.expectedSize lim (Pixels.rgba8 s.w s.h) = .ok (scanlines s).size := by
  simp [sideOk] at hw hh
  rw [(scanlines_spec s).1]
  exact Pixels.expectedSize_rgba8 lim s.w s.h hw.1 hh.1 hw.2 hh.2 hi (by unfold Surface.Bounded at hs; omega)

/-- Reading any encoded pixel as straight RGBA8 and premultiplying gives its original
surface colour, including for translucent pixels. -/
theorem plainPixel_scanlines (s : Surface) {x y : Nat} (hx : x < s.w) (hy : y < s.h) :
    Pixels.plainPixel s.w (scanlines s) x y = s.get x y := by
  have h := fun k => (scanlines_spec s).2.2 y x k hy hx
  unfold Pixels.plainPixel
  dsimp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  exact Rgba.ofStraight_toStraight (s.get x y)

/-- Reconstructing all encoded pixels recovers the original premultiplied surface. -/
theorem ofFn_scanlines (s : Surface) (hp : s.Premul) :
    Image.ofFn s.w s.h (Pixels.plainPixel s.w (scanlines s)) = s := by
  refine Surface.ext_get (t := s) ?_ ?_ (Image.ofFn_premul _ _ _) hp ?_
  · rfl
  · rfl
  intro x y
  rw [Image.get_ofFn]
  split
  · rename_i h
    rw [plainPixel_scanlines s (by omega) (by omega), Int.toNat_of_nonneg h.1,
      Int.toNat_of_nonneg h.2.2.1]
  · rename_i h
    exact (Surface.get_of_not_inB h).symm

/-- Decoding the encoder's scanlines is the identity for every premultiplied surface
with PNG dimensions within both configured limits. -/
theorem decode_scanlines (lim : Limits) (s : Surface)
    (hw : sideOk s.w) (hh : sideOk s.h)
    (hi : max s.w s.h ≤ lim.imageSide) (hs : s.Bounded lim) (hp : s.Premul) :
    Pixels.decode lim (Pixels.rgba8 s.w s.h) (scanlines s) = .ok s := by
  rw [Pixels.decode_plain lim s.w s.h (scanlines s) (expectedSize_scanlines lim s hw hh hi hs)
    (scanlines_spec s).2.1, ofFn_scanlines s hp]

end LeanGtk.Png
