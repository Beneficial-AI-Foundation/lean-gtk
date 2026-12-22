import LeanGtk.Core.Len

/-!
# Device scale, snapping and device subpixels

Plan.md §3.5, properties G-3 and G-4.

* `Scale` is the device scale factor, an exact positive `Rat` (1, 5/4, 3/2, 7/4, 2, …): one
  logical pixel is `factor` device pixels.
* `snap : Rat → Int` takes an edge position measured in device pixels to the nearest device
  pixel edge (halves upwards, `roundHalf`). It is monotone and commutes with whole-pixel
  shifts, so rectangles sharing an edge share the snapped edge (G-3).
* The device stage counts **subpixels of 1/256 device pixel** (`subpxPerPx`), the unit of the
  scanline filler ported from safe-pdf. `Scale.toSubpx` converts a logical length to device
  subpixels by rounding to nearest; the error is at most ½ subpixel (G-4).
-/

namespace LeanGtk

/-- Subpixels per device pixel at the device stage (1/256 device px, as in safe-pdf). -/
def subpxPerPx : Nat := 256

/-- Snaps an edge position in device pixels to the nearest device pixel edge, halves
upwards. -/
def snap (x : Rat) : Int := roundHalf x

/-- `snap` is monotone. -/
theorem snap_mono {x y : Rat} (h : x ≤ y) : snap x ≤ snap y := roundHalf_mono h

/-- `snap` commutes with shifting by whole device pixels. -/
theorem snap_add_int (x : Rat) (n : Int) : snap (x + n) = snap x + n := roundHalf_add_int x n

/-- Snapping the edges of adjacent spans `[a, b)` and `[b, c)` gives `[snap a, snap b)` and
`[snap b, snap c)`, which together cover exactly `[snap a, snap c)`: no gap. -/
theorem snap_adjacent_cover {a b c : Rat} (hab : a ≤ b) (hbc : b ≤ c) (p : Int) :
    ((snap a ≤ p ∧ p < snap b) ∨ (snap b ≤ p ∧ p < snap c)) ↔ (snap a ≤ p ∧ p < snap c) := by
  have h1 := snap_mono hab
  have h2 := snap_mono hbc
  omega

/-- The snapped spans `[snap a, snap b)` and `[snap b, snap c)` are disjoint: no overlap. -/
theorem snap_adjacent_disjoint (a b c : Rat) (p : Int) :
    ¬ ((snap a ≤ p ∧ p < snap b) ∧ (snap b ≤ p ∧ p < snap c)) := by
  omega

/-- A device scale factor: one logical pixel is `factor` device pixels. -/
structure Scale where
  /-- Device pixels per logical pixel. -/
  factor : Rat
  /-- The factor is positive. -/
  pos : 0 < factor

namespace Scale

/-- Scale 1. -/
def one : Scale := ⟨1, by decide⟩

/-- A scale from a rational factor, if it is positive. -/
def ofRat? (q : Rat) : Option Scale :=
  if h : 0 < q then some ⟨q, h⟩ else none

instance : Inhabited Scale := ⟨one⟩

/-- Two scales are equal when their factors are. -/
theorem ext {s t : Scale} (h : s.factor = t.factor) : s = t := by
  cases s; cases t; simp_all

instance : DecidableEq Scale := fun s t =>
  if h : s.factor = t.factor then isTrue (ext h)
  else isFalse (fun e => h (e ▸ rfl))

instance : ToString Scale := ⟨fun s => s!"Scale({s.factor})"⟩

/-- The exact position, in device pixels, of a logical length. -/
def toDevicePx (s : Scale) (x : Len) : Rat := x.toRat * s.factor

/-- The exact position, in device subpixels, of a logical length. -/
def toSubpxExact (s : Scale) (x : Len) : Rat := x.toRat * s.factor * 256

/-- A logical length in device subpixels (1/256 device px), rounded to nearest, halves
upwards. -/
def toSubpx (s : Scale) (x : Len) : Int := roundHalf (s.toSubpxExact x)

/-- A logical edge snapped to a device pixel edge. -/
def edge (s : Scale) (x : Len) : Int := snap (s.toDevicePx x)

/-- Device subpixel conversion errs by at most ½ subpixel. -/
theorem toSubpx_error (s : Scale) (x : Len) :
    -(1 / 2 : Rat) ≤ (s.toSubpx x : Rat) - s.toSubpxExact x ∧
      (s.toSubpx x : Rat) - s.toSubpxExact x ≤ 1 / 2 :=
  roundHalf_error _

/-- Device pixel positions preserve the order of logical lengths. -/
theorem toDevicePx_mono (s : Scale) {x y : Len} (h : x ≤ y) :
    s.toDevicePx x ≤ s.toDevicePx y := by
  unfold toDevicePx
  exact Rat.mul_le_mul_of_nonneg_right ((Len.le_iff_toRat_le x y).mp h)
    (Rat.le_of_lt s.pos)

/-- Snapped logical edges are monotone at every scale. -/
theorem edge_mono (s : Scale) {x y : Len} (h : x ≤ y) : s.edge x ≤ s.edge y :=
  snap_mono (s.toDevicePx_mono h)

/-- Subpixel conversion is monotone at every scale. -/
theorem toSubpx_mono (s : Scale) {x y : Len} (h : x ≤ y) : s.toSubpx x ≤ s.toSubpx y := by
  apply roundHalf_mono
  unfold toSubpxExact
  have := s.toDevicePx_mono h
  unfold toDevicePx at this
  exact Rat.mul_le_mul_of_nonneg_right this (by decide)

end Scale

end LeanGtk
