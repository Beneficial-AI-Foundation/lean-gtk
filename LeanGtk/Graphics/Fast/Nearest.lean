import LeanGtk.Graphics.Denote

/-! # Exact axis-aligned image sampling (Plan.md §4.3 R-8, §8.4 P-1)

Prepare once per draw. For a diagonal inverse matrix the source coordinates
are independent. Absorb the device half-pixel into the intercept, then use
one integer affine numerator and a positive denominator per axis. With the
PixelView half-pixel translation and integer zoom the numerator has unit
stride. Coordinates outside the image rely on Surface.get's transparent pad.
-/

namespace LeanGtk.FastNearest
open DisplayList

/-- Source coordinate at device index i is (step * i + start) / divisor. -/
structure Axis where
  step : Int
  start : Int
  divisor : Int
  positive : 0 < divisor

namespace Axis

/-- Scale the intercept by the slope denominator first. For PixelView
integer zoom this makes the scaled intercept an integer even after panning. -/
def prepare (slope bias : Rat) : Axis :=
  let base := (slope * (1/2) + bias) * slope.den
  ⟨slope.num * base.den, base.num, (slope.den : Int) * base.den,
    Int.mul_pos (by exact_mod_cast slope.den_pos) (by exact_mod_cast base.den_pos)⟩

/-- Exact integer numerator, including negative origins or reflected axes. -/
def numerator (a : Axis) (i : Int) : Int :=
  (if a.step = 1 then i else a.step * i) + a.start

/-- Unrounded coordinate, useful for filters with subpixel weights. -/
def value (a : Axis) (i : Int) : Rat := (a.numerator i : Rat) / a.divisor

/-- Nearest index. Positive divisors give floor even for negative inputs. -/
def index (a : Axis) (i : Int) : Int := a.numerator i / a.divisor

/-- With unit numerator stride only translation and division remain. -/
theorem index_unit (a : Axis) (h : a.step = 1) (i : Int) :
    a.index i = (i + a.start) / a.divisor := by simp [index, numerator, h]

private theorem num_eq (q : Rat) : (q.num : Rat) = q * q.den := by
  have h := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  exact (Rat.div_mul_cancel (a := (q.num : Rat))
    (Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos))).symm.trans (congrArg (fun x : Rat => x * q.den) h)

/-- Preparation represents the exact inverse coordinate at a pixel centre. -/
theorem value_prepare (slope bias : Rat) (i : Int) :
    (prepare slope bias).value i = slope * ((i : Rat) + 1/2) + bias := by
  let base := (slope * (1/2) + bias) * slope.den
  have stride (a : Axis) : a.numerator i = a.step * i + a.start := by
    unfold numerator
    split <;> simp_all
  unfold value
  rw [stride]
  change (((slope.num * (base.den : Int) * i + base.num : Int) : Rat) /
    (((slope.den : Int) * base.den : Int) : Rat)) = _
  push_cast
  rw [num_eq slope, num_eq base]
  have nz := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr slope.den_pos)
    (Rat.natCast_pos.mpr base.den_pos))
  apply Eq.trans _ (Rat.mul_div_cancel nz)
  congr 1
  unfold base
  grind

/-- Floor division with any positive denominator, even before cancelling factors. -/
theorem floor_div (n d : Int) (hd : 0 < d) : ((n : Rat) / d).floor = n / d := by
  have pos : (0 : Rat) < d := by exact_mod_cast hd
  have h (k : Int) : n / d < k ↔ ((n : Rat) / d).floor < k := by
    rw [Int.ediv_lt_iff_lt_mul hd, Rat.floor_lt_iff,
      Rat.div_lt_iff pos, ← Rat.intCast_mul, Rat.intCast_lt_intCast]
  have left := h (n / d)
  have right := h ((n : Rat) / d).floor
  omega

/-- Taking an integer quotient is exactly flooring the unrounded coordinate. -/
theorem index_eq (a : Axis) (i : Int) : a.index i = (a.value i).floor :=
  (floor_div _ _ a.positive).symm

end Axis

/-- Two independent source coordinate sequences for a rectangular draw. -/
structure Grid where
  x : Axis
  y : Axis

/-- Prepare a nonsingular diagonal scale and translation, including reflections.
A rotation, shear or singular map uses the original sampling semantics. -/
def prepare? (t : Aff) : Option Grid :=
  if t.b = 0 ∧ t.c = 0 ∧ t.det ≠ 0 then
    let m := t.inv
    some ⟨Axis.prepare m.a m.e, Axis.prepare m.d m.f⟩
  else none

/-- Read one pixel using the two integer quotients. -/
def Grid.sample (grid : Grid) (p : Px) (img : Image) : Rgba :=
  img.get (grid.x.index p.1) (grid.y.index p.2)

/-- Single-pixel dispatch with exact fallback. To share the preparation
across a frame, call `prepare?` once and reuse `Grid.sample` for each
nearest-filtered pixel. -/
def sampleImageFast (t : Aff) : Px → Image → ImageFilter → Rgba :=
  let grid := prepare? t
  fun p img filter =>
    match grid, filter with
    | some g, .nearest => g.sample p img
    | _, _ => sampleImage t p img filter

/-- Before rounding, both axes reconstruct the local point exactly.
This identity applies to subpixel filters as well. -/
theorem point_eq {t : Aff} {g : Grid} (found : prepare? t = some g) (p : Px) :
    Pt.mk (g.x.value p.1) (g.y.value p.2) = localPoint t p := by
  unfold prepare? at found
  split at found
  · rename_i supported
    obtain ⟨hb,hc,_⟩ := supported
    cases found
    simp [Axis.value_prepare, localPoint, Gradient.pixelCentre, Aff.apply, Aff.inv, hb, hc,
      Rat.add_zero, Rat.zero_add]
  · contradiction

/-- Column and row indices coincide with the floors used by the reference draw. -/
theorem indices_eq {t : Aff} {g : Grid} (found : prepare? t = some g) (p : Px) :
    g.x.index p.1 = (localPoint t p).x.floor ∧
    g.y.index p.2 = (localPoint t p).y.floor := by
  rw [← point_eq found p]
  exact ⟨Axis.index_eq .., Axis.index_eq ..⟩

/-- The padded surface read includes the half-open image bounds test. -/
theorem sample_eq {t : Aff} {g : Grid} (found : prepare? t = some g) (p : Px) (img : Image) :
    g.sample p img = sampleImage t p img .nearest := by
  obtain ⟨hx,hy⟩ := indices_eq found p
  unfold Grid.sample
  rw [hx,hy]
  simp only [sampleImage]
  split
  · rfl
  · exact Surface.get_of_not_inB (by assumption)

/-- PixelView places the first source sample at a device pixel centre. For
positive integer zoom, all k by k replicas select that same source sample. -/
theorem integer_zoom (k : Int) (hk : 0 < k) (origin : Px) :
    let t : Aff := ⟨k,0,0,k,(origin.1 : Rat)+1/2,(origin.2 : Rat)+1/2⟩
    ∃ g, prepare? t = some g ∧ ∀ p : Px,
      g.x.index p.1 = (p.1 - origin.1) / k ∧
      g.y.index p.2 = (p.2 - origin.2) / k := by
  intro t
  have pos : (0 : Rat) < k := by exact_mod_cast hk
  have nz := Rat.ne_of_gt pos
  have det : t.det ≠ 0 := by
    simp only [t, Aff.det, Rat.zero_mul]
    have := Rat.mul_pos pos pos
    grind
  have ready : ∃ g, prepare? t = some g := by
    unfold prepare?
    rw [ite_eq_left ⟨rfl, rfl, det⟩]
    exact ⟨_, rfl⟩
  obtain ⟨g,found⟩ := ready
  refine ⟨g, found, fun p => ?_⟩
  let q : Pt := ⟨((p.1 - origin.1 : Int) : Rat) / k, ((p.2 - origin.2 : Int) : Rat) / k⟩
  have forward : t.apply q = Gradient.pixelCentre p.1 p.2 := by
    simp only [t, q, Aff.apply, Gradient.pixelCentre, Pt.mk.injEq, Rat.intCast_sub]
    constructor <;> grind
  have localEq : localPoint t p = q := by
    rw [localPoint, ← forward, Aff.inv_apply_apply t det]
  obtain ⟨hx,hy⟩ := indices_eq found p
  rw [hx,hy,localEq]
  exact ⟨Axis.floor_div _ _ hk, Axis.floor_div _ _ hk⟩

/-- Exact dispatch, preserving both the general affine and bilinear fallbacks. -/
theorem sampleImageFast_eq : sampleImageFast = sampleImage := by
  funext t p img filter
  cases found : prepare? t with
  | none => simp [sampleImageFast, found]
  | some g =>
    cases filter with
    | nearest => simpa only [sampleImageFast, found] using sample_eq found p img
    | bilinear => simp [sampleImageFast, found]

end LeanGtk.FastNearest
