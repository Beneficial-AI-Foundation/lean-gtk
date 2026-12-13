import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Paint

/-!
# Image sampling and paints (Plan.md §4.3 R-8, §4.1 S-7, task 2.5)

Statements about `Image` (Graphics/Image.lean) and `Paint` (Graphics/Paint.lean).

* R-8, nearest neighbour: `(scaleNearest k img)[x, y] = img[x / k, y / k]` at every integer
  pixel, for every integer factor `k ≥ 1`.
* R-8, letterbox: every output pixel shows exactly one source pixel, inside the image, or
  the border colour; the displayed box lies inside the target, is centred, fills one side
  and keeps the aspect ratio up to rounding the other side down.
* R-8, bilinear: the weights of each axis sum to exactly 256 (the four tap weights to
  exactly `256²`), each output channel is the rounded weighted mean of its four taps and lies
  between their minimum and maximum; results are premultiplied (by construction).
* S-7: every resampling refuses a target side beyond `Lim.side` instead of allocating it.
* Gradients (SECONDARY; no property of Plan.md §4 is about paints, they feed the
  denotation of R-0): the fixed-point colour is exactly the ℚ ramp rounded half up at the
  quantised parameter and stops; the radial fixed-point parameter is exactly `⌊65536·t⌋`
  for the irrational `t = |q - c| / r`; a pixel at a stop position gets the stop's colour.
-/

namespace LeanGtk.Spec

open LeanGtk

/-- PRIMARY SPEC
Nearest-neighbour scaling by an integer factor `k ≥ 1` gives a `k·w × k·h` premultiplied
image whose pixel `(x, y)` is the source pixel `(x / k, y / k)`, for every integer pixel
(R-8). -/
def scale_nearest_samples_source : Prop :=
  ∀ (lim : Limits) (k : Nat) (img s : Image), 1 ≤ k → Image.scaleNearest lim k img = .ok s →
    s.w = k * img.w ∧ s.h = k * img.h ∧ s.Premul ∧
      ∀ x y : Int, s.get x y = img.get (x / k) (y / k)

/-- PRIMARY SPEC
Letterboxing an image into a `tw × th` target gives a premultiplied `tw × th` image in which
every pixel shows exactly one source pixel, inside the image, or else the border colour; the
displayed box lies inside the target, is centred, fills its width or its height, and keeps
the image's aspect ratio up to rounding the other side down (R-8). -/
def letterbox_maps_to_source_or_border : Prop :=
  (∀ (lim : Limits) (img : Image) (tw th : Nat) (border : Rgba) (s : Image),
    Image.letterbox lim img tw th border = .ok s →
      s.w = tw ∧ s.h = th ∧ s.Premul ∧
        ∀ x y : Nat, x < tw → y < th →
          (∃ sx sy, Image.letterboxMap img.w img.h tw th x y = some (sx, sy) ∧ sx < img.w ∧
              sy < img.h ∧ s.get x y = img.get sx sy) ∨
            (Image.letterboxMap img.w img.h tw th x y = none ∧ s.get x y = border)) ∧
  (∀ w h tw th : Nat,
    match Image.fitBox w h tw th with
    | (ox, oy, dw, dh) =>
      ox + dw ≤ tw ∧ oy + dh ≤ th ∧ ox = (tw - dw) / 2 ∧ oy = (th - dh) / 2 ∧
        ((dw = tw ∧ dh = tw * h / w) ∨ (dh = th ∧ dw = th * w / h)))

/-- PRIMARY SPEC
Bilinear weights: for fractions `fx, fy` in `[0, 256]` the two weights of each axis,
`256 - f` and `f`, sum to exactly 256, and the four tap weights (their products) sum to
exactly `256 · 256` (R-8). -/
def bilinear_weights_sum : Prop :=
  ∀ fx fy : Nat, fx ≤ 256 → fy ≤ 256 →
    (256 - fx) + fx = 256 ∧ (256 - fy) + fy = 256 ∧
      (Image.bilinWeights fx fy).1 + (Image.bilinWeights fx fy).2.1 +
        (Image.bilinWeights fx fy).2.2.1 + (Image.bilinWeights fx fy).2.2.2 = 256 * 256

/-- PRIMARY SPEC
Each channel of a bilinear interpolation of four premultiplied colours is the weighted mean
of the four taps rounded half up, so it lies between the minimum and the maximum of the four
taps' channels; for a bilinear sample of an image this holds for its four (edge-clamped)
source pixels (R-8). -/
def bilinear_within_taps : Prop :=
  (∀ (fx fy : Nat) (c00 c10 c01 c11 : Rgba) (k : Nat), fx ≤ 256 → fy ≤ 256 → k < 4 →
    let r := ((Image.bilerp fx fy c00 c10 c01 c11).chan k).toNat
    let a := (c00.chan k).toNat; let b := (c10.chan k).toNat
    let c := (c01.chan k).toNat; let d := (c11.chan k).toNat
    r = (a * (Image.bilinWeights fx fy).1 + b * (Image.bilinWeights fx fy).2.1 +
        c * (Image.bilinWeights fx fy).2.2.1 + d * (Image.bilinWeights fx fy).2.2.2 + 32768) /
          65536 ∧
      min (min a b) (min c d) ≤ r ∧ r ≤ max (max a b) (max c d)) ∧
  (∀ (img : Image) (u v : Int) (k : Nat), k < 4 →
    match Image.taps img u v with
    | (c00, c10, c01, c11) =>
      min (min (c00.chan k).toNat (c10.chan k).toNat) (min (c01.chan k).toNat (c11.chan k).toNat)
          ≤ ((Image.sampleBilinear img u v).chan k).toNat ∧
        ((Image.sampleBilinear img u v).chan k).toNat ≤
          max (max (c00.chan k).toNat (c10.chan k).toNat)
            (max (c01.chan k).toNat (c11.chan k).toNat))

/-- PRIMARY SPEC
Resampling stays within the surface side limit: nearest scaling, letterboxing and bilinear
scaling succeed exactly when the requested output sides are at most `Lim.side`, and
otherwise return an error without building the image (S-7, R-8). -/
def resampling_respects_side_limit : Prop :=
  ∀ (lim : Limits) (img : Image),
    (∀ k : Nat, (∃ s, Image.scaleNearest lim k img = .ok s) ↔
      k * img.w ≤ lim.side ∧ k * img.h ≤ lim.side) ∧
    (∀ (tw th : Nat) (border : Rgba), (∃ s, Image.letterbox lim img tw th border = .ok s) ↔
      tw ≤ lim.side ∧ th ≤ lim.side) ∧
    (∀ tw th : Nat, (∃ s, Image.scaleBilinear lim img tw th = .ok s) ↔
      tw ≤ lim.side ∧ th ≤ lim.side)

/-- SECONDARY SPEC
Bilinear scaling gives a premultiplied image of the requested size whose pixels are the
bilinear samples at the output pixel centres, and sampling exactly at the centre of a
source pixel returns that pixel (R-8). -/
def bilinear_scale_samples_centres : Prop :=
  (∀ (lim : Limits) (img s : Image) (tw th : Nat), Image.scaleBilinear lim img tw th = .ok s →
    s.w = tw ∧ s.h = th ∧ s.Premul ∧
      ∀ x y : Nat, x < tw → y < th →
        s.get x y = Image.sampleBilinear img (((2 * x + 1) * img.w * 128 / tw : Nat))
          (((2 * y + 1) * img.h * 128 / th : Nat))) ∧
  (∀ (img : Image) (i j : Nat), i < img.w → j < img.h →
    Image.sampleBilinear img (256 * i + 128) (256 * j + 128) = img.get i j)

/-- SECONDARY SPEC
A gradient's fixed-point colour is exactly the rational colour ramp rounded half up, channel
by channel, evaluated at the parameter and stop positions quantised to `2⁻¹⁶` (feeds the
paint denotation of R-0; colours stay premultiplied as in R-6 (b)). -/
def gradient_fixed_point_is_rounded_ramp : Prop :=
  (∀ (stops : List (Int × Rgba)) (t : Int) (k : Nat), k < 4 →
    ((((Gradient.ramp16 stops t).chan k).toNat : Nat) : Int) =
      roundHalf (Gradient.rampQ (Gradient.castStops stops) t k)) ∧
  (∀ (g : Gradient) (x y : Int) (k : Nat), k < 4 →
    ((((Paint.gradient g).color8 x y).chan k).toNat : Int) =
      roundHalf (Gradient.rampQ (Gradient.castStops (Gradient.quantStops g.stops))
        (Gradient.param16 g.shape (g.toGrad.apply (Gradient.pixelCentre x y)) : Rat) k))

/-- SECONDARY SPEC
The fixed-point radial parameter is exactly `⌊65536·t⌋` for the exact (generally
irrational) parameter `t = |q - c| / r`: it is the non-negative integer `T` with
`T² ≤ 2³²·|q - c|²/r² < (T + 1)²` (feeds the paint denotation of R-0). -/
def gradient_radial_parameter_exact : Prop :=
  ∀ (c q : Pt) (r : Rat), 0 < r →
    let T := Gradient.param16 (.radial c r) q
    0 ≤ T ∧ (T : Rat) * T ≤ Gradient.radiusSqQ c r q * 4294967296 ∧
      Gradient.radiusSqQ c r q * 4294967296 < ((T : Rat) + 1) * ((T : Rat) + 1)

/-- SECONDARY SPEC
A gradient shows each stop's colour exactly at that stop's position: a pixel whose quantised
parameter equals the quantised position of stop `k`, every earlier stop lying strictly before
it, gets stop `k`'s colour; for a linear gradient it suffices that the pixel's exact
parameter equals the stop position (feeds the paint denotation of R-0). -/
def gradient_stop_colours : Prop :=
  (∀ (g : Gradient) (x y : Int) (k : Nat) (hk : k < g.stops.length),
    Gradient.param16 g.shape (g.toGrad.apply (Gradient.pixelCentre x y)) =
      Gradient.q16 (g.stops[k]'hk).1 →
    (∀ j (hj : j < k),
      Gradient.q16 (g.stops[j]'(by omega)).1 < Gradient.q16 (g.stops[k]'hk).1) →
    (Paint.gradient g).color8 x y = (g.stops[k]'hk).2) ∧
  (∀ (g : Gradient) (p0 p1 : Pt), g.shape = .linear p0 p1 →
    ∀ (x y : Int) (k : Nat) (hk : k < g.stops.length),
      Gradient.paramQ p0 p1 (g.toGrad.apply (Gradient.pixelCentre x y)) = (g.stops[k]'hk).1 →
      (∀ j (hj : j < k),
        Gradient.q16 (g.stops[j]'(by omega)).1 < Gradient.q16 (g.stops[k]'hk).1) →
      (Paint.gradient g).color8 x y = (g.stops[k]'hk).2)

end LeanGtk.Spec
