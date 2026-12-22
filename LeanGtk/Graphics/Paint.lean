import LeanGtk.Core.Affine
import LeanGtk.Graphics.Surface

/-!
# Paints: solid colours and linear and radial gradients (Plan.md §3.5, §5.5, task 2.5)

A `Paint` gives a premultiplied colour to every device pixel: a solid colour, or a gradient.
A gradient has a shape (`linear p₀ p₁` or `radial c r`), colour stops `(position, colour)`
and a map `toGrad : Aff` from device space to gradient space (`Aff.id` by default). Outside
the stops the end colours extend (pad).

## The ℚ specification

* **Parameter.** At a point `q` of gradient space, the linear parameter is the projection
  onto the axis, `t = ((q - p₀)·(p₁ - p₀)) / |p₁ - p₀|²` (`paramQ`, exact in ℚ). The radial
  parameter is `t = |q - c| / r`, which is irrational in general, so ℚ specifies it through
  its square: `t ≥ 0` and `t² = |q - c|² / r²` (`radiusSqQ`).
* **Ramp.** `rampQ stops t k` is channel `k` of the colour at parameter `t`, exactly in ℚ:
  the first stop's colour up to its position, the last stop's colour after its position, and
  between two consecutive stops `(t₀, c₀)`, `(t₁, c₁)` with `t₀ < t < t₁` the linear
  interpolation `c₀ + (c₁ - c₀)·(t - t₀)/(t₁ - t₀)`, channel by channel on premultiplied
  values. Among stops at one position (a hard edge) the first one is shown at that position.

## The fixed-point evaluation

The device evaluation (`Paint.color8`) samples the pixel centre `(x + ½, y + ½)` and works
on 16-bit fixed-point parameters (unit `2⁻¹⁶`):

* the parameter is `T = ⌊65536·t⌋`: `⌊65536·paramQ⌋` for linear gradients; for radial ones
  the integer square root `T = isqrt ⌊2³²·|q - c|²/r²⌋`, which is exactly `⌊65536·t⌋`:
  `T² ≤ 2³²·t² < (T + 1)²` (`param16_radial`);
* stop positions are quantised the same way, `Sᵢ = ⌊65536·tᵢ⌋` (`quantStops`);
* `ramp16` interpolates in integers: between `Sᵢ ≤ T < Sᵢ₊₁` channel
  `(2·(c₀·(W - w) + c₁·w) + W) / (2·W)` with `w = T - Sᵢ`, `W = Sᵢ₊₁ - Sᵢ`.

**What is proved** (statements in `LeanGtk.Spec.Correctness.Sampling`):

1. `ramp16` is **exactly the ℚ ramp rounded half up**, evaluated at the quantised parameter
   with the quantised stops: `ramp16 S T = roundHalf (rampQ S T)` channel by channel
   (`ramp16_eq_round`). So the only error of `color8` against the ℚ specification is the
   quantisation of the parameter and of the stop positions to `2⁻¹⁶` (each `≤ 2⁻¹⁶`, from
   below), followed by one rounding of the colour to the nearest 8-bit value.
   (`rampQ` is invariant under scaling all positions and the parameter by `65536`, so it
   may equally be read on positions in units of `2⁻¹⁶`.) No bound of the form "within one
   unit of `round (rampQ stops t)`" is claimed: two stops closer than `2⁻¹⁶` can make the
   quantised ramp jump.
2. Evaluation is **total** and the result is **premultiplied** (an `Rgba` carries
   `channel ≤ alpha` in its type; `lerpChan_le_alpha` provides it).
3. **Stop colours at stop positions**: at `T = Sₖ`, when every earlier stop lies strictly
   before `Sₖ`, `ramp16` returns `cₖ` (`ramp16_at_stop`); in particular a pixel whose exact
   parameter equals a stop position `tₖ` gets `cₖ` (`color8_at_stop`).

Degenerate shapes: a linear gradient with `p₀ = p₁` has parameter `0` everywhere, a radial
gradient with `r ≤ 0` has parameter `1` everywhere (`T = 65536`); a gradient without stops
is transparent.

Nothing is ported from safe-pdf: its `Shading.lean` implements PDF shadings (two-circle
radial equation, PDF functions, 256-entry tables in machine integers) whose shape and proofs
do not match this API; the definitions here are new. Gradient tables are the fast path of
Plan.md §8.4 (row "paint"), later.
-/

namespace LeanGtk

/-! ## Gradients and paints -/

/-- The geometry of a gradient, in gradient space. -/
inductive GradientShape where
  /-- Linear: parameter `0` at `p0`, `1` at `p1`, constant on lines perpendicular to the
  axis. -/
  | linear (p0 p1 : Pt)
  /-- Radial: parameter `|q - center| / radius`. -/
  | radial (center : Pt) (radius : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- A gradient: shape, colour stops `(position, premultiplied colour)` in drawing order,
and the map from device space to gradient space. -/
structure Gradient where
  /-- The geometry. -/
  shape : GradientShape
  /-- The colour stops; positions should be non-decreasing. -/
  stops : List (Rat × Rgba)
  /-- Device space → gradient space. -/
  toGrad : Aff := Aff.id

/-- What fills a shape: a solid colour or a gradient. -/
inductive Paint where
  /-- One colour everywhere. -/
  | solid (c : Rgba)
  /-- A gradient. -/
  | gradient (g : Gradient)

namespace Paint

/-- A linear gradient from `p0` to `p1` in device space. -/
def linear (p0 p1 : Pt) (stops : List (Rat × Rgba)) : Paint :=
  .gradient { shape := .linear p0 p1, stops }

/-- A radial gradient around `center` with radius `radius`, in device space. -/
def radial (center : Pt) (radius : Rat) (stops : List (Rat × Rgba)) : Paint :=
  .gradient { shape := .radial center radius, stops }

end Paint

/-! ## The ℚ specification -/

namespace Gradient

/-- The exact linear parameter of the point `q` (gradient space); `0` when `p0 = p1`. -/
def paramQ (p0 p1 q : Pt) : Rat :=
  let dx := p1.x - p0.x
  let dy := p1.y - p0.y
  let l := dx * dx + dy * dy
  if l = 0 then 0 else ((q.x - p0.x) * dx + (q.y - p0.y) * dy) / l

/-- The square of the exact radial parameter of `q`: `|q - c|² / r²`. -/
def radiusSqQ (c : Pt) (r : Rat) (q : Pt) : Rat :=
  ((q.x - c.x) * (q.x - c.x) + (q.y - c.y) * (q.y - c.y)) / (r * r)

/-- Linear interpolation in ℚ: `a + (b - a)·s`. -/
def lerpQ (a b s : Rat) : Rat := a + (b - a) * s

/-- Channel `k` of the colour of the stops at parameter `t`, exactly (see the module doc). -/
def rampQ : List (Rat × Rgba) → Rat → Nat → Rat
  | [], _, _ => 0
  | [(_, c)], _, k => ((c.chan k).toNat : Rat)
  | (t0, c0) :: (t1, c1) :: rest, t, k =>
    if t ≤ t0 then ((c0.chan k).toNat : Rat)
    else if t < t1 then
      lerpQ ((c0.chan k).toNat : Rat) ((c1.chan k).toNat : Rat) ((t - t0) / (t1 - t0))
    else rampQ ((t1, c1) :: rest) t k

/-! ## Fixed-point evaluation -/

/-- `⌊65536·t⌋`, a parameter or stop position in units of `2⁻¹⁶`. -/
def q16 (t : Rat) : Int := (t * 65536).floor

/-- The stops with positions quantised to `2⁻¹⁶`. -/
def quantStops (stops : List (Rat × Rgba)) : List (Int × Rgba) :=
  stops.map fun s => (q16 s.1, s.2)

/-- One interpolated channel: `round ((c0·(W - w) + c1·w) / W)` (half up), `w ≤ W`. -/
def lerpChan (c0 c1 w W : Nat) : Nat := (2 * (c0 * (W - w) + c1 * w) + W) / (2 * W)

/-- `lerpChan` lies between `lo` and `hi` when both ends do (`w ≤ W`). -/
theorem lerpChan_bounds {c0 c1 w W lo hi : Nat} (hw : w ≤ W) (h0 : lo ≤ c0 ∧ c0 ≤ hi)
    (h1 : lo ≤ c1 ∧ c1 ≤ hi) : lerpChan c0 c1 w W ≤ hi ∧ (0 < W → lo ≤ lerpChan c0 c1 w W) := by
  unfold lerpChan
  have e1 : lo * W = lo * (W - w) + lo * w := by rw [← Nat.mul_add]; congr 1; omega
  have e2 : hi * W = hi * (W - w) + hi * w := by rw [← Nat.mul_add]; congr 1; omega
  have := Nat.mul_le_mul_right (W - w) h0.1
  have := Nat.mul_le_mul_right (W - w) h0.2
  have := Nat.mul_le_mul_right w h1.1
  have := Nat.mul_le_mul_right w h1.2
  have hlo : lo * W ≤ c0 * (W - w) + c1 * w := by omega
  have hhi : c0 * (W - w) + c1 * w ≤ hi * W := by omega
  generalize c0 * (W - w) + c1 * w = N at hlo hhi ⊢
  by_cases hW : W = 0
  · subst hW; simp
  constructor
  · have e3 : (hi + 1) * (2 * W) = 2 * (hi * W) + 2 * W := by grind
    have : (2 * N + W) / (2 * W) < hi + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · intro _
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have : lo * (2 * W) = 2 * (lo * W) := by grind
    omega

/-- `lerpChan` is monotone in both ends. -/
theorem lerpChan_mono {c0 c1 c0' c1' w W : Nat} (h0 : c0 ≤ c0') (h1 : c1 ≤ c1') :
    lerpChan c0 c1 w W ≤ lerpChan c0' c1' w W := by
  unfold lerpChan
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_right (W - w) h0
  have := Nat.mul_le_mul_right w h1
  omega

/-- Channel `k` of the interpolation of two colours, `w` clamped to `W`. -/
def lerpRgbaChan (c0 c1 : Rgba) (w W : Nat) (k : Nat) : Nat :=
  lerpChan (c0.chan k).toNat (c1.chan k).toNat (min w W) W

/-- An interpolated channel is at most 255. -/
theorem lerpRgbaChan_le (c0 c1 : Rgba) (w W k : Nat) : lerpRgbaChan c0 c1 w W k ≤ 255 := by
  have := (c0.chan k).toNat_lt; have := (c1.chan k).toNat_lt
  exact (lerpChan_bounds (lo := 0) (hi := 255) (Nat.min_le_right _ _) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩).1

/-- An interpolated colour channel is at most the interpolated alpha. -/
theorem lerpChan_le_alpha (c0 c1 : Rgba) (w W k : Nat) :
    lerpRgbaChan c0 c1 w W k ≤ lerpRgbaChan c0 c1 w W 3 :=
  lerpChan_mono (Rgba.chan_le _ _) (Rgba.chan_le _ _)

/-- `UInt8.ofNat n` reads back as `n` when `n ≤ 255`. -/
theorem toNat_ofNat_le {n : Nat} (h : n ≤ 255) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

/-- The interpolation of two premultiplied colours at `w / W`; premultiplied by
construction. -/
def lerpRgba (c0 c1 : Rgba) (w W : Nat) : Rgba :=
  let ch := lerpRgbaChan c0 c1 w W
  ⟨UInt8.ofNat (ch 0), UInt8.ofNat (ch 1), UInt8.ofNat (ch 2), UInt8.ofNat (ch 3),
    by rw [toNat_ofNat_le (lerpRgbaChan_le ..), toNat_ofNat_le (lerpRgbaChan_le ..)]
       exact lerpChan_le_alpha ..,
    by rw [toNat_ofNat_le (lerpRgbaChan_le ..), toNat_ofNat_le (lerpRgbaChan_le ..)]
       exact lerpChan_le_alpha ..,
    by rw [toNat_ofNat_le (lerpRgbaChan_le ..), toNat_ofNat_le (lerpRgbaChan_le ..)]
       exact lerpChan_le_alpha ..⟩

/-- Channel `k < 4` of `lerpRgba`. -/
theorem lerpRgba_chan (c0 c1 : Rgba) (w W : Nat) {k : Nat} (hk : k < 4) :
    ((lerpRgba c0 c1 w W).chan k).toNat = lerpRgbaChan c0 c1 w W k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact toNat_ofNat_le (lerpRgbaChan_le ..)

/-- The fixed-point ramp over quantised stops at the quantised parameter `T` (see the
module doc). Tail-recursive over the stops. -/
def ramp16 : List (Int × Rgba) → Int → Rgba
  | [], _ => Rgba.transparent
  | [(_, c)], _ => c
  | (s0, c0) :: (s1, c1) :: rest, t =>
    if t ≤ s0 then c0
    else if t < s1 then lerpRgba c0 c1 (t - s0).toNat (s1 - s0).toNat
    else ramp16 ((s1, c1) :: rest) t

/-- The integer positions as rationals, for comparing `ramp16` with `rampQ`. -/
def castStops (stops : List (Int × Rgba)) : List (Rat × Rgba) :=
  stops.map fun s => ((s.1 : Rat), s.2)

/-- `round (N / W) = (2N + W) / (2W)` (half up) for `W > 0`. -/
theorem roundHalf_div (N W : Nat) (hW : 0 < W) :
    roundHalf ((N : Rat) / (W : Rat)) = (((2 * N + W) / (2 * W) : Nat) : Int) := by
  rw [roundHalf_eq_iff]
  generalize hn : (2 * N + W) / (2 * W) = n
  have h1 : n * (2 * W) ≤ 2 * N + W := by rw [← hn]; exact Nat.div_mul_le_self _ _
  have h2 : 2 * N + W < (n + 1) * (2 * W) := by
    have := Nat.lt_mul_div_succ (2 * N + W) (show 0 < 2 * W by omega)
    rw [hn] at this; rw [Nat.mul_comm (n + 1)]; exact this
  have hW' : (0 : Rat) < (W : Rat) := by
    have := (Rat.natCast_le_natCast (a := 1) (b := W)).mpr hW
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind
  have c1 := (Rat.natCast_le_natCast (a := n * (2 * W)) (b := 2 * N + W)).mpr h1
  have c2 := (Rat.natCast_le_natCast (a := 2 * N + W + 1) (b := (n + 1) * (2 * W))).mpr h2
  simp only [Rat.natCast_add, Rat.natCast_mul] at c1 c2
  have e : (((n : Int) : Rat)) = (n : Rat) := Rat.intCast_natCast n
  rw [e]
  constructor
  · apply Rat.not_lt.mp
    intro h
    rw [Rat.div_lt_iff hW'] at h
    have : ((2 : Nat) : Rat) = 2 := rfl
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind
  · rw [Rat.div_lt_iff hW']
    have : ((2 : Nat) : Rat) = 2 := rfl
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind

/-- One segment: the fixed-point channel is the ℚ interpolation rounded half up. -/
theorem lerpChan_eq_round {c0 c1 : Nat} {s0 s1 t : Int} (h0 : s0 < t) (h1 : t < s1) :
    ((lerpChan c0 c1 (min (t - s0).toNat (s1 - s0).toNat) (s1 - s0).toNat : Nat) : Int) =
      roundHalf (lerpQ (c0 : Rat) (c1 : Rat) (((t : Rat) - s0) / ((s1 : Rat) - s0))) := by
  generalize hw : (t - s0).toNat = w
  generalize hW : (s1 - s0).toNat = W
  have ew : (w : Int) = t - s0 := by omega
  have eW : (W : Int) = s1 - s0 := by omega
  have hmin : min w W = w := by omega
  rw [hmin]
  have hWpos : 0 < W := by omega
  have q : lerpQ (c0 : Rat) (c1 : Rat) (((t : Rat) - s0) / ((s1 : Rat) - s0)) =
      ((c0 * (W - w) + c1 * w : Nat) : Rat) / (W : Rat) := by
    have ew' : ((w : Int) : Rat) = (t : Rat) - s0 := by rw [ew, Rat.intCast_sub]
    have eW' : ((W : Int) : Rat) = (s1 : Rat) - s0 := by rw [eW, Rat.intCast_sub]
    rw [Rat.intCast_natCast] at ew' eW'
    rw [← ew', ← eW']
    have hsub : ((W - w : Nat) : Rat) = (W : Rat) - (w : Rat) := by
      have : W - w + w = W := by omega
      have h := congrArg (fun n : Nat => (n : Rat)) this
      simp only [Rat.natCast_add] at h
      grind
    have hW0 : (W : Rat) ≠ 0 := by
      have := (Rat.natCast_le_natCast (a := 1) (b := W)).mpr hWpos
      have : ((1 : Nat) : Rat) = 1 := rfl
      grind
    simp only [Rat.natCast_add, Rat.natCast_mul, hsub, lerpQ]
    rw [Rat.div_def, Rat.div_def]
    have := Rat.mul_inv_cancel _ hW0
    grind
  rw [q, roundHalf_div _ _ hWpos]
  unfold lerpChan
  rfl

/-- **The fixed-point ramp is the rounded ℚ ramp.** On integer stop positions and an integer
parameter, every channel of `ramp16` is `roundHalf` of the exact ℚ channel. -/
theorem ramp16_eq_round (stops : List (Int × Rgba)) (t : Int) {k : Nat} (hk : k < 4) :
    ((((ramp16 stops t).chan k).toNat : Nat) : Int) = roundHalf (rampQ (castStops stops) t k) := by
  match stops with
  | [] =>
    simp only [ramp16, castStops, List.map_nil, rampQ]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact (roundHalf_intCast 0).symm
  | [(s, c)] =>
    simp only [ramp16, castStops, List.map_cons, List.map_nil, rampQ]
    rw [← Rat.intCast_natCast, roundHalf_intCast]
  | (s0, c0) :: (s1, c1) :: rest =>
    have ih := ramp16_eq_round ((s1, c1) :: rest) t hk
    simp only [castStops, List.map_cons] at ih ⊢
    simp only [ramp16, rampQ]
    by_cases a : t ≤ s0
    · have a' : (t : Rat) ≤ (s0 : Rat) := Rat.intCast_le_intCast.mpr a
      simp only [a, a', ite_true]
      rw [← Rat.intCast_natCast, roundHalf_intCast]
    · have a' : ¬ (t : Rat) ≤ (s0 : Rat) := fun h => a (Rat.intCast_le_intCast.mp h)
      simp only [a, a', ite_false]
      by_cases b : t < s1
      · have b' : (t : Rat) < (s1 : Rat) := Rat.intCast_lt_intCast.mpr b
        simp only [b, b', ite_true]
        rw [lerpRgba_chan _ _ _ _ hk]
        exact lerpChan_eq_round (by omega) b
      · have b' : ¬ (t : Rat) < (s1 : Rat) := fun h => b (Rat.intCast_lt_intCast.mp h)
        simp only [b, b', ite_false]
        exact ih

/-- **Stop colours at stop positions.** At the position of stop `k`, when every earlier
stop lies strictly before it, `ramp16` returns stop `k`'s colour. -/
theorem ramp16_at_stop (stops : List (Int × Rgba)) (k : Nat) (hk : k < stops.length)
    (hbefore : ∀ j (hj : j < k), (stops[j]'(by omega)).1 < (stops[k]'hk).1) :
    ramp16 stops (stops[k]'hk).1 = (stops[k]'hk).2 := by
  match stops, k, hk with
  | [], _, hk => exact absurd hk (by simp)
  | [(s, c)], 0, _ => rfl
  | [(s, c)], _ + 1, hk => exact absurd hk (by simp)
  | (s0, c0) :: (s1, c1) :: rest, 0, _ => simp [ramp16]
  | (s0, c0) :: (s1, c1) :: rest, k + 1, hk =>
    have h0 := hbefore 0 (by omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0 ⊢
    have ih := ramp16_at_stop ((s1, c1) :: rest) k (by simp at hk ⊢; omega)
      (fun j hj => by
        have := hbefore (j + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this)
    have hs1 : s1 ≤ (((s1, c1) :: rest)[k]'(by simp at hk ⊢; omega)).1 := by
      by_cases k0 : k = 0
      · subst k0; exact Int.le_refl _
      · have := hbefore 1 (by omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        exact Int.le_of_lt this
    simp only [ramp16, Int.not_le.mpr h0, ite_false, Int.not_lt.mpr hs1]
    exact ih

/-! ## The parameter at a pixel -/

/-- The centre of device pixel `(x, y)`. -/
def pixelCentre (x y : Int) : Pt := ⟨(x : Rat) + 1 / 2, (y : Rat) + 1 / 2⟩

/-- The fixed-point parameter `⌊65536·t⌋` of the gradient point `q` (see the module doc). -/
def param16 : GradientShape → Pt → Int
  | .linear p0 p1, q => q16 (paramQ p0 p1 q)
  | .radial c r, q =>
    if r ≤ 0 then 65536
    else (Nat.sqrt ((radiusSqQ c r q * 4294967296).floor.toNat) : Int)

/-- `0 ≤ x·x` in ℚ. -/
theorem mul_self_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Rat.mul_nonneg (by grind) (by grind)

/-- The radial parameter's square is non-negative when `r > 0`. -/
theorem radiusSqQ_nonneg (c : Pt) {r : Rat} (hr : 0 < r) (q : Pt) : 0 ≤ radiusSqQ c r q := by
  unfold radiusSqQ
  apply Rat.not_lt.mp
  intro h
  rw [Rat.div_lt_iff (Rat.mul_pos hr hr), Rat.zero_mul] at h
  have := mul_self_nonneg (q.x - c.x)
  have := mul_self_nonneg (q.y - c.y)
  grind

/-- **The radial fixed-point parameter is `⌊65536·t⌋`.** For `r > 0`, `T = param16` is the
integer with `T ≥ 0` and `T² ≤ 2³²·t² < (T + 1)²`, where `t² = |q - c|²/r²`. -/
theorem param16_radial (c q : Pt) {r : Rat} (hr : 0 < r) :
    let T := param16 (.radial c r) q
    0 ≤ T ∧ (T : Rat) * T ≤ radiusSqQ c r q * 4294967296 ∧
      radiusSqQ c r q * 4294967296 < ((T : Rat) + 1) * ((T : Rat) + 1) := by
  intro T
  have hT : T = (Nat.sqrt ((radiusSqQ c r q * 4294967296).floor.toNat) : Int) := by
    show param16 (.radial c r) q = _
    simp only [param16, Rat.not_le.mpr hr, ite_false]
  generalize hx : radiusSqQ c r q * 4294967296 = x at hT ⊢
  have hx0 : 0 ≤ x := by
    rw [← hx]; have := radiusSqQ_nonneg c hr q; grind
  have hf0 : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx0)
  generalize hN : x.floor.toNat = N at hT
  have eN : ((N : Int) : Rat) = (x.floor : Rat) := by rw [← hN, Int.toNat_of_nonneg hf0]
  rw [Rat.intCast_natCast] at eN
  have hfl := Rat.floor_le x
  have hlt := Rat.lt_floor_add_one x
  have s1 := Nat.sqrt_le N
  have s2 := Nat.lt_succ_sqrt N
  generalize Nat.sqrt N = S at hT s1 s2
  have c1 := (Rat.natCast_le_natCast (a := S * S) (b := N)).mpr s1
  have c2 := (Rat.natCast_le_natCast (a := N + 1) (b := (S + 1) * (S + 1))).mpr s2
  simp only [Rat.natCast_add, Rat.natCast_mul] at c1 c2
  rw [Rat.intCast_add] at hlt
  rw [hT, Rat.intCast_natCast]
  have : ((1 : Nat) : Rat) = 1 := rfl
  have : ((1 : Int) : Rat) = 1 := rfl
  refine ⟨by omega, by grind, by grind⟩

end Gradient

/-! ## Device evaluation -/

namespace Paint

/-- The colour of the paint at device pixel `(x, y)` (sampled at its centre), by the
fixed-point evaluation. Total, and premultiplied by construction. -/
def color8 : Paint → Int → Int → Rgba
  | .solid c, _, _ => c
  | .gradient g, x, y =>
    Gradient.ramp16 (Gradient.quantStops g.stops)
      (Gradient.param16 g.shape (g.toGrad.apply (Gradient.pixelCentre x y)))

/-- The exact ℚ colour channel `k` of a linear gradient at device pixel `(x, y)`. -/
def linearColorQ (g : Gradient) (p0 p1 : Pt) (x y : Int) (k : Nat) : Rat :=
  Gradient.rampQ g.stops (Gradient.paramQ p0 p1 (g.toGrad.apply (Gradient.pixelCentre x y))) k

/-- A gradient's pixel colour is the fixed-point ramp at the quantised parameter; channel by
channel it is the ℚ ramp rounded half up, on the quantised stops at the quantised
parameter. -/
theorem color8_eq_round (g : Gradient) (x y : Int) {k : Nat} (hk : k < 4) :
    ((((Paint.gradient g).color8 x y).chan k).toNat : Int) =
      roundHalf (Gradient.rampQ (Gradient.castStops (Gradient.quantStops g.stops))
        (Gradient.param16 g.shape (g.toGrad.apply (Gradient.pixelCentre x y)) : Rat) k) :=
  Gradient.ramp16_eq_round _ _ hk

/-- A pixel whose quantised parameter is that of stop `k` (every earlier stop quantised
strictly before it) gets stop `k`'s colour exactly. -/
theorem color8_at_stop (g : Gradient) (x y : Int) (k : Nat) (hk : k < g.stops.length)
    (hT : Gradient.param16 g.shape (g.toGrad.apply (Gradient.pixelCentre x y)) =
      Gradient.q16 (g.stops[k]'hk).1)
    (hbefore : ∀ j (hj : j < k),
      Gradient.q16 (g.stops[j]'(by omega)).1 < Gradient.q16 (g.stops[k]'hk).1) :
    (Paint.gradient g).color8 x y = (g.stops[k]'hk).2 := by
  have hl : k < (Gradient.quantStops g.stops).length := by
    simp [Gradient.quantStops]; exact hk
  have := Gradient.ramp16_at_stop (Gradient.quantStops g.stops) k hl
    (fun j hj => by simp only [Gradient.quantStops, List.getElem_map]; exact hbefore j hj)
  simp only [Gradient.quantStops, List.getElem_map] at this
  simp only [color8, hT, Gradient.quantStops]
  exact this

/-- A linear gradient: a pixel whose exact parameter equals the position of stop `k` (every
earlier stop quantised strictly before it) gets stop `k`'s colour exactly. -/
theorem color8_linear_at_stop (g : Gradient) (p0 p1 : Pt) (hs : g.shape = .linear p0 p1)
    (x y : Int) (k : Nat) (hk : k < g.stops.length)
    (ht : Gradient.paramQ p0 p1 (g.toGrad.apply (Gradient.pixelCentre x y)) = (g.stops[k]'hk).1)
    (hbefore : ∀ j (hj : j < k),
      Gradient.q16 (g.stops[j]'(by omega)).1 < Gradient.q16 (g.stops[k]'hk).1) :
    (Paint.gradient g).color8 x y = (g.stops[k]'hk).2 :=
  color8_at_stop g x y k hk (by rw [hs]; simp only [Gradient.param16, ht]) hbefore

/-- A solid paint has its colour at every pixel. -/
@[simp] theorem color8_solid (c : Rgba) (x y : Int) : (Paint.solid c).color8 x y = c := rfl

end Paint

end LeanGtk
