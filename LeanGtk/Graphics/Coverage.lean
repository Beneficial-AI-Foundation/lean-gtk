import LeanGtk.Core.Len
import LeanGtk.Graphics.Flatten
import LeanGtk.Graphics.Mask

/-!
# The coverage specification (Plan.md §3.5, §4.3 R-7; task 2.2)

What the scanline filler (task 2.3) must compute, pixel by pixel, from the polygon edges of
`Graphics/Flatten.lean` (device subpixel units, `subUnit = 256` per pixel), a fill rule and a
clip rectangle. This file is the **specification**; the filler is proved equal to `spec` in
task 2.3.

## The definition (R-7)

For the pixel `(x, y)` (the square `[256x, 256x + 256) × [256y, 256y + 256)` in subpixels):

1. **Sample lines.** `S = cfg.samples` (`Config.vSamples` clamped to `1 … 16`) horizontal lines
   at `ys_j = 256y + ⌊(2j + 1)·128 / S⌋`, `j < S` (`sampleY`), evenly spread over the pixel row.
2. **Crossings, half-open edges.** An edge crosses the line `ys` when `y0 ≤ ys < y1`
   (`crosses`; top endpoint included, bottom excluded, so a vertex shared by two edges is
   counted once and horizontal edges never count). It crosses at `xAt ys`, the exact
   intersection rounded down to a whole subpixel (as safe-pdf's filler does).
3. **Winding.** The winding number of the subpixel cell `[u, u + 1)` on the line is the sum of
   the windings of the crossing edges at or left of it (`winding`). The cell is **inside**
   when the rule accepts that number (`inside`: non-zero, or odd) and some crossing lies right
   of it (`hasRight`; for closed paths, whose windings on a line sum to 0, this second
   condition is implied: `insideAt_of_balanced`).
4. **Exact length.** All crossings are whole subpixels, so the inside set of a line is a union
   of unit cells and its exact length inside the pixel, in subpixel units, is the number of
   inside cells among the pixel's 256 (`lineLen`, `0 … 256`).
5. **Mean and rounding.** `area` sums the `S` lengths (`0 … 256·S`); the coverage byte is the
   mean length as a fraction of the pixel width, scaled to 255 and rounded half up:
   `roundHalf (255 · area / (256 · S))` (`covByte`, `covByte_eq_roundHalf`). Outside `clip` the
   coverage is 0 (`spec`).

## Corollaries (proved here; restated in `LeanGtk/Spec/Correctness/CoverageSpec.lean`)

* **Range** (`area_le`, `spec_toNat`): `area ≤ 256·S` and the byte is the rounded mean, in
  `0 … 255`, no clamping involved.
* **Rectangles** (`spec_rect`): the polygon through the corners of a pixel-aligned rectangle
  (either orientation, either rule) covers exactly its pixels: 255 inside, 0 outside.
* **Additivity** (`lineLen_append`, `area_append`, `covByte_add`, `spec_append`): two shapes
  that are closed on every sample line of a pixel and never both have a non-zero winding
  number at the same cell (disjoint interiors; a shared edge has identical crossings in both)
  have exact lengths and areas that add up; their sum is at most `256·S`, a full sum gives
  exactly 255 (no seam), and the byte of the union is within 1 of the sum of the two bytes
  (each byte is rounded separately).
* **Translation** (`spec_translate`): moving the edges and the clip by whole pixels moves the
  coverage by the same amount.

## Ported from safe-pdf

From `SafePdf/Core/Raster/Fill.lean` §5 at commit `c5e694d63eff613103037b9c273ecb072ad8a8ba`:
`FillRule` (from `SafePdf/Core/Content/GState.lean`), `inside`, `Config.samples`, `Edge.xAt`,
`covByte`, `covByte_full`, `covByte_zero`, and the sample-line formula of `sampleLoop`
(`sampleY`), unchanged; `Mask` is in `Graphics/Mask.lean`. safe-pdf has no per-pixel
specification: its reference is the scanline filler itself (`addSpan`, `crossings`, `sweep`,
`sampleLoop`, `pushRow`, `activate`, `rowStep`, `rowLoop`, `edgeBBox`, `maskRect`,
`fillEdgesCountedSpec`), which task 2.3 ports and proves equal to `spec` here. The per-cell
definitions (`crosses`, `winding`, `hasRight`, `insideAt`, `lineLen`, `area`, `spec`) state
what that filler's sweep computes: its spans `[cₖ, cₖ₊₁)` between sorted crossings, painted
when the running winding is inside, are exactly the inside cells.
-/

namespace LeanGtk

/-- Fill rule (ISO 32000-2 §8.5.3.3, SVG `fill-rule`). -/
inductive FillRule where
  /-- Non-zero winding number. -/
  | nonzero
  /-- Even-odd: odd winding number. -/
  | evenOdd
  deriving DecidableEq, Repr, Inhabited

namespace Raster

/-! ## Ported from safe-pdf -/

/-- Is winding number `wn` inside under `rule`? -/
def inside (rule : FillRule) (wn : Int) : Bool :=
  match rule with
  | .nonzero => wn != 0
  | .evenOdd => wn % 2 != 0

/-- Winding number 0 is outside under both rules. -/
theorem inside_zero (rule : FillRule) : inside rule 0 = false := by
  cases rule <;> rfl

/-- Effective sample rows per pixel, `1 … 16`. -/
def Config.samples (cfg : Config) : Nat := min 16 (max 1 cfg.vSamples)

/-- At least one sample row. -/
theorem Config.one_le_samples (cfg : Config) : 1 ≤ cfg.samples := by
  unfold Config.samples; omega

/-- At most 16 sample rows. -/
theorem Config.samples_le (cfg : Config) : cfg.samples ≤ 16 := by
  unfold Config.samples; omega

/-- `x` of the edge at height `ys` (`y0 ≤ ys < y1`), rounded down. -/
def Edge.xAt (e : Edge) (ys : Int) : Int := e.x0 + (ys - e.y0) * (e.x1 - e.x0) / (e.y1 - e.y0)

/-- Accumulated coverage (`0 … 256·S`) as a byte: `round(255 · c / (256·S))`, clamped. -/
def covByte (S : Nat) (c : Int) : UInt8 :=
  let full : Nat := 256 * S
  (min 255 ((c.toNat * 255 + full / 2) / full)).toUInt8

/-- A full pixel (accumulated `256·S`, `S ≥ 1`) has coverage exactly 255. -/
theorem covByte_full (S : Nat) (hS : 1 ≤ S) : covByte S ((256 * S : Nat) : Int) = 255 := by
  simp only [covByte, Int.toNat_natCast]
  have : ((256 * S) * 255 + 256 * S / 2) / (256 * S) = 255 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this]; rfl

/-- An empty pixel (accumulated `0`, `S ≥ 1`) has coverage 0. -/
theorem covByte_zero (S : Nat) (hS : 1 ≤ S) : covByte S 0 = 0 := by
  simp only [covByte]
  have : (Int.toNat 0 * 255 + 256 * S / 2) / (256 * S) = 0 := Nat.div_eq_of_lt (by simp; omega)
  rw [this]; rfl

/-! ## Rounding -/

/-- Below a full pixel the clamp of `covByte` is inactive: the byte is
`⌊(255·c + 128·S) / (256·S)⌋`. -/
theorem covByte_toNat (S : Nat) (hS : 1 ≤ S) (c : Nat) (hc : c ≤ 256 * S) :
    (covByte S c).toNat = (c * 255 + 128 * S) / (256 * S) := by
  simp only [covByte, Int.toNat_natCast]
  have h2 : 256 * S / 2 = 128 * S := by omega
  rw [h2]
  have hle : (c * 255 + 128 * S) / (256 * S) ≤ 255 := by
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right 255 hc
    omega
  rw [Nat.min_eq_right hle]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- **The byte is the rounded mean.** For `c ≤ 256·S` accumulated subpixel units over `S`
sample lines, `covByte S c = roundHalf (255 · c / (256 · S))` (round half up, `Core/Len.lean`). -/
theorem covByte_eq_roundHalf (S : Nat) (hS : 1 ≤ S) (c : Nat) (hc : c ≤ 256 * S) :
    ((covByte S c).toNat : Int) = roundHalf (255 * (c : Rat) / (256 * (S : Rat))) := by
  rw [covByte_toNat S hS c hc]
  symm
  rw [roundHalf_eq_iff]
  have hD : (0 : Rat) < 256 * (S : Rat) := by
    have : (1 : Rat) ≤ (S : Rat) := by exact_mod_cast hS
    grind
  have hq1 := Nat.div_mul_le_self (c * 255 + 128 * S) (256 * S)
  have hq2 := Nat.lt_mul_div_succ (c * 255 + 128 * S) (show 0 < 256 * S by omega)
  generalize (c * 255 + 128 * S) / (256 * S) = q at hq1 hq2
  have r1 : ((q * (256 * S) : Nat) : Rat) ≤ ((c * 255 + 128 * S : Nat) : Rat) := by
    exact_mod_cast hq1
  have r2 : ((c * 255 + 128 * S : Nat) : Rat) < ((256 * S * (q + 1) : Nat) : Rat) := by
    exact_mod_cast hq2
  push_cast at r1 r2 ⊢
  constructor
  · apply Rat.not_lt.mp
    intro h
    rw [Rat.div_lt_iff hD] at h
    grind
  · rw [Rat.div_lt_iff hD]
    grind

/-- Rounding half up is almost additive: `roundHalf (p + q)` is within 1 of
`roundHalf p + roundHalf q`. -/
theorem roundHalf_add (p q : Rat) :
    roundHalf (p + q) ≤ roundHalf p + roundHalf q + 1 ∧
      roundHalf p + roundHalf q ≤ roundHalf (p + q) + 1 := by
  have ha := (roundHalf_eq_iff p (roundHalf p)).mp rfl
  have hb := (roundHalf_eq_iff q (roundHalf q)).mp rfl
  have hc := (roundHalf_eq_iff (p + q) (roundHalf (p + q))).mp rfl
  generalize roundHalf p = a at ha
  generalize roundHalf q = b at hb
  generalize roundHalf (p + q) = c at hc
  constructor
  · apply Int.not_lt.mp
    intro h
    have h' : ((a + b + 2 : Int) : Rat) ≤ (c : Rat) := by
      exact_mod_cast (show a + b + 2 ≤ c by omega)
    push_cast at h'
    grind
  · apply Int.not_lt.mp
    intro h
    have h' : ((c + 2 : Int) : Rat) ≤ ((a + b : Int) : Rat) := by
      exact_mod_cast (show c + 2 ≤ a + b by omega)
    push_cast at h'
    grind

/-- **Rounding of a sum of areas.** For areas `a₁ + a₂ ≤ 256·S` the byte of the sum is
within 1 of the sum of the bytes. -/
theorem covByte_add (S : Nat) (hS : 1 ≤ S) (a₁ a₂ : Nat) (h : a₁ + a₂ ≤ 256 * S) :
    (covByte S (a₁ + a₂ : Nat)).toNat ≤ (covByte S a₁).toNat + (covByte S a₂).toNat + 1 ∧
      (covByte S a₁).toNat + (covByte S a₂).toNat ≤ (covByte S (a₁ + a₂ : Nat)).toNat + 1 := by
  have e12 := covByte_eq_roundHalf S hS (a₁ + a₂) h
  have e1 := covByte_eq_roundHalf S hS a₁ (by omega)
  have e2 := covByte_eq_roundHalf S hS a₂ (by omega)
  have hsplit : 255 * ((a₁ + a₂ : Nat) : Rat) / (256 * (S : Rat)) =
      255 * (a₁ : Rat) / (256 * (S : Rat)) + 255 * (a₂ : Rat) / (256 * (S : Rat)) := by
    push_cast
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_add, Rat.add_mul]
  rw [hsplit] at e12
  have hr := roundHalf_add (255 * (a₁ : Rat) / (256 * (S : Rat)))
    (255 * (a₂ : Rat) / (256 * (S : Rat)))
  rw [← e12, ← e1, ← e2] at hr
  omega

/-! ## The specification -/

namespace Coverage

/-- Height (subpixel units) of sample line `j` of pixel row `y`, with `S` lines per pixel:
`256·y + ⌊(2j + 1)·128 / S⌋` (safe-pdf's `sampleLoop`). -/
def sampleY (S : Nat) (y : Int) (j : Nat) : Int :=
  y * subUnit + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int)

/-- Sample lines `j < S` lie inside their pixel row. -/
theorem sampleY_bounds (S : Nat) (y : Int) (j : Nat) (hj : j < S) :
    y * 256 ≤ sampleY S y j ∧ sampleY S y j < y * 256 + 256 := by
  unfold sampleY subUnit
  have h0 : 0 ≤ ((2 * (j : Int) + 1) * (256 / 2)) / (S : Int) :=
    Int.ediv_nonneg (by omega) (by omega)
  have h1 : ((2 * (j : Int) + 1) * (256 / 2)) / (S : Int) < 256 := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    omega
  omega

/-- Moving a pixel row by `dy` moves its sample lines by `dy` pixels. -/
theorem sampleY_add (S : Nat) (y dy : Int) (j : Nat) :
    sampleY S (y + dy) j = sampleY S y j + dy * subUnit := by
  unfold sampleY subUnit; omega

/-- Does edge `e` cross the sample line `ys`? Half-open: `y0 ≤ ys < y1`. -/
def crosses (e : Edge) (ys : Int) : Bool := decide (e.y0 ≤ ys) && decide (ys < e.y1)

/-- The winding edge `e` contributes to the cell `[u, u + 1)` of line `ys`: its winding when it
crosses the line at or left of `u`, else 0. -/
def windAt (e : Edge) (ys u : Int) : Int :=
  if (crosses e ys && decide (e.xAt ys ≤ u)) = true then e.wind else 0

/-- The winding number of the cell `[u, u + 1)` of line `ys`: the sum of the windings of the
edges crossing the line at or left of `u`. -/
def winding (es : Array Edge) (ys u : Int) : Int := (es.toList.map fun e => windAt e ys u).sum

/-- The sum of the windings of all edges crossing line `ys` (0 for closed paths). -/
def lineWinding (es : Array Edge) (ys : Int) : Int :=
  (es.toList.map fun e => if crosses e ys = true then e.wind else 0).sum

/-- Does some edge cross line `ys` strictly right of `u`? -/
def hasRight (es : Array Edge) (ys u : Int) : Bool :=
  es.toList.any fun e => crosses e ys && decide (u < e.xAt ys)

/-- Is the cell `[u, u + 1)` of line `ys` inside the shape under `rule`? Its winding number is
accepted by the rule and some crossing lies right of it. -/
def insideAt (rule : FillRule) (es : Array Edge) (ys u : Int) : Bool :=
  inside rule (winding es ys u) && hasRight es ys u

/-- `f 0 + … + f (n - 1)`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

/-- **Exact length** (subpixel units, `0 … 256`) of the inside set of line `ys` within pixel
column `x`: the number of inside cells among the pixel's 256. -/
def lineLen (es : Array Edge) (rule : FillRule) (ys x : Int) : Nat :=
  natSum (fun k => if insideAt rule es ys (x * subUnit + k) = true then 1 else 0) 256

/-- The sum over the `S = cfg.samples` sample lines of pixel `(x, y)` of the exact inside
lengths (`0 … 256·S`). -/
def area (es : Array Edge) (rule : FillRule) (cfg : Config) (x y : Int) : Nat :=
  natSum (fun j => lineLen es rule (sampleY cfg.samples y j) x) cfg.samples

/-- **The coverage specification (R-7).** The coverage of device pixel `(x, y)` by the
polygon `es` under `rule`, clipped to `clip`: the mean of the exact inside lengths over the
`S` sample lines, rounded to `0 … 255` (`covByte_eq_roundHalf`); 0 outside `clip`. -/
def spec (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (x y : Int) :
    UInt8 :=
  if clip.contains ⟨x, y⟩ then covByte cfg.samples (area es rule cfg x y) else 0

/-- The specification as a mask over the rectangle `r`. -/
def specMask (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (r : IRect) :
    Mask :=
  Mask.ofFn r.x0 r.y0 (r.x1 - r.x0).toNat (r.y1 - r.y0).toNat (spec es rule clip cfg)

/-- Reading `specMask`: the specification inside `r`, 0 outside. -/
theorem get_specMask (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config)
    (r : IRect) (x y : Int) :
    (specMask es rule clip cfg r).get x y =
      if r.contains ⟨x, y⟩ then spec es rule clip cfg x y else 0 := by
  unfold specMask
  rw [Mask.get_ofFn]
  have : (r.x0 ≤ x ∧ x < r.x0 + ((r.x1 - r.x0).toNat : Int) ∧ r.y0 ≤ y ∧
      y < r.y0 + ((r.y1 - r.y0).toNat : Int)) ↔ r.contains ⟨x, y⟩ := by
    simp only [GRect.contains]; omega
  simp only [this]

/-! ### Sums -/

/-- Pointwise equal summands give equal sums. -/
theorem natSum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ k, k < n → f k = g k) →
    natSum f n = natSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [natSum]
    rw [natSum_congr (fun k hk => h k (by omega)), h n (by omega)]

/-- Sums add. -/
theorem natSum_add (f g : Nat → Nat) : ∀ n,
    natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => rfl
  | n + 1 => by simp only [natSum]; rw [natSum_add f g n]; omega

/-- A constant sum. -/
theorem natSum_const (c : Nat) : ∀ n, natSum (fun _ => c) n = n * c
  | 0 => by simp [natSum]
  | n + 1 => by simp only [natSum]; rw [natSum_const c n, Nat.succ_mul]

/-- Bounded summands give a bounded sum. -/
theorem natSum_le {f : Nat → Nat} {c : Nat} : ∀ {n : Nat}, (∀ k, k < n → f k ≤ c) →
    natSum f n ≤ n * c
  | 0, _ => by simp [natSum]
  | n + 1, h => by
    simp only [natSum]
    have := natSum_le (n := n) (fun k hk => h k (by omega))
    have := h n (by omega)
    rw [Nat.succ_mul]; omega

/-! ### Range -/

/-- An exact length is at most the pixel width, 256. -/
theorem lineLen_le (es : Array Edge) (rule : FillRule) (ys x : Int) :
    lineLen es rule ys x ≤ 256 := by
  have := natSum_le (n := 256) (c := 1)
    (f := fun k => if insideAt rule es ys (x * subUnit + k) = true then 1 else 0)
    (fun k _ => by split <;> omega)
  unfold lineLen; omega

/-- The accumulated area is at most `256·S`. -/
theorem area_le (es : Array Edge) (rule : FillRule) (cfg : Config) (x y : Int) :
    area es rule cfg x y ≤ 256 * cfg.samples := by
  have := natSum_le (n := cfg.samples) (c := 256)
    (f := fun j => lineLen es rule (sampleY cfg.samples y j) x)
    (fun j _ => lineLen_le _ _ _ _)
  unfold area; rw [Nat.mul_comm]; exact this

/-- **Range (R-7).** The coverage byte is the rounded mean exact length: inside the clip
`roundHalf (255 · area / (256 · S))`, which lies in `0 … 255` since `area ≤ 256·S`; 0 outside. -/
theorem spec_toNat (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config)
    (x y : Int) :
    ((spec es rule clip cfg x y).toNat : Int) =
      if clip.contains ⟨x, y⟩ then
        roundHalf (255 * (area es rule cfg x y : Rat) / (256 * (cfg.samples : Rat)))
      else 0 := by
  unfold spec
  by_cases h : clip.contains ⟨x, y⟩
  · simp only [h, ite_true]
    exact covByte_eq_roundHalf _ cfg.one_le_samples _ (area_le _ _ _ _ _)
  · simp only [h, ite_false]; rfl

/-! ### Closed shapes -/

/-- With no crossing right of `u`, the winding number at `u` is the line's total winding. -/
theorem winding_eq_of_not_hasRight (es : Array Edge) (ys u : Int)
    (h : hasRight es ys u = false) : winding es ys u = lineWinding es ys := by
  unfold winding lineWinding
  unfold hasRight at h
  revert h
  induction es.toList with
  | nil => intro _; rfl
  | cons e l ih =>
    intro h
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, List.sum_cons, ih h.2]
    congr 1
    unfold windAt
    have h1 := h.1
    cases hc : crosses e ys
    · simp
    · rw [hc] at h1
      simp only [Bool.true_and, decide_eq_false_iff_not, Int.not_lt] at h1
      simp [h1]

/-- **Closed shapes.** When the windings crossing line `ys` sum to 0 (every closed path), a
cell is inside exactly when the rule accepts its winding number. -/
theorem insideAt_of_balanced (rule : FillRule) (es : Array Edge) (ys u : Int)
    (h : lineWinding es ys = 0) :
    insideAt rule es ys u = inside rule (winding es ys u) := by
  unfold insideAt
  cases hr : hasRight es ys u
  · rw [winding_eq_of_not_hasRight es ys u hr, h, inside_zero]; rfl
  · simp

/-! ### Additivity -/

/-- Windings of concatenated edge lists add. -/
theorem winding_append (es₁ es₂ : Array Edge) (ys u : Int) :
    winding (es₁ ++ es₂) ys u = winding es₁ ys u + winding es₂ ys u := by
  simp [winding, Array.toList_append, List.map_append, List.sum_append]

/-- Total windings of concatenated edge lists add. -/
theorem lineWinding_append (es₁ es₂ : Array Edge) (ys : Int) :
    lineWinding (es₁ ++ es₂) ys = lineWinding es₁ ys + lineWinding es₂ ys := by
  simp [lineWinding, Array.toList_append, List.map_append, List.sum_append]

/-- Two shapes **with disjoint interiors on line `ys`**: both are closed on the line (their
crossing windings sum to 0) and at no cell do both have a non-zero winding number. Two shapes
sharing an edge (the same `Edge` up to the sign of its winding) have identical crossings on
it, so a tiling satisfies this on every line. -/
def DisjointOn (es₁ es₂ : Array Edge) (ys : Int) : Prop :=
  lineWinding es₁ ys = 0 ∧ lineWinding es₂ ys = 0 ∧
    ∀ u, winding es₁ ys u = 0 ∨ winding es₂ ys u = 0

/-- **Additivity of exact lengths.** On a line where two shapes have disjoint interiors, the
exact inside length of their union (edge lists concatenated) is the sum of theirs, for both
rules. -/
theorem lineLen_append (es₁ es₂ : Array Edge) (ys : Int) (h : DisjointOn es₁ es₂ ys)
    (rule : FillRule) (x : Int) :
    lineLen (es₁ ++ es₂) rule ys x = lineLen es₁ rule ys x + lineLen es₂ rule ys x := by
  unfold lineLen
  rw [← natSum_add]
  apply natSum_congr
  intro k _
  have hb : lineWinding (es₁ ++ es₂) ys = 0 := by
    rw [lineWinding_append, h.1, h.2.1]; rfl
  rw [insideAt_of_balanced rule _ ys _ hb, insideAt_of_balanced rule _ ys _ h.1,
    insideAt_of_balanced rule _ ys _ h.2.1, winding_append]
  rcases h.2.2 (x * subUnit + k) with h0 | h0 <;> rw [h0] <;> simp [inside_zero]

/-- **Additivity of areas.** When two shapes have disjoint interiors on every sample line of
pixel row `y`, the area of their union in pixel `(x, y)` is the sum of theirs. -/
theorem area_append (es₁ es₂ : Array Edge) (rule : FillRule) (cfg : Config) (x y : Int)
    (h : ∀ j, j < cfg.samples → DisjointOn es₁ es₂ (sampleY cfg.samples y j)) :
    area (es₁ ++ es₂) rule cfg x y = area es₁ rule cfg x y + area es₂ rule cfg x y := by
  unfold area
  rw [← natSum_add]
  exact natSum_congr fun j hj => lineLen_append _ _ _ (h j hj) rule x

/-- **Additivity and rounding (R-7).** For two shapes with disjoint interiors on every sample
line of pixel row `y`: their exact lengths and areas add up; the two areas sum to at most a
full pixel (no double blend); a pixel they cover together (inside the clip) has coverage 255
(no seam); and since each byte is rounded separately, the union's byte is within 1 of the sum
of the two bytes. -/
theorem spec_append (es₁ es₂ : Array Edge) (rule : FillRule) (cfg : Config) (clip : IRect)
    (x y : Int)
    (h : ∀ j, j < cfg.samples → DisjointOn es₁ es₂ (sampleY cfg.samples y j)) :
    (∀ j, j < cfg.samples →
      lineLen (es₁ ++ es₂) rule (sampleY cfg.samples y j) x =
        lineLen es₁ rule (sampleY cfg.samples y j) x +
          lineLen es₂ rule (sampleY cfg.samples y j) x) ∧
    area (es₁ ++ es₂) rule cfg x y = area es₁ rule cfg x y + area es₂ rule cfg x y ∧
    area es₁ rule cfg x y + area es₂ rule cfg x y ≤ 256 * cfg.samples ∧
    (area es₁ rule cfg x y + area es₂ rule cfg x y = 256 * cfg.samples →
      clip.contains ⟨x, y⟩ → spec (es₁ ++ es₂) rule clip cfg x y = 255) ∧
    (spec (es₁ ++ es₂) rule clip cfg x y).toNat ≤
      (spec es₁ rule clip cfg x y).toNat + (spec es₂ rule clip cfg x y).toNat + 1 ∧
    (spec es₁ rule clip cfg x y).toNat + (spec es₂ rule clip cfg x y).toNat ≤
      (spec (es₁ ++ es₂) rule clip cfg x y).toNat + 1 := by
  have ha := area_append es₁ es₂ rule cfg x y h
  have hle : area es₁ rule cfg x y + area es₂ rule cfg x y ≤ 256 * cfg.samples := by
    rw [← ha]; exact area_le _ _ _ _ _
  refine ⟨fun j hj => lineLen_append _ _ _ (h j hj) rule x, ha, hle, fun hf hc => ?_, ?_⟩
  · unfold spec
    rw [Buf.ite_pos hc, ha, hf]
    exact covByte_full _ cfg.one_le_samples
  · unfold spec
    by_cases hc : clip.contains ⟨x, y⟩
    · simp only [hc, ite_true]
      rw [ha]
      exact covByte_add _ cfg.one_le_samples _ _ hle
    · simp only [hc, ite_false]
      decide

/-! ### Translation by whole pixels -/

/-- Edge `e` moved by `dx` pixels right and `dy` pixels down. -/
def _root_.LeanGtk.Raster.Edge.translate (e : Edge) (dx dy : Int) : Edge :=
  ⟨e.x0 + dx * subUnit, e.y0 + dy * subUnit, e.x1 + dx * subUnit, e.y1 + dy * subUnit, e.wind⟩

/-- All edges moved by `(dx, dy)` whole pixels. -/
def translateEdges (es : Array Edge) (dx dy : Int) : Array Edge :=
  es.map fun e => e.translate dx dy

/-- Crossing a moved line. -/
theorem crosses_translate (e : Edge) (dx dy ys : Int) :
    crosses (e.translate dx dy) (ys + dy * subUnit) = crosses e ys := by
  unfold crosses Edge.translate
  simp only [Int.add_le_add_iff_right, Int.add_lt_add_iff_right]

/-- The crossing of a moved edge with a moved line is the moved crossing (exactly: the
rounding of `xAt` is unaffected by whole-pixel moves). -/
theorem xAt_translate (e : Edge) (dx dy ys : Int) :
    (e.translate dx dy).xAt (ys + dy * subUnit) = e.xAt ys + dx * subUnit := by
  unfold Edge.xAt Edge.translate
  dsimp only
  have h1 : ys + dy * subUnit - (e.y0 + dy * subUnit) = ys - e.y0 := by omega
  have h2 : e.x1 + dx * subUnit - (e.x0 + dx * subUnit) = e.x1 - e.x0 := by omega
  have h3 : e.y1 + dy * subUnit - (e.y0 + dy * subUnit) = e.y1 - e.y0 := by omega
  rw [h1, h2, h3]
  omega

/-- Winding contributions move with the edge. -/
theorem windAt_translate (e : Edge) (dx dy ys u : Int) :
    windAt (e.translate dx dy) (ys + dy * subUnit) (u + dx * subUnit) = windAt e ys u := by
  unfold windAt
  rw [crosses_translate, xAt_translate]
  simp only [Int.add_le_add_iff_right]
  rfl

/-- Winding numbers move with the edges. -/
theorem winding_translate (es : Array Edge) (dx dy ys u : Int) :
    winding (translateEdges es dx dy) (ys + dy * subUnit) (u + dx * subUnit) =
      winding es ys u := by
  unfold winding translateEdges
  rw [Array.toList_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact windAt_translate e dx dy ys u

/-- Crossings to the right move with the edges. -/
theorem hasRight_translate (es : Array Edge) (dx dy ys u : Int) :
    hasRight (translateEdges es dx dy) (ys + dy * subUnit) (u + dx * subUnit) =
      hasRight es ys u := by
  unfold hasRight translateEdges
  rw [Array.toList_map, List.any_map]
  congr 1
  funext e
  simp only [Function.comp_apply]
  rw [crosses_translate, xAt_translate]
  simp only [Int.add_lt_add_iff_right]

/-- Inside cells move with the edges. -/
theorem insideAt_translate (rule : FillRule) (es : Array Edge) (dx dy ys u : Int) :
    insideAt rule (translateEdges es dx dy) (ys + dy * subUnit) (u + dx * subUnit) =
      insideAt rule es ys u := by
  unfold insideAt
  rw [winding_translate, hasRight_translate]

/-- Exact lengths move with the edges. -/
theorem lineLen_translate (es : Array Edge) (rule : FillRule) (dx dy ys x : Int) :
    lineLen (translateEdges es dx dy) rule (ys + dy * subUnit) (x + dx) =
      lineLen es rule ys x := by
  unfold lineLen
  apply natSum_congr
  intro k _
  have e : (x + dx) * subUnit + (k : Int) = (x * subUnit + k) + dx * subUnit := by
    unfold subUnit; omega
  rw [e, insideAt_translate]

/-- Areas move with the edges. -/
theorem area_translate (es : Array Edge) (rule : FillRule) (cfg : Config) (dx dy x y : Int) :
    area (translateEdges es dx dy) rule cfg (x + dx) (y + dy) = area es rule cfg x y := by
  unfold area
  apply natSum_congr
  intro j _
  rw [sampleY_add, lineLen_translate]

/-- **Translation (R-7).** Moving the edges and the clip by whole pixels moves the coverage:
pixel `(x + dx, y + dy)` of the moved shape has the coverage of pixel `(x, y)`. -/
theorem spec_translate (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config)
    (dx dy x y : Int) :
    spec (translateEdges es dx dy) rule (clip.translate ⟨dx, dy⟩) cfg (x + dx) (y + dy) =
      spec es rule clip cfg x y := by
  unfold spec
  have hc : (clip.translate ⟨dx, dy⟩).contains ⟨x + dx, y + dy⟩ ↔ clip.contains ⟨x, y⟩ := by
    simp only [GRect.translate, GRect.contains]; omega
  simp only [hc, area_translate]

/-! ### Pixel-aligned rectangles -/

/-- The four corners of `r` (pixels) in subpixel units, clockwise on screen (`rev = false`:
top-left, top-right, bottom-right, bottom-left) or counter-clockwise (`rev = true`). -/
def rectPoly (r : IRect) (rev : Bool) : Array FPt :=
  let p00 : FPt := ⟨r.x0 * subUnit, r.y0 * subUnit⟩
  let p10 : FPt := ⟨r.x1 * subUnit, r.y0 * subUnit⟩
  let p11 : FPt := ⟨r.x1 * subUnit, r.y1 * subUnit⟩
  let p01 : FPt := ⟨r.x0 * subUnit, r.y1 * subUnit⟩
  if rev then #[p00, p01, p11, p10] else #[p00, p10, p11, p01]

/-- The closed polygon through the corners of `r` (`polygonEdges`, as the stroker builds its
outlines). -/
def rectEdges (r : IRect) (rev : Bool) : Array Edge := polygonEdges (rectPoly r rev)

/-- The edges of a rectangle with `y0 < y1`: its two vertical sides, the leading one with
winding `+1`. -/
theorem rectEdges_eq (r : IRect) (rev : Bool) (h : r.y0 < r.y1) :
    rectEdges r rev =
      if rev then
        #[⟨r.x0 * subUnit, r.y0 * subUnit, r.x0 * subUnit, r.y1 * subUnit, 1⟩,
          ⟨r.x1 * subUnit, r.y0 * subUnit, r.x1 * subUnit, r.y1 * subUnit, -1⟩]
      else
        #[⟨r.x1 * subUnit, r.y0 * subUnit, r.x1 * subUnit, r.y1 * subUnit, 1⟩,
          ⟨r.x0 * subUnit, r.y0 * subUnit, r.x0 * subUnit, r.y1 * subUnit, -1⟩] := by
  have h1 : r.y0 * subUnit < r.y1 * subUnit := by unfold subUnit; omega
  have h2 : ¬ r.y1 * subUnit < r.y0 * subUnit := by unfold subUnit; omega
  cases rev <;>
    simp [rectEdges, rectPoly, polygonEdges, pushLine, h1, h2]

/-- Inside cells of the two vertical sides `x = a` and `x = b` (`a < b`) spanning
`[t, B)`, in either order: exactly the cells of `[a, b) × [t, B)`, under either rule. -/
theorem insideAt_vpair (rule : FillRule) (rev : Bool) (a b t B : Int) (hx : a < b)
    (ys u : Int) :
    insideAt rule (if rev then #[⟨a, t, a, B, 1⟩, ⟨b, t, b, B, -1⟩]
      else #[⟨b, t, b, B, 1⟩, ⟨a, t, a, B, -1⟩]) ys u =
      decide (t ≤ ys ∧ ys < B ∧ a ≤ u ∧ u < b) := by
  by_cases ht : t ≤ ys <;> by_cases hb : ys < B <;> by_cases h1 : a ≤ u <;>
    by_cases h2 : b ≤ u <;> cases rev <;> cases rule <;>
    simp [insideAt, winding, hasRight, windAt, crosses, Edge.xAt, inside, ht, hb, h1, h2] <;>
    omega

/-- Inside cells of a non-empty rectangle: exactly its subpixel cells. -/
theorem insideAt_rect (rule : FillRule) (r : IRect) (rev : Bool) (hx : r.x0 < r.x1)
    (hy : r.y0 < r.y1) (ys u : Int) :
    insideAt rule (rectEdges r rev) ys u =
      decide (r.y0 * subUnit ≤ ys ∧ ys < r.y1 * subUnit ∧ r.x0 * subUnit ≤ u ∧
        u < r.x1 * subUnit) := by
  rw [rectEdges_eq r rev hy]
  exact insideAt_vpair rule rev _ _ _ _ (by unfold subUnit; omega) ys u

/-- Exact length of a rectangle on a line: the full pixel width inside it, 0 outside. -/
theorem lineLen_rect (rule : FillRule) (r : IRect) (rev : Bool) (hx : r.x0 < r.x1)
    (hy : r.y0 < r.y1) (ys x : Int) :
    lineLen (rectEdges r rev) rule ys x =
      if r.y0 * subUnit ≤ ys ∧ ys < r.y1 * subUnit ∧ r.x0 ≤ x ∧ x < r.x1 then 256 else 0 := by
  unfold lineLen
  by_cases h : r.y0 * subUnit ≤ ys ∧ ys < r.y1 * subUnit ∧ r.x0 ≤ x ∧ x < r.x1
  · rw [Buf.ite_pos h]
    refine (natSum_congr (g := fun _ => 1) ?_).trans (natSum_const 1 256)
    intro k hk
    rw [insideAt_rect rule r rev hx hy]
    have : r.y0 * subUnit ≤ ys ∧ ys < r.y1 * subUnit ∧ r.x0 * subUnit ≤ x * subUnit + k ∧
        x * subUnit + k < r.x1 * subUnit := by
      unfold subUnit at h ⊢; omega
    simp [this]
  · rw [Buf.ite_neg h]
    refine (natSum_congr (g := fun _ => 0) ?_).trans (natSum_const 0 256)
    intro k hk
    rw [insideAt_rect rule r rev hx hy]
    have : ¬ (r.y0 * subUnit ≤ ys ∧ ys < r.y1 * subUnit ∧ r.x0 * subUnit ≤ x * subUnit + k ∧
        x * subUnit + k < r.x1 * subUnit) := by
      unfold subUnit at h ⊢; omega
    simp [this]

/-- Area of a rectangle in a pixel: `256·S` inside it, 0 outside. -/
theorem area_rect (rule : FillRule) (r : IRect) (rev : Bool) (hx : r.x0 < r.x1)
    (hy : r.y0 < r.y1) (cfg : Config) (x y : Int) :
    area (rectEdges r rev) rule cfg x y =
      if r.contains ⟨x, y⟩ then 256 * cfg.samples else 0 := by
  unfold area
  by_cases h : r.contains ⟨x, y⟩
  · rw [Buf.ite_pos h, Nat.mul_comm]
    refine (natSum_congr (g := fun _ => 256) ?_).trans (natSum_const 256 cfg.samples)
    intro j hj
    have hs := sampleY_bounds cfg.samples y j hj
    simp only [GRect.contains] at h
    rw [lineLen_rect rule r rev hx hy, Buf.ite_pos]
    unfold subUnit; omega
  · rw [Buf.ite_neg h]
    refine (natSum_congr (g := fun _ => 0) ?_).trans ((natSum_const 0 cfg.samples).trans
      (Nat.mul_zero _))
    intro j hj
    have hs := sampleY_bounds cfg.samples y j hj
    simp only [GRect.contains] at h
    rw [lineLen_rect rule r rev hx hy, Buf.ite_neg]
    unfold subUnit; omega

/-- **Pixel-aligned rectangles (R-7).** The polygon through the corners of a non-empty
pixel-aligned rectangle, in either orientation and under either rule, covers exactly its
pixels: 255 inside (and inside the clip), 0 elsewhere. -/
theorem spec_rect (rule : FillRule) (r clip : IRect) (rev : Bool) (hx : r.x0 < r.x1)
    (hy : r.y0 < r.y1) (cfg : Config) (x y : Int) :
    spec (rectEdges r rev) rule clip cfg x y =
      if clip.contains ⟨x, y⟩ ∧ r.contains ⟨x, y⟩ then 255 else 0 := by
  unfold spec
  rw [area_rect rule r rev hx hy]
  by_cases hc : clip.contains ⟨x, y⟩ <;> by_cases hr : r.contains ⟨x, y⟩ <;>
    simp only [hc, hr, ite_true, ite_false, and_true, and_false]
  · exact covByte_full _ cfg.one_le_samples
  · exact covByte_zero _ cfg.one_le_samples

end Coverage

end Raster

end LeanGtk
