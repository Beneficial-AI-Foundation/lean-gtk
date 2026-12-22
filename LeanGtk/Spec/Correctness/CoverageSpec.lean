import LeanGtk.Graphics.Coverage

/-!
# The coverage specification and its corollaries (Plan.md §3.5, §4.3 R-7)

Statements about the coverage specification `Raster.Coverage.spec` of
`Graphics/Coverage.lean`: for a device pixel `(x, y)`, the polygon edges `es` (subpixel units,
1/256 pixel), a fill rule and a clip rectangle, the mean over the `S = cfg.samples` sample
lines of the exact length of the inside set within the pixel (`Coverage.lineLen`; edges
half-open, crossings at whole subpixels), summed as `Coverage.area`, rounded to `0 … 255`.
That the scanline filler equals this specification for every pixel is task 2.3's theorem.

The corollaries below are about exact areas (the quantities before rounding) and about the
rounded byte where rounding allows an exact statement.
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage

/-- PRIMARY SPEC
Coverage is the rounded mean exact length and lies in 0…255 (R-7): for every polygon, fill
rule, clip, configuration and pixel, the accumulated exact length over the `S` sample lines
is at most `256·S` (a full pixel on every line), and the coverage byte is
`roundHalf (255 · area / (256 · S))` inside the clip — a value between 0 and 255 reached
without clamping — and 0 outside it. -/
def coverage_in_range : Prop :=
  ∀ (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (x y : Int),
    area es rule cfg x y ≤ 256 * cfg.samples ∧
    ((spec es rule clip cfg x y).toNat : Int) =
      (if clip.contains ⟨x, y⟩ then
        roundHalf (255 * (area es rule cfg x y : Rat) / (256 * (cfg.samples : Rat)))
      else 0) ∧
    0 ≤ roundHalf (255 * (area es rule cfg x y : Rat) / (256 * (cfg.samples : Rat))) ∧
    roundHalf (255 * (area es rule cfg x y : Rat) / (256 * (cfg.samples : Rat))) ≤ 255

/-- PRIMARY SPEC
A pixel-aligned rectangle covers exactly its pixels (R-7): the closed polygon through the
four corners of a non-empty rectangle with whole-pixel corners, traversed in either
direction, filled with either rule (non-zero or even-odd), has coverage 255 at every pixel of
the rectangle inside the clip and 0 at every other pixel. -/
def coverage_rect_exact : Prop :=
  ∀ (r clip : IRect) (rev : Bool) (rule : FillRule) (cfg : Config) (x y : Int),
    r.x0 < r.x1 → r.y0 < r.y1 →
    spec (rectEdges r rev) rule clip cfg x y =
      if clip.contains ⟨x, y⟩ ∧ r.contains ⟨x, y⟩ then 255 else 0

/-- PRIMARY SPEC
Shapes with disjoint interiors that share an edge add up exactly (R-7). Suppose that on every
sample line of a pixel row both edge lists are closed (the windings of the edges crossing the
line sum to 0) and no subpixel cell has a non-zero winding number in both (a shared edge
gives both shapes the same crossing). Then, for either fill rule and every pixel of the row:
the exact inside length of the union (edge lists concatenated) on each sample line is the sum
of the two lengths, so the accumulated areas add up; the two areas together are at most a
full pixel (no double blend); where they fill the pixel together the union has coverage 255
inside the clip (no seam); and because each coverage byte is rounded separately, the union's
byte is within 1 of the sum of the two bytes (not always equal to it). -/
def coverage_disjoint_areas_add : Prop :=
  ∀ (es₁ es₂ : Array Edge) (rule : FillRule) (cfg : Config) (clip : IRect) (x y : Int),
    (∀ j, j < cfg.samples → DisjointOn es₁ es₂ (sampleY cfg.samples y j)) →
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
      (spec (es₁ ++ es₂) rule clip cfg x y).toNat + 1

/-- PRIMARY SPEC
Translating a shape by whole pixels translates its coverage (R-7): moving every edge and the
clip by `dx` pixels right and `dy` pixels down gives pixel `(x + dx, y + dy)` exactly the
coverage pixel `(x, y)` had before, for either fill rule. -/
def coverage_translate : Prop :=
  ∀ (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (dx dy x y : Int),
    spec (translateEdges es dx dy) rule (clip.translate ⟨dx, dy⟩) cfg (x + dx) (y + dy) =
      spec es rule clip cfg x y

end LeanGtk.Spec
