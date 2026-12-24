import LeanGtk.Graphics.FlattenClosed

/-! # Outlines made from paths are closed (Plan.md §4.3 R-7)

`coverage_disjoint_areas_add` is about polygons whose crossings cancel on each sample line.
These statements say that every polygon made from a path is of this kind.
-/

namespace LeanGtk.Spec

open LeanGtk.Raster LeanGtk.Raster.Coverage

/-- PRIMARY SPEC
The polygons made for filling and for stroking a path are closed: on every horizontal line the
windings of the edges that cross it sum to 0. This holds for every path, also one that is not
closed or does not begin with a move, and for every transform, clip window and stroke style
(R-7). -/
def path_outline_closed : Prop :=
  ∀ (cfg : Config) (t : Aff) (p : Path) (ys : Int),
    (∀ clip : IRect, lineWinding (flattenPath cfg clip t p) ys = 0) ∧
    (∀ style : StrokeStyle, lineWinding (Stroke.strokePath cfg t style p) ys = 0)

/-- PRIMARY SPEC
Two filled paths without a common interior add up. If on no sample line of a pixel row a
subpixel cell has a non-zero winding number in both outlines, then for every pixel of the row
the exact covered area of both outlines together is the sum of the two areas, and it is at most
the full pixel. Nothing has to be assumed about closed outlines (R-7). -/
def path_areas_add : Prop :=
  ∀ (cfg : Config) (clip : IRect) (t₁ t₂ : Aff) (p₁ p₂ : Path) (rule : FillRule) (x y : Int),
    let es₁ := flattenPath cfg clip t₁ p₁
    let es₂ := flattenPath cfg clip t₂ p₂
    (∀ j, j < cfg.samples → ∀ u, winding es₁ (sampleY cfg.samples y j) u = 0 ∨
      winding es₂ (sampleY cfg.samples y j) u = 0) →
    area (es₁ ++ es₂) rule cfg x y = area es₁ rule cfg x y + area es₂ rule cfg x y ∧
    area es₁ rule cfg x y + area es₂ rule cfg x y ≤ 256 * cfg.samples

end LeanGtk.Spec
