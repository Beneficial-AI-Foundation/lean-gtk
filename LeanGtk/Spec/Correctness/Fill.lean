import LeanGtk.Graphics.Fill

/-!
# The scanline filler (Plan.md §4.3 R-7, §4.1 S-6; task 2.3)

Statements about the scanline filler `Raster.fill` of `Graphics/Fill.lean`: it equals the
coverage specification `Raster.Coverage.spec` of `Graphics/Coverage.lean` at every device
pixel (R-7), and its counted twin `Raster.fillCounted` computes the same mask within the work
bound of S-6. The work bound is a Stability property kept in this group because it is about
the same filler.
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage

/-- PRIMARY SPEC
The scanline filler computes exactly the coverage specification (R-7): for every polygon
(device edges in subpixel units), fill rule (non-zero or even-odd), clip rectangle,
configuration and device pixel `(x, y)` (absolute device coordinates), the coverage byte the
filler's mask holds for the pixel equals the specified coverage — the mean over the `S`
sample lines of the exact inside length, rounded to 0…255, and 0 outside the clip. Pixels
outside the mask read 0, and the specification is 0 there too. -/
def fill_eq_coverage_spec : Prop :=
  ∀ (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (x y : Int),
    (fill edges rule clip cfg).get x y = spec edges rule clip cfg x y

/-- PRIMARY SPEC
Bounded work for filling (S-6): the step-counted twin of the filler produces the same mask,
and for a mask `w` pixels wide and `h` rows high, `E` edges and `S` sample lines per pixel row
it counts at most `h · (S · E + w + 1)` steps; the mask is never wider or taller than the
clip. -/
def fill_work_bound : Prop :=
  ∀ (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config),
    (fillCounted edges rule clip cfg).1 = fill edges rule clip cfg ∧
    (fillCounted edges rule clip cfg).2 ≤
      (fill edges rule clip cfg).h *
        (cfg.samples * edges.size + (fill edges rule clip cfg).w + 1) ∧
    ((fill edges rule clip cfg).w : Int) ≤ max 0 (clip.x1 - clip.x0) ∧
    ((fill edges rule clip cfg).h : Int) ≤ max 0 (clip.y1 - clip.y0)

end LeanGtk.Spec
