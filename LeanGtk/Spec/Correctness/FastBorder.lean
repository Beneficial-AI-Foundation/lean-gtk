import LeanGtk.Graphics.Fast.Border

/-! # Combined inward border coverage (Plan.md §4.3 R-6, R-7, §8.4 P-1) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Two painted intervals combine to the exact even-odd subpixel length
before rounding, including tied crossing positions and thin holes (R-7, P-1). -/
def fast_border_width : Prop :=
  ∀ es ys bands, FastBorder.line? es ys = some bands →
    ∀ x, bands.width x = Raster.Coverage.lineLen es .evenOdd ys x

/-- PRIMARY SPEC
Analytic rows combined with the fallback produce exactly the reference
even-odd mask, including all bytes, dimensions and the clipped origin for
any input edges and sampling configuration (R-7, P-1). -/
def fast_border_fill : Prop :=
  ∀ es clip cfg, FastBorder.fill es clip cfg = Raster.fill es .evenOdd clip cfg

/-- PRIMARY SPEC
Sampling the guarded border mask and compositing its paint produces
the exact display-list colour throughout the window, including empty
rectangles, nonpositive widths and collapsed insets (R-6, R-7, P-1). -/
def fast_border_draw : Prop :=
  ∀ r radius width paint (clip : IRect) (p : Px) dst, clip.contains ⟨p.1,p.2⟩ →
    over₈ ((DisplayList.samplePaint Aff.id p paint).modulate
      ((FastBorder.border r radius width clip).get p.1 p.2)) dst =
      ⟦DisplayList.border r radius width paint⟧ p dst

end LeanGtk.Spec
