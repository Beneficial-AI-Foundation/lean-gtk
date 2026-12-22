import LeanGtk.Graphics.Fast.Rounded

/-! # Analytic rounded coverage (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Each analytic sample interval contributes exactly the number of inside
subpixel cells in a pixel, for either fill rule (R-7, P-1). -/
def fast_rounded_width : Prop :=
  ∀ es rule ys span, FastRounded.line? es rule ys = some span →
    ∀ x, span.width x = Raster.Coverage.lineLen es rule ys x

/-- PRIMARY SPEC
A mask assembled from analytic rows and reference fallback rows preserves
the complete reference mask, including its cropped origin and dimensions,
for every edge array, rule, window and configuration (R-7, P-1). -/
def fast_rounded_fill : Prop :=
  ∀ es rule clip cfg, FastRounded.fill es rule clip cfg = Raster.fill es rule clip cfg

/-- PRIMARY SPEC
The rounded rectangle specialization preserves coverage of the flattened
cubic corners and straight portions for arbitrary radii and clips (R-7, P-1). -/
def fast_rounded : Prop :=
  ∀ r radius clip cfg, FastRounded.rounded r radius clip cfg =
    Raster.fill (DisplayList.edges cfg Aff.id (Path.ofRoundedRect r radius)) .nonzero clip cfg

end LeanGtk.Spec
