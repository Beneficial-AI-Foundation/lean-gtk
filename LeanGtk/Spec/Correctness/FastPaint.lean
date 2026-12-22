import LeanGtk.Graphics.Fast.Paint

/-! # Exact gradient tables (Plan.md §4.3, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
An exact fixed-point table provides the reference ramp at any signed
integer parameter for any sequence of quantized stops. Its size is zero
for constant ramps of at most one stop and 65537 otherwise (P-1). -/
def fast_paint_table : Prop :=
  ∀ xs : List (Int × Rgba),
    (FastPaint.table xs).colors.size = (if xs.length < 2 then 0 else 65537) ∧
    ∀ t, (FastPaint.table xs).lookup t = Gradient.ramp16 xs t

/-- PRIMARY SPEC
Preparing paint once and sampling it at a device pixel yields exactly
the colour requested by the display-list interpreter, including every
transform and arbitrary linear or radial gradient stops (P-1). -/
def fast_paint_sample : Prop :=
  ∀ t paint p, (FastPaint.prepare t paint).sample p = DisplayList.samplePaint t p paint

end LeanGtk.Spec
