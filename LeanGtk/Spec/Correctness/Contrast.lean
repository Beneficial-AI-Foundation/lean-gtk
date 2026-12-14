import LeanGtk.Style.Contrast

/-! # WCAG contrast certificates (Plan.md §4.9 X-5, §5.5) -/

namespace LeanGtk.Spec

open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- PRIMARY SPEC
Every channel has a bracket of width at most one millionth. Its endpoints
enclose the exact fifth power prescribed by the sRGB transfer (X-5). -/
def wcag_channels : Prop :=
  WCAG.table.size = 256 ∧ ∀ c : UInt8,
    WCAG.lo c ^ 5 * WCAG.denominator c ≤ WCAG.numerator c ∧
    WCAG.numerator c ≤ WCAG.hi c ^ 5 * WCAG.denominator c ∧
    WCAG.hi c ≤ WCAG.lo c + 1 ∧ WCAG.hi c ≤ 1000000

/-- PRIMARY SPEC
The tabulated lower and upper luminances enclose the exact weighted sum for
any inverse sRGB transfer satisfying the nonnegative root equations. All
three values use the same units of 10⁻¹⁰ (X-5). -/
def wcag_luminance : Prop :=
  ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (f : UInt8 → R), WCAG.Exact f →
    ∀ c : Rgba, (WCAG.low c : R) ≤ WCAG.weighted f c ∧
      WCAG.weighted f c ≤ (WCAG.high c : R)

/-- PRIMARY SPEC
Every declared pair in every built-in palette passes the two-sided check.
For exact linear intensities, the resulting contrast reaches 4.5 for text
and 3 for large text and boundaries, regardless of polarity (X-5). -/
def theme_contrast : Prop :=
  ∀ (t : Theme) (pair : ColorPair), pair ∈ Theme.declaredPairs →
    let a := t.color pair.foreground
    let b := t.color pair.background
    (WCAG.twice pair.usage : Rat) / 2 = pair.usage.minimum ∧
    a.a = 255 ∧ b.a = 255 ∧ WCAG.passes a b pair.usage ∧
    ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
      [IsLinearOrder R] [OrderedRing R] (f : UInt8 → R), WCAG.Exact f →
      WCAG.Meets f a b pair.usage

end LeanGtk.Spec
