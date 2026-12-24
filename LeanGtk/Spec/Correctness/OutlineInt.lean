import LeanGtk.Text.Font.Outline

/-! # Glyph outlines in integers (Plan.md §3.5, §4.4 T-5, §4.12 P-1; task 19.15) -/

namespace LeanGtk.Spec
namespace OutlineInt

open Sfnt Sfnt.Glyf

/-- PRIMARY SPEC (P-1, T-5): the drawing commands of a glyph contour, computed with integer
midpoints in one pass, are exactly those of the rational reference: same commands, same order,
same fractions. This holds for every contour, also an empty one, one without a point on the
curve, and one with coordinates of any size. -/
def contourSegs_exact : Prop :=
  ∀ c : Contour, Sfnt.Glyf.OutlineInt.contourSegs c = Sfnt.Glyf.contourSegs c

/-- SECONDARY SPEC (P-1): the point implied between two neighbouring control points is the exact
midpoint of the reference. -/
def mid_exact : Prop :=
  ∀ p q : Glyf.Point, Sfnt.Glyf.OutlineInt.mid p q = midPt p.toPt q.toPt

/-- SECONDARY SPEC (P-1): testing whether an integer is even gives its half as a fraction in
lowest terms, without computing a greatest common divisor. -/
def half_exact : Prop :=
  ∀ n : Int, Sfnt.Glyf.OutlineInt.half n = (n : Rat) / 2

end OutlineInt
end LeanGtk.Spec
