import LeanGtk.Spec.Correctness.OutlineInt

/-! # Proofs for glyph outlines in integers (Plan.md §3.5, §4.4 T-5, §4.12 P-1; task 19.15) -/

namespace LeanGtk.Proofs.OutlineInt

/-- Every contour gives the commands of the reference. -/
theorem contourSegs_exact : Spec.OutlineInt.contourSegs_exact := fun c =>
  (congrFun Sfnt.Glyf.OutlineInt.contourSegs_eq_fast c).symm

/-- Every implied point is the reference's midpoint. -/
theorem mid_exact : Spec.OutlineInt.mid_exact := Sfnt.Glyf.OutlineInt.mid_eq

/-- Every half is the rational quotient. -/
theorem half_exact : Spec.OutlineInt.half_exact := Sfnt.Glyf.OutlineInt.half_eq

end LeanGtk.Proofs.OutlineInt
