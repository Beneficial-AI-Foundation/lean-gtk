import LeanGtk.Spec.Correctness.FastBlend

/-! # Exact packed blending (Plan.md §4.3 R-6, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- Both lanes round independently for every pair of premultiplied colours. -/
theorem fast_blend_packed : Spec.fast_blend_packed :=
  funext fun s => funext (Blend.packed_eq s)

/-- Each shortcut and the remaining packed case agree with the reference. -/
theorem fast_blend_over : Spec.fast_blend_over :=
  funext fun s => funext (Blend.over_eq s)

end LeanGtk.Proofs
