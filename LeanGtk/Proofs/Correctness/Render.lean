import LeanGtk.Spec.Correctness.Render

/-! # Proofs of reference rendering (Plan.md §4.3 R-0, R-1) -/

namespace LeanGtk.Proofs

/-- From the byte invariant of the clipped row and pixel loops. -/
theorem render_eq_denote : Spec.render_eq_denote := LeanGtk.render_eq_denote

/-- Specialise the renderer equation to a pixel outside the clip. -/
theorem render_outside_clip : Spec.render_outside_clip := LeanGtk.render_outside_clip

/-- Both loops preserve dimensions and replace only whole premultiplied pixels. -/
theorem render_preserves_surface : Spec.render_preserves_surface :=
  fun d clip s => ⟨render_w d clip s, render_h d clip s, render_premul d clip⟩

end LeanGtk.Proofs
