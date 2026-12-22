import LeanGtk.Spec.Correctness.GridDraw

/-! # Prepared image draw correctness (Plan.md §4.3 R-2, R-8, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Solving both signed floor inequalities preserves the image domain. -/
theorem grid_draw_box : Spec.grid_draw_box := GridDraw.box_iff

/-- Grid sampling, compositing and device culling preserve the original command. -/
theorem grid_draw : Spec.grid_draw := GridDraw.compile_eq

end LeanGtk.Proofs
