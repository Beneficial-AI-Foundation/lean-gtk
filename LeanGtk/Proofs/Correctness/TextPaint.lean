import LeanGtk.Spec.Correctness.TextPaint

/-! # Correctness of text rendering (Plan.md §4.3 R-9, §4.4 T-7) -/

namespace LeanGtk.Proofs

/-- The painter and line measurer consume the same rounded advances (T-7). -/
theorem text_paint_advance : Spec.text_paint_advance :=
  fun _ line size origin out _ => line.placeGlyphs_end size origin out

/-- The display-list bound encloses every changed pixel of text (T-7, R-9). -/
theorem text_ink_bounds : Spec.text_ink_bounds := by
  intro t
  refine ⟨t.bounds_eq, fun p h => ⟨fun dst => t.outside p dst h, ?_⟩⟩
  intro clip s
  rw [TextPaint.render, render_eq_denote]
  split
  · exact t.outside p _ h
  · rfl

/-- The mask path agrees with reference coverage and composition (R-9). -/
theorem text_mask_render : Spec.text_mask_render :=
  ⟨TextPaint.glyphMask_eq, TextPaint.renderMasks_eq⟩

end LeanGtk.Proofs
