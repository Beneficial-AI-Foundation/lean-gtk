import LeanGtk.Spec.Correctness.IncrementalPaintFrame

/-! # Retained tree paint across arbitrary edits (Plan.md §4.12 P-1/P-3, §8.4) -/

namespace LeanGtk.Proofs
open IncrementalPaint

/-- Each child refresh supplies the correct commands at the new inherited clip. -/
theorem paint_frame_refresh : Spec.paint_frame_refresh := refresh_eq

/-- Repeating the same ordered tree yields a hit at every child and its parent. -/
theorem paint_frame_hit : Spec.paint_frame_hit := by
  intro old t
  exact ⟨refresh_hit old t, refresh_again old t⟩

/-- Transfer exact command equality through both renderers. -/
theorem paint_frame_render : Spec.paint_frame_render := by
  intro old t clip s bg
  exact ⟨IncrementalPaint.render_eq old t clip s, by rw [refresh_eq]⟩

end LeanGtk.Proofs
