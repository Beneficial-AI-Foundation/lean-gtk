import LeanGtk.Spec.Correctness.Layers

/-! # Retained animation layers (Plan.md §4.3 R-6, R-7, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs

/-- Stationary damage or a translated edge certificate justifies each cached pixel. -/
theorem layers_hit : Spec.layers_hit := Layers.accepts_eq

/-- Replaying a clipped source over a premultiplied canvas preserves every byte. -/
theorem layers_composite : Spec.layers_composite := @Layers.Prepared.composite_eq

/-- Induction over the ordered draws preserves compositing and the remaining budget. -/
theorem layers_batch : Spec.layers_batch := Layers.render_eq

/-- Intersecting the render region with the root clip preserves the complete output. -/
theorem layers_paint : Spec.layers_paint := Layers.paint_eq

end LeanGtk.Proofs
