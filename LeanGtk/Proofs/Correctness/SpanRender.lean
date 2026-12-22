import LeanGtk.Spec.Correctness.SpanRender

/-! # Span rendering (Plan.md §4.3 R-1, R-6, R-7, R-9, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- The span passes preserve every byte for every certified command compiler. -/
theorem span_render : Spec.span_render := Spans.renderWith_eq

end LeanGtk.Proofs
