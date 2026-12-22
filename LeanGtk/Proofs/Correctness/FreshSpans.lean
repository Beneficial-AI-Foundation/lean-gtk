import LeanGtk.Spec.Correctness.FreshSpans

/-! # Certified span inputs (Plan.md §4.3 R-1, R-6, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- A transparent normalization pass leaves premultiplied bytes unchanged. -/
theorem premul_spans : Spec.premul_spans := Spans.renderPremul_eq

/-- A solid canvas supplies the premultiplication proof for every clear colour. -/
theorem fresh_spans : Spec.fresh_spans := Spans.renderFresh_eq

end LeanGtk.Proofs
