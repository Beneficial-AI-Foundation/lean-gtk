import LeanGtk.Spec.Stability.FontMetrics

/-! # Font metric count and string interval proofs (Plan.md §4.4 T-5) -/

namespace LeanGtk.Proofs

open Sfnt

/-- Combine checked counts with the reused final advance and glyph index bounds. -/
theorem font_metric_count : Spec.font_metric_count :=
  fun _ m => ⟨m.count, m.range, m.bearingCount, m.metric_exists,
    fun _ _ h => Metrics.advanceOfGlyph_lt h⟩

/-- Both storage layouts leave room for a signed 16-bit bearing. -/
theorem font_bearing_bounds : Spec.font_bearing_bounds :=
  fun _ _ _ _ => bearingOffset_bounds

/-- A name table stores only checked spans for names and language tags. -/
theorem font_name_bounds : Spec.font_name_bounds :=
  fun t => ⟨t.counts, fun r _ => ⟨r.span.inBounds, NameSpan.extract_size _ _⟩,
    fun s _ => ⟨s.inBounds, NameSpan.extract_size _ _⟩⟩

end LeanGtk.Proofs
