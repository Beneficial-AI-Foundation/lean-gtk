import LeanGtk.Spec.Correctness.Grapheme

/-! # Extended grapheme cluster partition proof (Plan.md §4.4 T-2) -/

namespace LeanGtk.Proofs

/-- Each step starts a singleton cluster or extends the previous one by exactly one scalar. -/
theorem grapheme_partition : Spec.grapheme_partition := Grapheme.partition

end LeanGtk.Proofs
