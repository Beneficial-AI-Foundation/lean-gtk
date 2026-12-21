import LeanGtk.Spec.Correctness.FastNearest

/-! # Nearest sampling coherence (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Per-axis floor equality and unchanged fallbacks cover the full sampler. -/
theorem fastNearest : Spec.fastNearest := FastNearest.sampleImageFast_eq

end LeanGtk.Proofs
