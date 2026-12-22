import LeanGtk.Spec.Correctness.FastImage

/-! # Integer zoom by replication (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- The two replication loops preserve every channel of the reference. -/
theorem fast_image_scale_nearest : LeanGtk.Spec.fast_image_scale_nearest :=
  Image.Fast.scaleNearest_eq

end LeanGtk.Proofs
