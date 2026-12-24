import LeanGtk.Spec.Correctness.PathInt

/-! # Proofs for paths to device paths in integers (Plan.md §4.2 G-5, §4.12 P-1; task 19.12) -/

namespace LeanGtk.Proofs.PathInt

/-- Every segment agrees with the rational reference. -/
theorem ofPath_exact : Spec.PathInt.ofPath_exact := fun lim t p =>
  (congrFun (congrFun (congrFun Raster.PathInt.ofPath_eq_fast lim) t) p).symm

/-- Every edge agrees with the reference flattener. -/
theorem flattenPath_exact : Spec.PathInt.flattenPath_exact := fun cfg clip t p =>
  (congrFun (congrFun (congrFun (congrFun Raster.PathInt.flattenPath_eq_fast cfg) clip) t) p).symm

/-- Rounding only depends on the value. -/
theorem rounding_representation : Spec.PathInt.rounding_representation := fun _ _ _ hd h =>
  Raster.PathInt.toSub_of_eq hd h

/-- The shared coordinates are the reference ones. -/
theorem ofRoundedRect_exact : Spec.PathInt.ofRoundedRect_exact := fun r radius =>
  (congrFun (congrFun Raster.PathInt.ofRoundedRect_eq_fast r) radius).symm

/-- The shortcut returns the product. -/
theorem mulId_exact : Spec.PathInt.mulId_exact := fun m n =>
  (congrFun (congrFun Raster.PathInt.mul_eq_mulId m) n).symm

end LeanGtk.Proofs.PathInt
