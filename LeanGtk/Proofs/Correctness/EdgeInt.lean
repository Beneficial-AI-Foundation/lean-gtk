import LeanGtk.Spec.Correctness.EdgeInt

/-! # Proofs for snapped edges in integers (Plan.md §4.1 G-4, §4.2 G-3, §4.12 P-1; task 19.13) -/

namespace LeanGtk.Proofs.EdgeInt

/-- Every edge agrees with the rational reference. -/
theorem edge_exact : Spec.EdgeInt.edge_exact := fun s x =>
  (congrFun (congrFun LeanGtk.EdgeInt.edge_eq_fast s) x).symm

/-- Every nearest length agrees with the reference. -/
theorem ofRat_exact : Spec.EdgeInt.ofRat_exact := fun q =>
  (congrFun LeanGtk.EdgeInt.ofRat_eq_fast q).symm

/-- Every rounding agrees with the reference. -/
theorem roundHalf_exact : Spec.EdgeInt.roundHalf_exact := fun q =>
  (congrFun LeanGtk.EdgeInt.roundHalf_eq_fast q).symm

/-- Rounding only depends on the value. -/
theorem rounding_representation : Spec.EdgeInt.rounding_representation := fun _ _ _ hd h =>
  LeanGtk.EdgeInt.roundHalf_of_eq hd h

end LeanGtk.Proofs.EdgeInt
