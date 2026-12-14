import LeanGtk.Spec.Correctness.ViewMap

/-! # View map identity and composition (Plan.md §4.7 V-8) -/

namespace LeanGtk.Proofs

/-- Root arrays inherit the recursive message-mapping laws for nodes. -/
theorem view_map : Spec.view_map :=
  ⟨fun _ v => View.map_id v, fun _ _ _ f g v => View.map_comp f g v⟩

end LeanGtk.Proofs
