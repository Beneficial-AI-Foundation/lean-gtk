import LeanGtk.Spec.Correctness.Bindings

/-! # Lawful model updates and checked binding paths (Plan.md §4.7 V-4) -/

namespace LeanGtk.Proofs

/-- Each edit of a lens-backed binding uses the model at dispatch time (V-4). -/
theorem binding_laws : Spec.binding_laws := by
  intro σ α l h shown s v w
  exact ⟨h.get_set s v, h.set_get s, h.set_set s w v⟩

/-- Fields and reversible presentation changes are lens composition (V-4). -/
theorem binding_composition : Spec.binding_composition := by
  intro σ α β b h
  exact ⟨fun l _ => ⟨Binding.lens_field b l, Binding.lawful_field b l⟩, Binding.lawful_map b⟩

/-- The checked edit algebra supplies a total lens on each present domain (V-4). -/
theorem binding_checked : Spec.binding_checked := by
  intro σ α
  constructor
  · intro b h i
    exact ⟨Binding.read_index b i, Binding.lawful_index b i, inferInstance⟩
  · intro b h
    exact ⟨Binding.read_some b, Binding.lawful_some b, inferInstance⟩

/-- Missing values provide no setter to run (V-4). -/
theorem binding_missing : Spec.binding_missing := by
  intro σ α b shown s v editor he hn
  cases h : Binding.read? b shown <;> simp [Binding.current?, h] at he
  subst editor
  exact Binding.write_missing b v s hn

end LeanGtk.Proofs
