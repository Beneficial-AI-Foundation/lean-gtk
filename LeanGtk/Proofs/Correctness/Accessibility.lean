import LeanGtk.Spec.Correctness.Accessibility

/-! # Accessibility agrees with the installed layout (Plan.md §4.9 X-1, X-3, X-4) -/

namespace LeanGtk.Proofs

/-- The projection and the focus scope both preserve traversal order. -/
theorem accessibility_order : Spec.accessibility_order := by
  intro μ lim root focus policy
  obtain ⟨id,len,ids,entry⟩ := A11y.order root focus policy
  refine ⟨id,len,ids,?_,entry,?_⟩
  · simp only [A11y.derive,Focus.Scope.ofTree,Focus.Scope.ofEntries,List.map_map]
    rfl
  · intro i t ht
    refine ⟨A11y.describe focus policy t,?_,rfl,rfl⟩
    rw [entry,show (A11y.nodes root)[i]? = some t from ht]
    rfl

/-- Geometry is copied from the precise placed occurrence. -/
theorem accessibility_geometry : Spec.accessibility_geometry := by
  intro μ lim root focus policy i t e ht he
  rw [(A11y.order root focus policy).2.2.2 i,show (A11y.nodes root)[i]? = some t from ht] at he
  cases he
  exact ⟨rfl,rfl⟩

/-- Current presentation state and the supplied focus determine all flags. -/
theorem accessibility_state : Spec.accessibility_state := by
  intro μ lim root focus policy i t e ht he
  rw [(A11y.order root focus policy).2.2.2 i,show (A11y.nodes root)[i]? = some t from ht] at he
  cases he
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,beq_iff_eq⟩

/-- Successful requests agree with their advertised capability and live handler. -/
theorem accessibility_actions : Spec.accessibility_actions := by
  intro μ lim root id a policy reply
  cases a <;> exact A11y.perform_ok root id _ policy reply

end LeanGtk.Proofs
