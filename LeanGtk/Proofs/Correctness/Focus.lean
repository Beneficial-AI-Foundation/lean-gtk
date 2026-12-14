import LeanGtk.Spec.Correctness.Focus

/-! # Focus validity and keyboard accessibility (Plan.md §4.6 H-5) -/

namespace LeanGtk.Proofs

/-- Two observations of a valid window owner identify the same eligible node. -/
theorem focus_ownership : Spec.focus_ownership := by
  intro μ lim root accept s
  refine ⟨Focus.Scope.mem_ofTree root accept, ?_⟩
  intro x hx a b ha hb
  exact ⟨Option.some.inj (ha.symm.trans hb), hx a ha⟩

/-- Every operation checks the current scope, even with an invalid prior owner. -/
theorem focus_repair : Spec.focus_repair := by
  intro s x
  have valid (y : Focus.State) : s.Valid (s.repair y) :=
    fun id h => ((s.repair_some y id).mp h).2
  exact ⟨s.repair_some x, valid x, fun id => valid (some id), s.valid_next x, s.valid_prev x⟩

/-- Modular traversal and its inverse cover the full set of eligible identities. -/
theorem focus_cycle : Spec.focus_cycle := by
  intro s
  refine ⟨s.nodup, s.steps_at, ?_⟩
  intro a ha
  exact ⟨(s.inverses a ha).1, (s.inverses a ha).2, s.enters a ha, fun b => s.reaches a b ha⟩

end LeanGtk.Proofs
