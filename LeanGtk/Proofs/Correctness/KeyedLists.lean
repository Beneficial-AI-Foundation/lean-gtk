import LeanGtk.Spec.Correctness.KeyedLists

/-! # Keyed resolution and duplicate fallback (Plan.md §4.7 V-3) -/

namespace LeanGtk.Proofs

/-- Membership and unique keys suffice, without any relation between the indices. -/
theorem keyed_keep : Spec.keyed_keep := by
  intro μ old v p r child j k ho hn hm hr hj hk hi
  have hid : r.id = child.idAt (p.child j (some k)) := by
    rw [hi,Node.identity,hk]; rfl
  rw [Reconcile.atPath_child,hj,Option.map_some,
    Keyed.resolve_keep _ _ _ _ j k ho hn hm hr hk]
  refine ⟨_,rfl,?_,?_,?_⟩
  · rw [hid]; rfl
  · rw [Reconcile.atPath_id,hid]
  · rw [Reconcile.atPath_state]
    simp [Reconcile.nextState,hid]

/-- Duplicate detection controls both the warning and positional fallback. -/
theorem keyed_duplicate : Spec.keyed_duplicate := by
  intro μ old v p h
  cases hd : Keyed.duplicate? v.children with
  | none => exact (h ((Keyed.duplicate_none _).mp hd)).elim
  | some k =>
    refine ⟨k,rfl,Keyed.diagnostic_mem _ _ ?_,?_⟩
    · rw [Keyed.conflict_atPath,hd]; rfl
    · intro i n; simp [Keyed.resolve,hd]

end LeanGtk.Proofs
