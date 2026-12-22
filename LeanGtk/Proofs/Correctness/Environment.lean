import LeanGtk.Spec.Correctness.Environment

/-! # Propagation and nearest-binding proofs (Plan.md §4.7 V-7) -/

namespace LeanGtk.Proofs

/-- The nearest matching name shadows the arbitrary remaining suffix. -/
theorem environment_nearest : Spec.environment_nearest := by
  intro μ α inst k n e is bs hp
  refine ⟨⟨bs ++ e.bindings⟩, ?_, ?_, ?_⟩
  · rw [Node.propagate_locate,hp]; rfl
  · intro before after x h hn
    simp only [Env.read,h,List.lookup_append,hn,List.lookup_cons_self,Option.none_or,
      Storable.decode_encode]
  · intro hn
    simp only [Env.read,hn]

/-- The override is installed after all prior declarations on each root. -/
theorem environment_modifier : Spec.environment_modifier := by
  intro μ α β ia ib v e k x j
  refine ⟨ViewM.nodes_mapNodes _ _,v.environment_read e k x,?_⟩
  intro h n _
  rw [Node.propagate,Node.propagate]
  simp only [Node.environment_enter,Env.read_other _ _ _ _ h]

/-- Decoding is checked before use. -/
theorem environment_invalid : Spec.environment_invalid := by
  intro α inst k e v h hv
  simp [Env.read,h,hv]

end LeanGtk.Proofs
