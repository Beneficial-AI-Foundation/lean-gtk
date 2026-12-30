import LeanGtk.Spec.Correctness.Rope

/-! # Persistent piece-table simulation (Plan.md §4.4 T-3, §8.4 P-2) -/

namespace LeanGtk.Proofs

/-- A successful update returns a value carrying the same invariants as creation. -/
theorem rope_valid : Spec.rope_valid := by
  intro lim r
  refine ⟨r.abs.valid,?_⟩
  cases r with
  | contextual b => exact b.valid
  | table t =>
    exact ⟨Rope.length_eq t,Rope.size_eq t,String.toList_ofList,fun p _ => ⟨p.pos,p.fits⟩⟩

/-- Singleton splices and full re-segmentation agree with every editing command. -/
theorem rope_simulation : Spec.rope_simulation := by
  intro lim
  exact ⟨Rope.ofString_eq lim,Rope.ofBuffer_eq,fun r => ⟨Rope.ofBuffer_eq _,Rope.apply_eq r⟩⟩

/-- Simulation composes across any sequence of changes of representation. -/
theorem rope_history : Spec.rope_history := by
  intro lim r edits
  exact Rope.applyAll_eq r edits

/-- No piece is empty. -/
theorem rope_pieces_bounded : Spec.rope_pieces_bounded := by
  intro lim t
  refine ⟨?_,t.fits⟩
  rw [← t.count]
  exact Rope.pieces_length _

end LeanGtk.Proofs
