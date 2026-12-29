import LeanGtk.Proofs.Stability.TreeDepth
import LeanGtk.Spec.Stability.Recursion

/-! # Proofs of the bounds on other recursion (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs

/-! ## What an application does with a view before it is checked -/

/-- The check reads only what the map keeps. -/
theorem mapped_view_refused : Spec.mapped_view_refused := by
  intro μ ν f n
  have shape := n.mapMessages_shape f
  refine ⟨shape.1,shape.2,fun lim => ⟨n.mapMessages_validate f lim,fun over => ?_⟩⟩
  have over : ¬Nested.Fits lim (n.mapMessages f) := by
    simpa only [Nested.Fits,shape.1,shape.2] using over
  obtain ⟨k,actual,most,_,refused⟩ := (deep_tree_refused lim (n.mapMessages f)).2.1 over
  refine ⟨k,actual,most,fun old => ?_⟩
  rw [show View.map f (.emit n) = .emit (n.mapMessages f) by simp [View.map,ViewM.emit,ViewM.nodes]]
  exact refused old

/-- Each loop is proved next to its definition. -/
theorem unchecked_walks : Spec.unchecked_walks :=
  ⟨fun s make a => Walk.run_eq s make a,fun _ _ => by rw [Node.mapMessages_eq_mapWalk],
    fun _ _ => by rw [Node.propagate_eq_propagateWalk],
    fun _ _ _ _ _ => by rw [OutlineGroup.rows_eq_rowsWalk]⟩

/-- Each entry is visited at most once. -/
theorem outline_rows_bounded : Spec.outline_rows_bounded := OutlineGroup.rows_size

/-- The instances run the state monad on the array of nodes. -/
theorem builder_loops : Spec.builder_loops := ⟨ViewM.forIn_list,ViewM.forIn_array,ViewM.forIn_range⟩

end LeanGtk.Proofs
