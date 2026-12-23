import LeanGtk.Spec.Correctness.LayoutSession
import LeanGtk.Proofs.Correctness.Relayout

/-! # Placement sessions simulate repeated full layout (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace LeanGtk.Proofs
open LayoutSession

variable {μ : Type} {lim : Limits} {t : MeasuredTree μ lim} {capacity : Nat}

private theorem measure_valid (core : Core t.layoutEnv capacity) (prev : Option (Entry μ lim))
    (q : Request) (node : core.node = t.node)
    (good : ∀ e, prev = some e → e.result = reference t e.request) :
    (placeMiss t core prev q).Valid := by
  obtain ⟨pass,children⟩ := relayout_full core.rule core.children q.constraints
  unfold Core.node at node
  rw [node] at pass
  simp only [Session.Valid,placeMiss,Core.resize,Core.node,children,pass]
  exact ⟨node,rfl,good⟩

/-- Starting with cold children recovers the complete installed layout node. -/
theorem layoutSession_start : Spec.layoutSession_start := by
  intro μ lim t capacity q
  have node : (Core.start t.node t.layoutEnv capacity).node = t.node := by
    cases t.node
    simp [Core.start,Core.node,List.map_map,Function.comp_def,Relayout.Child.cold]
  have valid := measure_valid _ none q node (by simp)
  exact ⟨valid,rfl,valid.2.1⟩

/-- A hit moves a certified result to the front. A miss preserves the
current entry and reuses the certified child traversal. -/
theorem layoutSession_resize : Spec.layoutSession_resize := by
  intro μ lim t capacity s q valid
  have miss := measure_valid s.core (some s.current) q valid.1 (by simpa using valid.2.1)
  unfold Session.resize
  split
  · rename_i same
    exact ⟨valid,same,by rw [← same]; exact valid.2.1⟩
  split
  · rename_i e he
    split
    · rename_i same
      have hit := valid.2.2 e he
      exact ⟨⟨valid.1,hit,by simpa using valid.2.1⟩,same,by rw [← same]; exact hit⟩
    · exact ⟨miss,rfl,miss.2.1⟩
  · exact ⟨miss,rfl,miss.2.1⟩

/-- The two-entry policy keeps both endpoints of an alternating resize. -/
theorem layoutSession_repeat : Spec.layoutSession_repeat := by
  intro μ lim t capacity s q
  dsimp only
  unfold Session.resize
  split
  · simp
  · rename_i other
    split
    · split
      · rename_i matched
        simp [matched, Ne.symm other]
      · simp [placeMiss,Ne.symm other]
    · simp [placeMiss,Ne.symm other]

private theorem flags_eq {env : LayoutEnv} (cs : Array Constraints)
    (children : List (Relayout.Child env capacity)) (a : Relayout.Batch env capacity) :
    (children.foldl (Relayout.step cs) a).hits.toList = a.hits.toList ++
      (children.zipIdx a.batch.boxes.size).map fun (child,i) =>
        (child.cache.lookup (cs[i]?.getD .unbounded)).isSome := by
  induction children generalizing a with
  | nil => simp
  | cons child rest ih =>
    rw [List.foldl_cons,ih,List.zipIdx_cons]
    have hit (c : Constraints) : (child.cache.access c).hit = (child.cache.lookup c).isSome := by
      unfold LayoutCache.Bounded.access
      cases child.cache.lookup c <;> rfl
    simp [Relayout.step,hit]

/-- The fold uses the proposal at the next output index for each child. -/
theorem layoutSession_children : Spec.layoutSession_children := by
  intro μ lim t capacity s q current previous
  have miss : s.resize q = placeMiss t s.core (some s.current) q := by
    unfold Session.resize
    rw [ite_eq_right current]
    split
    · rename_i e h
      rw [ite_eq_right (previous e h)]
    · rfl
  dsimp only
  rw [miss]
  refine ⟨?_,rfl⟩
  simp only [placeMiss,Core.resize,Relayout.run,Option.some.injEq]
  simp [← Array.toList_inj,flags_eq]

end LeanGtk.Proofs
