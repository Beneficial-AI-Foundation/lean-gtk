import LeanGtk.Spec.Correctness.MacAxLate

/-! # Accessibility actions of an older tree on macOS (Plan.md §4.1 S-7, §4.10 B-6; docs/menu-choice-plan.md §5.6) -/

namespace LeanGtk.Proofs
open Mac Mac.Backend

/-- An action of an older tree is carried out on the same view or refused once (S-7, B-6). -/
theorem mac_ax_late : Spec.mac_ax_late := by
  intro σ μ ε ρ lim s b reader ready action
  refine ⟨fun q read old => ⟨fun d found => ?_,fun gone => ?_,fun e failed => ?_⟩,fun q read now => ?_,
    fun e bad => step_action_malformed s b e ready reader action bad⟩
  · have turn := step_action s b q ready reader action read
    rw [found] at turn
    dsimp only at turn
    refine ⟨turn,fun r h => s.act_refused d ready r (turn ▸ h),?_⟩
    obtain ⟨q',root,id,reply,animation,read',_,view,_,_,tree,done,same⟩ := s.tree.late_some _ _ _ found
    cases read.symm.trans read'
    refine ⟨root,id,reply,animation,view,tree,done,?_⟩
    cases d with
    | message p => exact same
    | focus i => exact same.1
  · have turn := step_action s b q ready reader action read
    rw [gone] at turn
    refine ⟨?_,turn⟩
    simp only [Ax.Snapshot.late,read,old,bind,Except.bind,pure,Except.pure,↓reduceIte] at gone
    split at gone
    · simp_all
    · split at gone <;> exact nomatch gone
  · have turn := step_action s b q ready reader action read
    rw [failed] at turn
    simpa only [old,↓reduceIte] using turn
  · have turn := step_action s b q ready reader action read
    have same : s.tree.late s.runtime b = s.tree.current s.runtime b := by
      simp only [Ax.Snapshot.late,Ax.Snapshot.current,read,now,bind,Except.bind,↓reduceIte]
    have found : s.tree.current s.runtime b ≠ .ok none := by
      simp only [Ax.Snapshot.current,read,now,bind,Except.bind,↓reduceIte,Functor.map,Except.map]
      split <;> simp
    rw [same] at turn
    cases h : s.tree.current s.runtime b with
    | error e => rw [h] at turn; exact .inr ⟨e,rfl,by simpa only [now,↓reduceIte] using turn⟩
    | ok x =>
      cases x with
      | none => exact absurd h found
      | some d => rw [h] at turn; exact .inl ⟨d,rfl,turn⟩

end LeanGtk.Proofs
