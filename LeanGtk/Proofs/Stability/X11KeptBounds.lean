import LeanGtk.Spec.Stability.X11KeptBounds

/-! # Proofs of `Spec/Stability/X11KeptBounds` (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

/-- Every session of a run comes from a setup reply, and each table from a decoded reply. -/
theorem x11_tables_bounded : Spec.x11_tables_bounded := by
  intro σ μ ε ρ lim s t reports opened run live wire present
  have start : RandR.Link.Consistent s := by
    intro _ w found
    rw [(Staging.blank opened).2] at found
    contradiction
  exact (RandR.Link.turns_consistent start run live wire present).1.tables

private theorem sum_le {n : Nat} : ∀ l : List ByteArray, (∀ b ∈ l, b.size ≤ n) → (l.map (·.size)).sum ≤ l.length*n
  | [],_ => Nat.zero_le _
  | b :: l,h => by
    have here := h b (.head _)
    have rest := sum_le l fun c mem => h c (.tail _ mem)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The parts are bounded by their types. -/
theorem x11_contents_bounded : Spec.x11_contents_bounded := by
  intro lim wire
  have a := wire.selections.contents_few
  have b := wire.client.peers.contents_few
  have c := wire.drops.contents_few
  have few : (Spec.x11Contents wire).length ≤ 8 := by
    simp only [Spec.x11Contents,List.length_append]; omega
  have small : ∀ x ∈ Spec.x11Contents wire, x.size ≤ lim.clipboard := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (List.mem_append.mp mem).elim (a.2 x) (b.2 x)
    · exact c.2 x mem
  exact ⟨few,small,Nat.le_trans (sum_le _ small) (Nat.mul_le_mul_right _ few)⟩

/-- The bounds are part of the two states. -/
theorem x11_drop_windows_bounded : Spec.x11_drop_windows_bounded :=
  fun _ wire => ⟨wire.drops.advertised_le,wire.client.xdnd.targets_le⟩

/-- A run changes the cursors by a history, in which each shape has one place. -/
theorem x11_cursors_bounded : Spec.x11_cursors_bounded := by
  intro σ μ ε ρ lim s t reports opened run
  obtain ⟨_,history,_,few⟩ := run.points
  rw [opened.pointer] at history few
  have one := history.cursors
  exact ⟨one.1,one.2,few (Nat.zero_le _)⟩

/-- The bounds are part of the adapter. -/
theorem x11_input_method_bounded : Spec.x11_input_method_bounded :=
  fun _ _ _ _ _ _ ime _ => ⟨ime.undecided_le,ime.undelivered_le⟩

end LeanGtk.Proofs
