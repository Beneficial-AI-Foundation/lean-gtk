import LeanGtk.Spec.Correctness.WinUia

/-! # Accessibility on Windows (Plan.md §4.9 X-1, X-8, §4.10 B-9) -/

namespace LeanGtk.Proofs
open Win Win.Loop

/-- No tree without a question. -/
theorem win_uia_asked : Spec.win_uia_asked :=
  ⟨fun _ _ _ _ _ _ s t tree next h => (s.plan_publish t tree next h).1,
   fun _ _ _ s rt published h => by simp [Uia.State.follow, h, pure, Except.pure]⟩

private theorem cleared (lim : Limits) (s n : Uia.State lim) (h : s.clear = .ok n) :
    n.shown = false ∧ ∀ tree, n.publication = some tree → tree.rows = #[] := by
  simp only [Uia.State.clear, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; simp_all; done)
    | (cases h; refine ⟨rfl, fun tree e => ?_⟩; cases e; rfl)

/-- A new picture has a new tree. -/
theorem win_uia_fresh : Spec.win_uia_fresh := by
  refine ⟨?_, fun σ μ lim s n rt broken wanted blank h => ?_⟩
  rotate_left
  · simp only [Uia.State.follow, wanted, blank, Bool.not_true, Bool.false_eq_true, Bool.not_false,
      Bool.and_self, Option.isNone_none, Bool.or_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    split at h
    · contradiction
    · rename_i clear; cases h; exact cleared lim s n clear
  intro σ μ lim s n rt broken wanted closed closing front h
  have shown : rt.front.isNone = false := by cases f : rt.front <;> simp_all
  simp only [Uia.State.follow, wanted, closed, closing, shown, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.or_self, Bool.and_false, Bool.false_and, bind, Except.bind, pure, Except.pure] at h
  split at h
  next snapshot tree made => cases h; exact .inl ⟨rfl, rfl, tree, made, rfl⟩
  next e made =>
    split at h
    next => contradiction
    next c clear => cases h; exact .inr ⟨rfl, cleared lim s n clear⟩

/-- Actions are those of the policy. -/
theorem win_uia_actions : Spec.win_uia_actions := by
  intro σ μ lim s rt bytes d h
  unfold Uia.State.action at h
  split at h
  next => cases d <;> exact s.snapshot.late_some rt bytes _ h
  next =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> cases h

end LeanGtk.Proofs
