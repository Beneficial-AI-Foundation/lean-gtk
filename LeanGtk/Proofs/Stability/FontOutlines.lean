import LeanGtk.Spec.Stability.FontOutlines

/-! # Outline expansion safety (Plan.md §4.4 T-5) -/

namespace LeanGtk.Proofs

open Sfnt.Glyf

/-- The output checks identify the actual contour sum with the counted points. -/
theorem outline_bounds : Spec.outline_bounds := by
  intro _ _ _ _ o _
  rw [o.points]
  exact ⟨o.validId,o.bounded,o.exactPath,o.segments,o.calls.1,o.calls.2,o.bytes⟩

/-- All three failure guards contradict a successful visit. -/
theorem outline_visit : Spec.outline_visit := by
  intro lim n f d v w gid e h
  refine ⟨?_,?_,?_⟩
  · cases d with
    | zero => rw [outlineAux_zero] at h; contradiction
    | succ => omega
  · intro hv
    have := outlineAux_visited f d w gid v hv
    rw [h] at this
    contradiction
  · apply Nat.lt_of_not_ge
    intro he
    have := outlineAux_exhausted f d v w gid he
    rw [h] at this
    contradiction

end LeanGtk.Proofs
