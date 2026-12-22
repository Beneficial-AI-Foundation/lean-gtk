import LeanGtk.Spec.Security.Drops

/-! # Release and geometry proofs (Plan.md §4.11 C-4) -/

namespace LeanGtk.Proofs
open DragDrop

/-- Rule out every path except the matching physical release. -/
theorem internal_drop : Spec.internal_drop :=
  fun _ _ => completed

/-- The visible layer cannot be bypassed by a target behind it. -/
theorem drop_geometry : Spec.drop_geometry := by
  intro μ lim ctx p owner h
  simp only [front, SecureAction.candidate] at h
  split at h
  · contradiction
  next t hit =>
    split at h
    · rename_i eligible
      simp only [Bool.and_eq_true] at eligible
      refine ⟨t,hit,(HitTarget.accepts_iff _ _ _).mp eligible.1.1,?_,h⟩
      unfold Lifecycle.owner? at h
      split at h
      · cases h
        rfl
      · contradiction
    · contradiction

/-- Every negotiated format goes through the same owner check. -/
theorem drop_format : Spec.drop_format :=
  fun _ _ => targetAt_some

end LeanGtk.Proofs
