import LeanGtk.Spec.Security.SecretPairs

/-! # Proofs for `Spec.Security.SecretPairs` (Plan.md §4.9 X-6, §4.6 H-10, review/PLAN.md §4b.edit) -/

namespace LeanGtk.Proofs

open LeanGtk.Route

theorem secret_pair_edits : Spec.secret_pair_edits := by
  intro lim c d same hidden
  have alike := (same.secret hidden).1
  exact ⟨fun k l keys back forward => key_twin alike k l keys back forward,
    fun k l step => step.twin alike,fun x y text => text.twin alike,
    fun x y size shape => paste_same same hidden size shape,same.endLocal⟩

theorem secret_pair_messages : Spec.secret_pair_messages :=
  fun _ _ _ cfg _ _ _ _ _ _ _ _ _ _ left right view view' hidden same twin =>
    changed_twin cfg left right view view' hidden same twin

end LeanGtk.Proofs
