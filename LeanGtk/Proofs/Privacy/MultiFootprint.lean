import LeanGtk.Spec.Privacy.MultiFootprint

/-! # Closed native multi-window output (Plan.md §3.4, §4.11 C-0) -/

namespace LeanGtk.Proofs

/-- The driver's actual input type has exactly the reviewed fields. Both
extraction paths eliminate the uninhabited effect payload in pure apps. -/
theorem multi_display_footprint : Spec.multi_display_footprint := by
  constructor
  · intro μ ε batch
    refine ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,?_⟩
    intro o _
    exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
  · intro μ batch o _
    constructor
    · exact List.eq_nil_iff_forall_not_mem.mpr fun x _ => nomatch x.2.2
    · intro r _
      cases Commands.effect? r.2.request with
      | none => rfl
      | some x => exact nomatch x.2

end LeanGtk.Proofs
