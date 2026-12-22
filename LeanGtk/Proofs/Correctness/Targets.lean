import LeanGtk.Spec.Correctness.Targets

/-! # Minimum target proofs (Plan.md §4.5 L-9, L-1) -/

namespace LeanGtk.Proofs

/-- Combine the ordinary driver certificate with the lower bound on the frame. -/
theorem target_layout : Spec.target_layout := by
  intro n e c a hw hh
  have h : Target.Admits c := ⟨hw,hh⟩
  cases layout_valid (n.minimumTarget a) e c with
  | intro fit _ _ _ =>
    exact ⟨Target.place_admitted n e c a h,fit,Target.layout_meets n e c a h⟩

/-- A hypothetical compliant size would force both maxima to admit 24 px. -/
theorem target_incompatible : Spec.target_incompatible := by
  intro n e c a h
  change ¬Target.Admits c at h
  exact ⟨by simp [Target.place,h],fun _ fit ok => h (Target.admits_of_fits fit ok)⟩

/-- The same audit applies to existing controls and externally measured targets. -/
theorem target_audit : Spec.target_audit := fun c b =>
  ⟨Target.check_iff c b,(Target.check_errors c b).2⟩

/-- The minimum and natural frame requests both use the target limits. -/
theorem target_intrinsics : Spec.target_intrinsics := by
  intro n e a
  have h := Target.intrinsic_meets n e a
  exact ⟨h.1.1,h.1.2,h.2⟩

end LeanGtk.Proofs
