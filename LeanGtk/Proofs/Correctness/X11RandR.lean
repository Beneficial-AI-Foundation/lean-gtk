import LeanGtk.Spec.Correctness.X11RandR

/-! # RandR request proofs (Plan.md §4.10 B-2) -/

namespace LeanGtk.Proofs
open X11 X11.Wire X11.RandR

/-- Restates `RandR.encode_wire`. -/
theorem x11_randr_requests : Spec.x11_randr_requests := by
  intro lim caps e root v op b h
  obtain ⟨_,_,version,law,back⟩ := encode_wire h
  obtain ⟨_,_,major,minor,_,_,size,_⟩ := id law
  refine ⟨major,minor,size,law,?_,fun other => ?_⟩
  · rw [back]
    cases op <;> rfl
  · have known := version other
    cases v with
    | none => cases known
    | some x => exact ⟨x,rfl,known⟩

end LeanGtk.Proofs
