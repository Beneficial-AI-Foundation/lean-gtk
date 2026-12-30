import LeanGtk.Spec.Stability.X11Waiting

/-! # Proofs of `Spec/Stability/X11Waiting` (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

/-- Each request is measured when it is added. -/
theorem x11_request_bytes_bounded : Spec.x11_request_bytes_bounded :=
  fun _ _ _ _ _ _ _ _ opened run wire found => (Ended.run_small opened run wire found).carried

/-- Each frame is measured when the turn that made it is accepted. -/
theorem x11_frame_pixels_bounded : Spec.x11_frame_pixels_bounded :=
  fun _ _ _ _ _ _ _ _ opened run => (Waits.run_held opened run).2

/-- Each input is measured with what is left of the one before. -/
theorem x11_unread_bounded : Spec.x11_unread_bounded :=
  fun _ _ _ _ _ _ _ _ opened run => ⟨State.buffered_le _,(Waits.run_held opened run).1⟩

/-- The end of the connection adds nothing to the session. -/
theorem x11_session_bounded : Spec.x11_session_bounded := by
  intro σ μ ε ρ lim s t reports opened run wire found
  have h := Ended.run_small opened run wire found
  exact ⟨h.queues,h.tables⟩

end LeanGtk.Proofs
