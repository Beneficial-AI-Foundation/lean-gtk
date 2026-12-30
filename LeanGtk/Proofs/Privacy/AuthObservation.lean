import LeanGtk.Spec.Privacy.AuthObservation

/-! # Proofs about what an application learns from an authentication (Plan.md §4.11 C-1, C-5, §4.9 X-6) -/

namespace LeanGtk.Proofs
open Wayland.AuthSession

/-- By `Together.observed`: a turn reads nothing of the connection, and `Hold` treats what may differ alike. -/
theorem auth_result_only : Spec.auth_result_only :=
  fun _ _ _ _ _ _ => ⟨fun _ _ h => (h.observed ⟨rfl,rfl,rfl,rfl⟩).1,fun _ _ busy => kept_typed busy⟩

/-- By `AuthSession.recorded`, along the recorded turns, and `AuthSession.fetched`. -/
theorem auth_session_backend : Spec.auth_session_backend := by
  intro σ μ ε ρ lim door mode p
  refine ⟨fun cfg startTime time calls s out run asks => ?_,fetched⟩
  rcases run.record with ⟨_,absent,quiet⟩ | ⟨epoch,rt,last,entries,made⟩
  · exact .inl ⟨absent,quiet⟩
  · exact .inr ⟨epoch,rt,last,entries,made,made.ready.running.active,recorded made door asks time⟩

/-- By `pump_hidden` for each turn: what is hidden in the front of the list does the same, and the rest waits. -/
theorem auth_delivery_only : Spec.auth_delivery_only := fun s fs h n => Wayland.Backend.History.pumped_hidden s fs h n

end LeanGtk.Proofs
