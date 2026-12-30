import LeanGtk.Spec.Privacy.AuthObservation

/-! # Proofs about what an application learns from an authentication (Plan.md §4.11 C-1, C-5, §4.9 X-6) -/

namespace LeanGtk.Proofs
open Wayland.AuthSession

/-- By `Together.observed`: a turn reads nothing of the connection, and `Hold` treats what may differ alike. -/
theorem auth_result_only : Spec.auth_result_only :=
  fun _ _ _ _ _ _ => ⟨fun _ _ h => (h.observed ⟨rfl,rfl,rfl,rfl⟩).1,fun _ _ busy => kept_typed busy⟩

end LeanGtk.Proofs
