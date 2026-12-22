import LeanGtk.Spec.Security.Activation

/-! # Trace safety of the activation gate (Plan.md §4.11 C-1 and C-2) -/

namespace LeanGtk.Proofs

open Activation

/-- Only nonsynthetic qualifying events increment the issuance counter (C-1). -/
theorem activation_mint : Spec.activation_mint := by
  intro s lim e
  refine ⟨s.minted lim e, ?_, ?_⟩
  · intro h
    simp [State.observe, h]
  · intro h
    simp [State.observe, genuine, h]

/-- All guarded operations are checked against the same record and deadline (C-1). -/
theorem activation_gate : Spec.activation_gate :=
  fun _ _ lim s token op => ⟨s.accepts_iff lim token, Cmd.execute_guarded lim s token op⟩

/-- Project any trace prefix onto the ledger and recover the exact earlier mint (C-1). -/
theorem activation_trace : Spec.activation_trace := by
  intro μ ε lim history cmd token op h
  exact ⟨(Cmd.execute_checked lim _ cmd token op h).1, clock_le lim history,
    dispatch_recent lim history cmd token op h⟩

/-- The host channel only receives the application's own payloads (C-2). -/
theorem commands_closed : Spec.commands_closed :=
  ⟨fun _ _ => Cmd.execute_app, fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

end LeanGtk.Proofs
