import LeanGtk.Spec.Stability.DBusClient

/-! # D-Bus reply attribution proof (Plan.md §4.10 B-3) -/

namespace LeanGtk.Proofs

/-- The correlation witness is constructed at dispatch against the original table. -/
theorem dbus_client_replies : Spec.dbus_client_replies := by
  intro lim s
  exact ⟨s.outstanding_lt,fun _ _ _ _ _ => DBus.Client.State.receive_correlated⟩

end LeanGtk.Proofs
