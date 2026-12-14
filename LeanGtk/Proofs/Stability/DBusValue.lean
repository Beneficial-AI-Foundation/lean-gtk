import LeanGtk.Spec.Stability.DBusValue

/-! # D-Bus value proofs (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs
open DBus.Wire

/-- Single reads make progress and exact reads exhaust their payload. -/
theorem dbus_value_progress : Spec.dbus_value_progress := by
  intro lim e
  exact ⟨fun _ _ _ _ => Value.read_step,fun _ _ _ => Value.consumed,fun _ _ => Value.consumed⟩

/-- Both encoders release only bytes whose exact readback matches. -/
theorem dbus_value_roundtrip : Spec.dbus_value_roundtrip := by
  intro lim e vs b
  exact ⟨fun _ => Value.decode_encode,Value.fields_roundtrip⟩

end LeanGtk.Proofs
