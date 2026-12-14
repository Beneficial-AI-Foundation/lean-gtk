import LeanGtk.Spec.Stability.DBusSignature

/-! # D-Bus signature field proofs (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Proofs
open DBus.Wire

/-- The positive two-byte overhead holds even for a zero-argument method. -/
theorem dbus_signature_read : Spec.dbus_signature_read := by
  intro r next s h
  have step := Signature.read_step h
  have := step.remaining
  have := s.size_bytes
  have := s.size_encode
  exact ⟨step,by omega,by omega,by omega,s.bounded⟩

/-- Recover the exact signature and the cursor following the NUL. -/
theorem dbus_signature_encode : Spec.dbus_signature_encode := Signature.read_encode

/-- Canonical printing is an inverse for the complete static grammar. -/
theorem dbus_signature_canonical : Spec.dbus_signature_canonical :=
  ⟨Signature.parse_bytes,fun _ _ => Signature.bytes_parse,Ty.alignment_valid⟩

end LeanGtk.Proofs
