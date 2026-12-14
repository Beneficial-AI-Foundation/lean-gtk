import LeanGtk.Spec.Correctness.X11Windows

/-! # X11 windows operation proofs (Plan.md §4.10 B-2) -/

namespace LeanGtk.Proofs

open X11.Wire

/-- Decode the actual frame, then invert each field in protocol order. -/
theorem x11_windows_roundtrip : Spec.x11_windows_roundtrip :=
  WindowRequest.decode_encode

/-- Combine the opcode table with the negotiated length and padding law. -/
theorem x11_windows_wire : Spec.x11_windows_wire := by
  intro lim caps op b h
  obtain ⟨hv,hw⟩ := WindowRequest.wire _ _ _ _ h
  refine ⟨hv,?_,hw⟩
  obtain ⟨_,_,ho,_⟩ := hw
  exact ho.trans (congrArg some op.opcode_eq)

end LeanGtk.Proofs
