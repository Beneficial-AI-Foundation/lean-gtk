import LeanGtk.Spec.Stability.MacEvent

/-! # Native AppKit event bounds (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs

/-- The exact frame checks and coordinate clamp establish the contract. -/
theorem mac_event_progress : Spec.mac_event_progress :=
  fun _ _ _ => Mac.Event.decode_ok

end LeanGtk.Proofs
