import LeanGtk.Spec.Stability.MacEvent

/-! # Native AppKit event bounds (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs

/-- The exact frame checks and coordinate clamp establish the contract. -/
theorem mac_event_progress : Spec.mac_event_progress :=
  fun _ _ _ => Mac.Event.decode_ok

/-- By the tags that may have a time. -/
theorem mac_event_stamp : Spec.mac_event_stamp :=
  fun _ _ _ ok => ⟨Mac.Event.decode_unstamped ok,fun _ => Mac.Event.decode_stamped ok⟩

/-- The reader compares the whole record. -/
theorem mac_about_record : Spec.mac_about_record :=
  fun _ _ => Mac.Service.decode_about

end LeanGtk.Proofs
