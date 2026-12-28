import LeanGtk.Spec.Privacy.RestrictedQueue

/-! # Restricted command queue proofs (Plan.md §4.7 V-9, §4.11 C-0 and C-5) -/

namespace LeanGtk.Proofs

/-- Induction on the full command queue, including any old retry suffix. -/
theorem restricted_queue_order : Spec.restricted_queue_order :=
  fun _ _ _ _ _ => Windows.Restricted.flush_order

/-- A forbidden field paste cannot enter the clipboard slot at dispatch. -/
theorem restricted_paste_denied : Spec.restricted_paste_denied :=
  fun _ _ _ _ _ => Windows.Restricted.ask_denied

/-- Staged commands wait for completion of the input budget sequence. -/
theorem restricted_stage_order : Spec.restricted_stage_order :=
  fun _ _ _ _ _ => Windows.Restricted.stage_order

end LeanGtk.Proofs
