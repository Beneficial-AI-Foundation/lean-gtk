import LeanGtk.Spec.Correctness.Gestures

/-! # Arbitration along arbitrary traces (Plan.md §4.6 H-6) -/

namespace LeanGtk.Proofs

open Gesture.Arena

/-- Old outputs retain their owner as the sequence grows. -/
theorem gesture_exclusive : Spec.gesture_exclusive := by
  intro rs xs
  have h := exclusive rs xs
  exact ⟨fun a ha b hb => Option.some.inj ((h a ha).symm.trans (h b hb)),h⟩

/-- Induct over arbitrary suffixes and then close the state explicitly. -/
theorem gesture_completion : Spec.gesture_completion := by
  intro s
  constructor
  · intro i h xs
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih => exact ih _ (stable s x i h)
  · obtain ⟨o,ho⟩ := finish s
    exact ⟨o,ho,fun _ => rfl⟩

/-- No earlier contender emitted a claim. -/
theorem gesture_priority : Spec.gesture_priority := by
  intro ms x b
  exact List.find?_eq_some_iff_append

end LeanGtk.Proofs
