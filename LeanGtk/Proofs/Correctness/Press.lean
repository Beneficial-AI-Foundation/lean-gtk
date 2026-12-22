import LeanGtk.Spec.Correctness.Press

/-! # Press recogniser soundness (Plan.md §4.6 H-6) -/

namespace LeanGtk.Proofs

open Gesture.Press

/-- An emission closes the attempt for all future inputs. -/
theorem press_terminal : Spec.press_terminal := by
  intro c xs
  refine ⟨finish ..,cancel ..,?_⟩
  intro i r h more j
  rw [(sound _ _ _ _ h).2,feed_done,done_step]

/-- Validate each emitted stroke and connect tap signals to physical releases. -/
theorem press_timing : Spec.press_timing := by
  intro c s i
  exact ⟨fun _ h => ⟨(sound _ _ _ _ h).1.2,tap_release _ _ _ _ h⟩,
    fun _ _ h => (sound _ _ _ _ h).1.2,
    fun _ h => ⟨(sound _ _ _ _ h).1.2.1,(sound _ _ _ _ h).1.2.2.1⟩⟩

/-- The peak displacement tracks the whole motion history. -/
theorem press_excursion : Spec.press_excursion := tap_path

end LeanGtk.Proofs
