import LeanGtk.Spec.Correctness.WinFieldPaste

/-! # Proofs about paste into a text field on Windows (Plan.md §3.4, §4.6 H-10, §4.11 C-1)

What concerns the private state of the scheduler is proved next to it, in `Backend/Win/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Win Win.Loop

/-- Proof of `Spec.win_field_paste_read`. -/
theorem win_field_paste_read : Spec.win_field_paste_read :=
  fun _ _ _ _ _ _ s t most resume ticket h turn => s.plan_read t most resume ticket h turn

/-- Proof of `Spec.win_field_paste_once`. -/
theorem win_field_paste_once : Spec.win_field_paste_once :=
  fun _ _ _ _ _ _ => ⟨fun p cfg mode s h => start_texts p cfg mode s h,
    fun s => ⟨fun b o out n one h => s.install_tickets n b o out one h, fun t act h => s.plan_pastes t act h⟩⟩

/-- Proof of `Spec.win_field_paste_prompt`. -/
theorem win_field_paste_prompt : Spec.win_field_paste_prompt :=
  fun _ _ _ _ _ _ s t ns resume h opened => s.plan_unpasted t ns resume h opened

end LeanGtk.Proofs
