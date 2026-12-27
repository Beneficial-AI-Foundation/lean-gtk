import LeanGtk.Spec.Correctness.MacFieldPaste

/-! # Proofs about paste into a text field on macOS (Plan.md §3.4, §4.6 H-10, §4.11 C-1)

What concerns the private state of the pasteboard and of the scheduler is proved next to it, in
`Backend/Mac/Pasteboard.lean` and `Backend/Mac/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Mac Mac.Loop

/-- Proof of `Spec.mac_field_paste_read`. -/
theorem mac_field_paste_read : Spec.mac_field_paste_read :=
  fun _ _ _ _ _ _ _ _ sent => ⟨fun _ asked => Pasteboard.State.dispatch_read asked sent,
    fun _ _ _ _ got => (Pasteboard.State.dispatch_field sent got).1,
    fun _ _ _ _ free got => Pasteboard.State.receive_late free got⟩

/-- Proof of `Spec.mac_field_paste_once`. -/
theorem mac_field_paste_once : Spec.mac_field_paste_once :=
  fun _ _ _ _ _ _ => ⟨fun p cfg mode services s h => start_texts p cfg mode services s h,
    fun s => ⟨fun _ n h => s.install_tickets n _ h,fun t act h => s.plan_pastes t act h⟩⟩

/-- Proof of `Spec.mac_field_paste_prompt`. -/
theorem mac_field_paste_prompt : Spec.mac_field_paste_prompt :=
  fun _ _ _ _ _ _ s t ms resume h opened => s.plan_unpasted t ms resume h opened

end LeanGtk.Proofs
