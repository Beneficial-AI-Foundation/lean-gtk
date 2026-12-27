import LeanGtk.Spec.Correctness.MacLate

/-! # Proofs about the AppKit loop and late answers (Plan.md §3.4, §4.8 A-5, §4.11 C-2)

What concerns the private state of the scheduler is proved next to it, in `Backend/Mac/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Backend Mac.Loop

/-- Proof of `Spec.mac_late_plan_unchanged`. -/
theorem mac_late_plan_unchanged : Spec.mac_late_plan_unchanged :=
  fun _ _ _ _ _ _ s t => ⟨fun h => by simp only [State.plan,h],fun _ h => s.plan_from t h⟩

/-- Proof of `Spec.mac_late_only_asked`. -/
theorem mac_late_only_asked : Spec.mac_late_only_asked :=
  fun _ _ _ _ _ _ _ => ⟨fun p cfg mode services s h => start_ear p cfg mode services s h,
    fun ops service transfer accessibility surfaces s n w v no e h =>
      perform_ear ops service transfer accessibility surfaces s n w v no e h⟩

/-- Proof of `Spec.mac_late_waiting`. -/
theorem mac_late_waiting : Spec.mac_late_waiting := by
  intro σ μ ε ρ τ lim s t ids ms
  induction ids generalizing s with
  | nil => intro resume h; exact ⟨resume,h⟩
  | cons id rest ih =>
    intro resume h
    obtain ⟨again,h⟩ := s.planned_owing id t ms resume h
    exact ih _ again h

/-- Proof of `Spec.mac_late_heard`. -/
theorem mac_late_heard : Spec.mac_late_heard :=
  fun _ _ _ _ _ _ _ ops service transfer accessibility surfaces s w u v t ms resume now =>
    ⟨fun n has p h => perform_waited ops service transfer accessibility surfaces s n w u v t ms resume has now p h,
      fun fetch reply has woken p got =>
        perform_asked ops service transfer accessibility surfaces s w u v t ms resume fetch reply has now woken p got⟩

end LeanGtk.Proofs
