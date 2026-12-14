import LeanGtk.Spec.Correctness.ReduceMotion

/-! # Immediate completion under reduce motion (Plan.md §4.9 X-7) -/

namespace LeanGtk.Proofs
open Anim ReduceMotion

/-- The preference covers all descriptors without inspecting their parameters. -/
theorem reduce_descriptor : Spec.reduce_descriptor :=
  fun a lim => ⟨duration a lim, resolve_off a⟩

/-- Both scheduling entry points use the same zero-duration boundary rule. -/
theorem reduce_schedules : Spec.reduce_schedules := by
  intro α _ _ s lim a now source target
  exact ⟨rfl, rfl, fun time h =>
    ⟨instant (start true lim a now source target) rfl time h,
     instant (retarget true s lim a now target) rfl time h⟩⟩

/-- Settlement persists across later preference changes. -/
theorem reduce_inflight : Spec.reduce_inflight := by
  intro α _ _ s
  exact ⟨rfl, settle_off s, fun b => settled b s,
    fun t => ⟨settle_frame s t, by simp [Timeline.active, settle]⟩⟩

end LeanGtk.Proofs
