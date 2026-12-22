import LeanGtk.Spec.Correctness.Timelines

/-! # Deadlines and continuous replacement (Plan.md §4.8 A-2, A-3) -/

namespace LeanGtk.Proofs

open Anim

/-- Past the finite lifetime sampling is exact and the track is inactive. -/
theorem timeline_endpoints : Spec.timeline_endpoints := by
  intro α _ _ lim a now source target
  let s := Timeline.start lim a now source target
  refine ⟨rfl, Nat.add_le_add_left (a.duration_le lim) now, ?_, ?_⟩
  · intro t h before
    exact congrArg Frame.value (s.frame_initial t h before)
  · intro t done
    refine ⟨congrArg Frame.value (s.frame_end t done), ?_⟩
    change s.active t = false
    simp [Timeline.active]
    exact fun _ => done

/-- All component states are retained without rescaling to a new direction. -/
theorem timeline_retarget : Spec.timeline_retarget :=
  fun _ _ _ s lim a now target => ⟨rfl, s.frame_retarget lim a now target⟩

/-- The state carried through replacement drives the actual later integration. -/
theorem timeline_spring_axes : Spec.timeline_spring_axes :=
  fun _ _ _ s => s.retarget_axes

end LeanGtk.Proofs
