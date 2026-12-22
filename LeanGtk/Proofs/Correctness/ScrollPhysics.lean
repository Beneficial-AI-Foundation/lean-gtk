import LeanGtk.Spec.Correctness.ScrollPhysics
import LeanGtk.Proofs.Correctness.Scrolling

/-! # Scroll motion uses the same coordinates as layout (Plan.md §4.5 L-10, §4.8 A-2, A-5) -/

namespace LeanGtk.Proofs
open Anim.ScrollPhysics

/-- Identify both clamps and use the old offset as a fixed point. -/
theorem physics_offset : Spec.physics_offset := by
  intro s now content viewport axis next pos
  have bound : 0 ≤ pos ∧ pos ≤ axis.maxOffset := axis.clamp_bounds (s.requested now)
  refine ⟨rfl,bound.1,bound.2,?_⟩
  rw [State.resize_sample]
  change next.clamp pos = next.clamp (axis.clamp pos)
  rw [axis.clamp_eq pos bound]

/-- Specialize the bidirectional bar laws to the sampled coordinate. -/
theorem physics_thumb : Spec.physics_thumb := by
  intro s now axis pos bar
  have h := scroll_thumb bar pos
  exact ⟨h.1,h.2.1,h.2.2.1,fun other le => (scroll_mono bar pos (s.sample other) le).2.1,
    fun x y le => ⟨(bar.offsetAt_bounds x).1,(scroll_mono bar x y le).2.2,
      (bar.offsetAt_bounds y).2⟩⟩

/-- Compose immediate direct travel with finite inertial and timeline samples. -/
theorem physics_motion : Spec.physics_motion :=
  fun s lim reduce now v delta a goal =>
    ⟨s.fling_start lim reduce now v,s.wheel_start lim reduce now delta,
      s.scrollTo_end lim reduce now a goal⟩

/-- An active operation has a deadline strictly beyond the animation clock. -/
theorem physics_demand : Spec.physics_demand := by
  intro s c
  refine ⟨?_,fun stop => s.finished stop c.animation⟩
  cases live : s.active c.animation with
  | false => simp [Scheduler.running,State.wake,live]
  | true =>
    simp only [Scheduler.running,State.wake,live,ite_true,List.any_cons,List.any_nil,
      Bool.or_false]
    unfold State.active at live
    unfold State.deadline
    cases h : s.motion <;> simp [h,Anim.Timeline.active] at live ⊢
    all_goals grind

end LeanGtk.Proofs
