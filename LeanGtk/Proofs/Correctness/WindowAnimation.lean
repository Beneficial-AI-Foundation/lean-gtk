import LeanGtk.Spec.Correctness.WindowAnimation

/-! # Window track and presentation proofs (Plan.md §4.8 and §4.9 X-7) -/

namespace LeanGtk.Proofs
open WindowAnimation

/-- Active-owner filtering after exact transaction matching. -/
theorem window_tracks : Spec.window_tracks := by
  intro s lim current owner t
  simp only [State.stage,List.mem_filter,State.mem_updates]

/-- Only the layout and its paint change. Every path refers to the same
owner as in the unprojected model tree. -/
theorem window_animation : Spec.window_animation := by
  intro σ μ ε lim s cfg session target out h
  obtain ⟨current,hc,stage,targets,pending,project⟩ := s.publish_ok cfg session target out h
  obtain ⟨batch,tree,_,_,draw⟩ := out.state.project_ok cfg session target out.frame project
  refine ⟨⟨current,hc,targets,stage⟩,pending,batch,tree,?_,draw⟩
  intro path
  split at draw
  · rw [draw]
  · rw [draw.1,LaidOut.present_id]

/-- A settled registry cannot add a wake or frame request. -/
theorem window_animation_demand : Spec.window_animation_demand := by
  intro s interval host
  refine ⟨s.plan_frame interval host,?_⟩
  intro empty
  simp [State.plan,Scheduler.planTracks,Scheduler.running,deadlines,empty]

/-- Fold composition preserves the last explicit animation across budgets. -/
theorem window_animation_retry : Spec.window_animation_retry := by
  intro μ s xs ys
  exact ⟨s.accept_append xs ys,fun h => by simp [State.accept,h,Anim.Transaction.latest]⟩

end LeanGtk.Proofs
