import LeanGtk.Spec.Correctness.ControlAudit

/-! # Dispatch and accessible name audit (Plan.md §4.9 X-2, X-8) -/

namespace LeanGtk.Proofs

open EventDispatch

/-- The name invariant holds for all retained nodes, hence for the projection. -/
theorem control_names : Spec.control_names := by
  intro μ lim root focus p e mem active
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  have h := A11y.name_nonblank n.source active
  refine ⟨h,?_⟩
  change A11y.nameOf n.source ≠ ""
  intro empty
  rw [empty] at h
  contradiction

/-- All button variants, including links and option items, share a tap slot. -/
theorem control_activation : Spec.control_activation := by
  intro μ lim root t p m button sample code sound live tap
  obtain ⟨pointer,enter,space⟩ := tap_parity t m sound tap button sample code
  exact ⟨pointer,enter,space,live.activate m tap⟩

/-- Exhaust the possible key bindings and construct the matching invocation. -/
theorem control_steps : Spec.control_steps := by
  intro μ lim root t p m code key op sound live same change
  refine ⟨key_parity t m sound code key op same change,?_⟩
  cases op with
  | point | wheel => cases key <;> simp [keyAdjustment] at same
  | increment => refine ⟨.increment,rfl,live.adjust .increment _ rfl (by simp) (by simp) m change⟩
  | decrement => refine ⟨.decrement,rfl,live.adjust .decrement _ rfl (by simp) (by simp) m change⟩
  | minimum => refine ⟨.minimum,rfl,live.adjust .minimum _ rfl (by simp) (by simp) m change⟩
  | maximum => refine ⟨.maximum,rfl,live.adjust .maximum _ rfl (by simp) (by simp) m change⟩
  | pageUp => refine ⟨.pageUp,rfl,live.adjust .pageUp _ rfl (by simp) (by simp) m change⟩
  | pageDown => refine ⟨.pageDown,rfl,live.adjust .pageDown _ rfl (by simp) (by simp) m change⟩

/-- Use the frame of the very same recipient to convert each point. -/
theorem control_samples : Spec.control_samples := by
  intro μ lim root t p m sound live
  constructor
  · intro sample role issued
    refine ⟨(target_message t _ m sound ?_).1,issued,
      live.adjust (.point sample.position) _ rfl (fun _ _ => role) (by simp) m issued⟩
    unfold HitTarget.handlers at issued
    simp [controls,HitTarget.id,adjustPoint,adjust,issued]
  · intro event role issued
    refine ⟨(target_message t _ m sound ?_).1,
      live.adjust (.wheel event.delta) _ rfl (by simp) (fun _ _ => role) m issued⟩
    unfold HitTarget.handlers at issued
    simp [controls,adjust,issued]

/-- The two replacement channels apply the identical editor closure. -/
theorem control_edit : Spec.control_edit := by
  intro μ lim root t p value f sound live size edit
  refine ⟨(target_message t _ _ sound ?_).1,fun plain => live.edit value size plain f edit,
    fun hidden => A11y.perform_secret root t.node t.id value p live.unique hidden⟩
  unfold HitTarget.handlers at edit
  simp [controls,HitTarget.id,edit]

end LeanGtk.Proofs
