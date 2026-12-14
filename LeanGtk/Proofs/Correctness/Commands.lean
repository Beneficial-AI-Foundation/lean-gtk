import LeanGtk.Spec.Correctness.Commands

/-! # From ordered commands to checked host outputs (Plan.md §4.7 V-2, V-10, §4.11 C-1, C-2) -/

namespace LeanGtk.Proofs

open Commands

/-- The tail-recursive processor records the original prefix and preserves its suffix. -/
theorem commands_batch : Spec.commands_batch := fun _ _ _ => transcript

/-- The ordered command projection partitions into issued and still deferred effects. -/
theorem commands_channels : Spec.commands_channels := by
  intro μ ε lim a session owner s cs
  obtain ⟨ht,he,hpayload⟩ := host_order a session owner s cs
  refine ⟨ht,he,?_⟩
  have h := congrArg (List.filterMap appEffect) (transcript a session owner s cs).1
  rw [Output.commands,List.filterMap_append,← hpayload] at h
  exact h

/-- The actual privileged channel satisfies the activation trace theorem. -/
theorem commands_authority : Spec.commands_authority := by
  intro μ ε lim history session owner s cs token op ledger h
  obtain ⟨hc,ha⟩ := guarded_source (Activation.replay lim history) session owner s cs token op h
  obtain ⟨t,hr,ht⟩ := (Activation.State.accepts_iff ..).mp ha
  exact ⟨hc,t,Activation.recorded_issued _ _ _ _ hr,ht⟩

/-- Delivery verifies the owner at completion, even before cancellation reaches the host. -/
theorem commands_tasks : Spec.commands_tasks := by
  intro μ lim session s
  refine ⟨?_,cancelled session s⟩
  intro id msg reply h
  have he := task_payload session s id msg reply h
  subst reply
  exact ⟨rfl,task_live session s id msg h⟩

/-- Timer admission is exactly the scheduler offer, and acknowledgment removes a pending id. -/
theorem commands_pending : Spec.commands_pending := by
  intro μ ε lim a session owner s d msg id
  refine ⟨?_,acknowledged s id⟩
  rfl

end LeanGtk.Proofs
