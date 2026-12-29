import LeanGtk.Spec.Stability.WaylandDisplayBounds

/-! # Proofs of `Spec/Stability/WaylandDisplayBounds` (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open Wayland Wayland.Loop

/-- By `State.Modest`, an invariant of every run. -/
theorem wayland_changes_bounded : Spec.wayland_changes_bounded :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ run => ⟨run.modest.count,run.modest.pixels⟩

/-- The size is part of the invariant. The answer to a send only moves the cursor. -/
theorem wayland_output_bounded : Spec.wayland_output_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  refine ⟨run.modest.batch,fun now e seg resume ok n clock t reply => ?_⟩
  obtain ⟨_,follow⟩ := run.follow
  obtain ⟨same,accepted⟩ := State.plan_resume ok reply follow.sound.2.2
  exact ⟨same,accepted.same,accepted.cursor⟩

/-- The deadline is part of the invariant, and the plan looks at it first. -/
theorem wayland_write_stall : Spec.wayland_write_stall := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  refine ⟨fun live more => ?_,fun now e seg resume ok n clock t reply left => State.plan_sendBy ok reply left⟩
  obtain ⟨deadline,has⟩ := Option.isSome_iff_exists.mp (run.modest.deadline live more)
  exact ⟨deadline,has,fun now late => State.plan_late live has late⟩

/-- By the invariant. The loop asks for what the last output of the backend left room for. -/
theorem wayland_input_bounded : Spec.wayland_input_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run
  have h := run.modest
  exact ⟨h.arrived,h.reading,h.program.buffered,fun _ _ _ _ ok => h.recv ok,h.queued,h.program.group,
    h.program.pending⟩

/-- The mappings follow the plan of the pools, which checks the budget before each new one. -/
theorem wayland_memory_bounded : Spec.wayland_memory_bounded :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ run => run.mapped

/-- `preparePool` answers that no pool can be had. -/
theorem wayland_buffer_unreleased : Spec.wayland_buffer_unreleased :=
  fun _ _ h => ⟨Session.flush_starved h,fun _ _ _ _ ok same => Session.enqueue_starved h ok same⟩

/-- Each kind has its own bound. -/
theorem wayland_descriptors_bounded : Spec.wayland_descriptors_bounded :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ run => run.few

/-- The bounds are part of every table. -/
theorem wayland_objects_bounded : Spec.wayland_objects_bounded := by
  intro lim r
  obtain ⟨a,b,c,e⟩ := r.bounded
  refine ⟨a,b,?_,?_⟩
  · unfold Registry.State.globals
    rw [List.length_map,Registry.State.count_globals]; exact c
  · unfold Registry.State.globals
    rw [List.map_map]; exact e

end LeanGtk.Proofs
