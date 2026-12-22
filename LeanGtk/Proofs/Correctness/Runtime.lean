import LeanGtk.Spec.Correctness.Runtime

/-! # Single-window runtime (Plan.md §3.3, §4.1 S-7, §4.7 V-5/V-9/V-10, §4.8 A-5) -/

namespace LeanGtk.Proofs

/-- Preserve the reference fold and project exactly its issued commands, including
unissued commands for retry, with tasks and effects in order (V-10). -/
theorem runtime_order : Spec.runtime_order := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_order mode p s e cs

/-- Every step processes one bounded prefix in queue order. Stale owners are
filtered before update and local edits count against the budget (V-9). -/
theorem runtime_budget : Spec.runtime_budget := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_budget mode p s e cs

/-- A continuation retains the precise FIFO and suffix without publishing a new
frame, changing the front, or installing staged handlers (V-5, V-9). -/
theorem runtime_defer : Spec.runtime_defer := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_defer mode p s e cs

/-- Dirty state, pending messages or animation request a frame, and only these do.
A quiescent window without timer or gesture deadlines schedules no wake (A-5, V-9). -/
theorem runtime_schedule : Spec.runtime_schedule := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_schedule mode p s e cs

/-- All runtime queues and pending jobs fit the configured capacity. Cached
surface storage respects the configured area bound (S-7). -/
theorem runtime_bounds : Spec.runtime_bounds := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_bounds mode p s e cs

/-- Every publication uses one final model after draining this input. The
installed tree, title, reference pixels and native uploads agree (V-5). -/
theorem runtime_snapshot : Spec.runtime_snapshot := by
  intro σ μ ε ρ lim mode p s e cs
  exact Runtime.step_snapshot mode p s e cs

/-- Continuations consume entries even if their callbacks have expired. -/
theorem runtime_progress : Spec.runtime_progress := by
  intro σ μ ε ρ lim mode p s xs cs
  exact Runtime.step_progress mode p s xs cs

/-- The installed presentation supplies the viewport, bar and hit geometry.
Captured positions remain bounded even outside the viewport. -/
theorem runtime_scroll : Spec.runtime_scroll := by
  intro σ μ ε ρ lim mode p s e cs w published
  obtain ⟨_,f,a,_,prepared,animation,_,root,_⟩ :=
    Runtime.step_snapshot mode p s e cs published
  refine ⟨f,a,prepared,congrArg (·.scroll) animation,root,?_,HitTarget.hit_iff _⟩
  intro t _ _ v b
  have thumb := b.position_bounds v.offset
  exact ⟨v.valid.1,v.valid.2,thumb.1,thumb.2,Scroll.barDrag_bounds t.box t.origin⟩

end LeanGtk.Proofs
