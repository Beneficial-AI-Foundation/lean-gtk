import LeanGtk.Spec.Stability.RenderWork

/-! # Counted rendering proof (Plan.md §4.1 S-6) -/

namespace LeanGtk.Proofs

/-- Combine the per-node traversal bound with the row and column fold bounds. -/
theorem render_work_bound : Spec.render_work_bound := LeanGtk.renderCounted_spec

end LeanGtk.Proofs
