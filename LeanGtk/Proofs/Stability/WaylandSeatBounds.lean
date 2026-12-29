import LeanGtk.Spec.Stability.WaylandSeatBounds

/-! # Proof of `Spec/Stability/WaylandSeatBounds` (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs

/-- By `State.Modest`, an invariant of every run. The decoder counts the keys and the levels. -/
theorem wayland_seat_bounded : Spec.wayland_seat_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run seat has
  have h := run.modest.seat seat has
  exact ⟨h.2.1,h.1,h.buttons,h.2.2⟩

end LeanGtk.Proofs
