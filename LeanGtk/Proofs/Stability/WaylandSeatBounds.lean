import LeanGtk.Spec.Stability.WaylandSeatBounds

/-! # Proof of `Spec/Stability/WaylandSeatBounds` (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs

/-- By `State.Modest`, an invariant of every run. The decoder counts the keys and the levels. -/
theorem wayland_seat_bounded : Spec.wayland_seat_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run seat has
  have h := run.modest.seat seat has
  exact ⟨h.2.1,h.1,h.buttons,h.2.2⟩

/-- A picture is kept only if both sides are within the limit and two of it fit into a pool. -/
theorem wayland_image_bounded : Spec.wayland_image_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run next waits
  obtain ⟨w,h,small⟩ := run.modest.program.session.waiting next waits
  refine ⟨?_,small⟩
  rw [next.image.size_eq,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul w h)

end LeanGtk.Proofs
