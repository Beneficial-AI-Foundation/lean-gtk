import LeanGtk.Spec.Correctness.Curves

/-! # Fixed-point interpolation and cubic inversion (Plan.md §4.8 A-1) -/

namespace LeanGtk.Proofs

open Anim

/-- Interpolation stays between the two signed endpoints. -/
theorem lerp_range : Spec.lerp_range :=
  fun a b => ⟨lerp_zero a b, lerp_one a b, lerp_bounds a b⟩

/-- The evaluator constructs a bounded value and preserves both endpoints. -/
theorem curve_range : Spec.curve_range :=
  fun c => ⟨c.eval_zero, c.eval_one, fun t => ⟨Nat.zero_le _, (c.eval t).bound⟩⟩

/-- The fixed iteration count suffices for one-tick brackets. -/
theorem curve_bisection : Spec.curve_bisection := Curve.parameter_bracket

end LeanGtk.Proofs
