/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
theorem t : True := by have := Lean.ofReduceBool; trivial

end Planted
