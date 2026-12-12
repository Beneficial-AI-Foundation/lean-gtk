/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
theorem t : 2 + 2 = 4 := by decide +native

end Planted
