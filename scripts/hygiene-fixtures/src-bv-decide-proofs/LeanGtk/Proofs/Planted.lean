/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
theorem t (x : BitVec 8) : x + 0 = x := by bv_decide

end Planted
