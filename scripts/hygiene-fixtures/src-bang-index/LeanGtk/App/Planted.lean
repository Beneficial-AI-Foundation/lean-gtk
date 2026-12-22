/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def f (xs : Array Nat) (i : Nat) : Nat := xs[i]!

end Planted
