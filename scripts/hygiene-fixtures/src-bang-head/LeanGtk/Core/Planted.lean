/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def f (xs : List Nat) : Nat := xs.head!

end Planted
