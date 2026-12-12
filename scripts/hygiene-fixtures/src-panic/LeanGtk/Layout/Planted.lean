/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def f (n : Nat) : Nat := if n = 0 then panic! "zero" else n

end Planted
