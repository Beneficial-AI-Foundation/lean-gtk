/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
partial def f (n : Nat) : Nat := f n

end Planted
