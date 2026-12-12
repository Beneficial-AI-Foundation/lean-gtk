/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def f : Nat := unsafeBaseIO (pure 0)

end Planted
