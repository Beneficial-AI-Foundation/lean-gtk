/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def f (o : Option Nat) : Nat := o.get!

end Planted
