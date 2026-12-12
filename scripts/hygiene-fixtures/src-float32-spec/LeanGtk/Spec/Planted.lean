/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
def P : Prop := ∀ x : Float32, x = x

end Planted
