/-! Envscan fixture: clean verified-tree module (well-founded recursion, an inductive with a
generated `ctorIdx`, a classical theorem). Must pass. -/
namespace EnvFx
inductive Shape where | dot | box
def halve (n : Nat) : Nat := if h : n < 2 then n else halve (n / 2) + 1
termination_by n
decreasing_by omega
theorem em' (p : Prop) : p ∨ ¬p := Classical.em p
def area : Shape → Nat | .dot => 0 | .box => 1
end EnvFx
