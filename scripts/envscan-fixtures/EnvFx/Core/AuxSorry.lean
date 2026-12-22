/-! Envscan fixture: the `sorry` hides in a termination proof (an auxiliary constant). -/
def EnvFx.loopy (n : Nat) : Nat := if n = 0 then 0 else EnvFx.loopy (n + 1)
termination_by n
decreasing_by sorry
