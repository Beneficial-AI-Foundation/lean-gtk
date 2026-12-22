/-! Envscan fixture: `@[implemented_by]` (the target is safe; only the attribute is wrong). -/
def EnvFx.fast (n : Nat) : Nat := n + 1
@[implemented_by EnvFx.fast] def EnvFx.slow (n : Nat) : Nat := n + 1
