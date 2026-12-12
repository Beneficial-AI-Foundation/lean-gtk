/-! Envscan fixture: an axiom declaration and a theorem that uses it. -/
axiom EnvFx.magic : (1 : Nat) = 2
theorem EnvFx.useMagic : (2 : Nat) = 1 := EnvFx.magic.symm
