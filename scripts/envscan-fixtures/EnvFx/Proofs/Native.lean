/-! Envscan fixture: a proof by `native_decide` (axiom `Lean.ofReduceBool`). Axiom gate. -/
theorem EnvFx.Proofs.native : 2 + 2 = 4 := by native_decide
