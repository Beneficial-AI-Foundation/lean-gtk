import EnvFx.Core.Clean
/-! Envscan fixture: a proof module whose theorem uses only the allowed axioms. Must pass. -/
theorem EnvFx.Proofs.halve_zero : EnvFx.halve 0 = 0 := by simp [EnvFx.halve]
theorem EnvFx.Proofs.funext' (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h
