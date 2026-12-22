/-! Envscan fixture: the driver (IO allowed): runs a pure step function and prints. -/
def EnvFx.Driver.run (step : Nat → Nat) : IO Unit := do
  let t ← IO.monoMsNow
  IO.println s!"{step t}"
