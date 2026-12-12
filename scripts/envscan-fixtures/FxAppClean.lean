import EnvFx.Driver.Run
import EnvFx.Core.Step
/-! Capscan fixture: IO only in the driver and in `main` itself. Must pass. -/
def main : IO Unit := do
  IO.println "start"
  EnvFx.Driver.run EnvFx.step
