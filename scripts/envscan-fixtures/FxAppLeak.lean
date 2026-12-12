import EnvFx.Driver.Run
import EnvFx.Core.Leak
/-! Capscan fixture: `main` reaches IO in a core module. -/
def main : IO Unit := do
  EnvFx.leak
  EnvFx.Driver.run id
