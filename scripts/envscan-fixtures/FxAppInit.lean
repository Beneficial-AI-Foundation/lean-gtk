import EnvFx.Core.Init
/-! Capscan fixture: a core `initialize` runs at start-up although `main` never uses it. -/
def main : IO Unit := pure ()
