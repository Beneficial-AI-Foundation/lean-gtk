import EnvFx.Core.Peek
/-! Capscan fixture: `main` reaches the clock through a pure-typed core constant. -/
def main : IO Unit := IO.println s!"{EnvFx.peek 1}"
