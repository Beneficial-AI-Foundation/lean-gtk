/-! Capscan fixture: a pure-typed constant that reads the clock through `implemented_by`. -/
unsafe def EnvFx.peekImpl (n : Nat) : Nat := n + (unsafeBaseIO IO.monoMsNow)
@[implemented_by EnvFx.peekImpl] def EnvFx.peek (n : Nat) : Nat := n
