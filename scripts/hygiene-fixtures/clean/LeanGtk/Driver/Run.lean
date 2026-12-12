import LeanGtk.App.Program
/-! Driver: IO, partial and `!` accessors are allowed outside the verified tree. -/
partial def loop (xs : Array Nat) : IO Unit := do
  IO.println (xs[0]!)
  loop xs
