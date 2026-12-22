import Tests.Registry

/-! Entry point of `lake exe tests`: runs every suite in `Tests.registry`. -/

/-- Runs each registered suite, prints a summary, exits non-zero on any failure. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--ownership-probe"] then return ← Tests.Runtime.Ownership.probe
  let mut total := 0
  for s in Tests.registry do
    let n ← s.run
    IO.println s!"{s.name}: {if n == 0 then "ok" else s!"{n} failure(s)"}"
    total := total + n
  IO.println s!"{Tests.registry.length} suite(s), {total} failure(s)"
  return if total == 0 then 0 else 1
