/-!
# Test suites

A suite is a named `IO` action returning its number of failures (Plan.md §9). Suites are
listed in `Tests/Registry.lean` and run by `lake exe tests`.
-/

namespace Tests

/-- A named test suite; `run` returns the number of failed checks. -/
structure Suite where
  /-- Shown in the runner's output. -/
  name : String
  /-- Runs the suite and returns the number of failures. -/
  run : IO Nat

/-- Records one check: prints a line on failure and returns `1`, else `0`. -/
def expect (label : String) (ok : Bool) : IO Nat := do
  if ok then
    return 0
  else
    IO.eprintln s!"  FAIL {label}"
    return 1

end Tests
