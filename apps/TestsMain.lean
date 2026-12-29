import Tests.Registry
import Tests.Backend.NativeRequest
import Tests.Win.FieldLive
import Tests.Win.LateLive

/-! Entry point of `lake exe tests`: runs every suite in `Tests.registry`.
`--shard I/N` (1 ≤ I ≤ N) runs every N-th suite from the I-th on, so that N processes together
run each suite exactly once. `--native-request` runs the part of that suite that needs a display
(`scripts/x11-native-request.sh`). `--driver-live` runs the suites of the driver with their part for a display,
and fails without one (`scripts/x11-driver-live.sh`). -/

/-- The suites that the arguments select: all of them, or one shard; `none` for bad arguments. -/
private def selected : List String → Option (List Tests.Suite)
  | [] => some Tests.registry
  | ["--shard", part] => do
    let [i, n] := (part.splitOn "/").map (·.toNat?) | none
    let i ← i
    let n ← n
    if i = 0 ∨ n < i then none
    else some ((Tests.registry.zipIdx.filter (·.2 % n = i - 1)).map (·.1))
  | _ => none

/-- Runs each selected suite, prints a summary, exits non-zero on any failure. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--stress-probe"] then return ← Tests.Core.Stress.probe
  if args == ["--ownership-probe"] then return ← Tests.Runtime.Ownership.probe
  if args == ["--sharing-probe"] then return ← Tests.Core.Sharing.probe
  if args == ["--scratch-probe"] then return ← Tests.Graphics.Scratch.probe
  if args == ["--native-request"] then return ← Tests.Backend.NativeRequest.live
  if args == ["--driver-live"] then
    if (← IO.getEnv "LGTK_TEST_DISPLAY").isNone || (← IO.getEnv "LGTK_TEST_AUTH").isNone then
      IO.eprintln "driver-live: needs LGTK_TEST_DISPLAY and LGTK_TEST_AUTH"
      return 1
    let failures := (← Tests.Driver.Posix.suite.run) + (← Tests.Driver.Display.suite.run)
    IO.println s!"driver-live: {failures} failure(s)"
    return if failures == 0 then 0 else 1
  if let ["--win-late", mode] := args then
    Tests.Win.LateLive.run mode
    return 0
  if args == ["--win-field"] then
    Tests.Win.FieldLive.run
    return 0
  let some suites := selected args
    | IO.eprintln "usage: tests [--shard I/N]"
      return 2
  let mut total := 0
  for s in suites do
    -- An exception is one failure of its suite. The suites after it still run.
    let n ← try s.run catch e => do
      IO.eprintln s!"  FAIL {s.name} threw: {e}"
      pure 1
    IO.println s!"{s.name}: {if n == 0 then "ok" else s!"{n} failure(s)"}"
    total := total + n
  IO.println s!"{suites.length} suite(s), {total} failure(s)"
  return if total == 0 then 0 else 1
