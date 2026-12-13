import LeanGtk.Driver.Assets
import Tests.Fuzz.Font

/-! # Local property campaigns (Plan.md §4.4 T-5, §9)

Run `lake exe fuzz font [cases [seed [start]]]`. Reproduce trial i with
`lake exe fuzz font 1 seed i`. The default campaign processes 100,000 mutations
of the six embedded sources under a five-minute budget.
-/

open LeanGtk.Driver Tests.Fuzz.Font

private def fonts (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let mut corpus := #[]
  for asset in FontAsset.all do
    match source asset.fileName asset.bytes with
    | .ok s => corpus := corpus.push s
    | .error e =>
      IO.eprintln s!"{asset.fileName} failed to load: {e}"
      return 1
  if corpus.size != 6 then
    IO.eprintln "expected six bundled faces"
    return 1
  IO.println s!"font seed={seed} start={start} cases={count} sources={corpus.size} budget=300s"
  let mut rejected := 0
  let mut outlineErrors := 0
  let mut validOutlines := 0
  for i in [start:start+count] do
    let some s := corpus[i % corpus.size]? | return 1
    match trial s seed i (i / corpus.size) with
    | .rejected => rejected := rejected + 1
    | .outlineError => outlineErrors := outlineErrors + 1
    | .accepted => validOutlines := validOutlines + 1
    | .failed reason =>
      IO.eprintln s!"FAIL {s.name} {reason}, replay: lake exe fuzz font 1 {seed} {i}"
      return 1
    if (← IO.monoMsNow) - t₀ ≥ 300000 then
      IO.eprintln s!"font time budget exceeded after trial {i} (seed={seed})"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"font parseErrors={rejected} outlineErrors={outlineErrors} valid={validOutlines} elapsedMs={elapsed}"
  if rejected + outlineErrors + validOutlines != count ||
      (count ≥ 100000 && (rejected == 0 || validOutlines == 0)) then
    IO.eprintln "incomplete campaign or missing coverage"
    return 1
  return 0

private def parseArgs (args : List String) : Option (Nat × Nat × Nat) := do
  let "font" :: tail := args | none
  let nums ← tail.mapM String.toNat?
  guard (nums.length ≤ 3)
  let count := nums[0]?.getD 100000
  guard (count > 0)
  return (count, nums[1]?.getD 20261213, nums[2]?.getD 0)

/-- Run a bounded, reproducible campaign. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | some (count,seed,start) => fonts count seed start
  | none =>
    IO.eprintln "usage: lake exe fuzz font [cases [seed [start]]]"
    return 2
