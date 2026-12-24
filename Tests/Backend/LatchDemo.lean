import LeanGtk.Driver.App
import Tests.Apps.Counter

/-! # Counter with the switch for late latching (Plan.md §8.2, §8.4, task 19.4b)

Both arms of the paired runs of `scripts/latency-test.sh --pair` come from this one program: `off`,
`on`, and `vsync` for latching together with vsync pacing. Use a private display only.
-/

open LeanGtk Tests.Apps.Counter

/-- See above. -/
def main (args : List String) : IO UInt32 := do
  let cfg : Driver.Config := {size := ⟨Len.ofPx width,Len.ofPx height⟩,background := paper}
  match args with
  | ["off"] => App.run program cfg
  | ["on"] => App.run program {cfg with latching := true}
  | ["vsync"] => App.run program {cfg with latching := true,vsync := true}
  | _ => return 2
