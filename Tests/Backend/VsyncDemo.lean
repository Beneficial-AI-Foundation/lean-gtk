import LeanGtk.App.NesShell
import LeanGtk.Driver.Run

/-! # Lantern Bay with the switch for vsync (Plan.md §1.4 R-NES-8, task 19.3b)

`timer` and `vsync` play the real program without sound until the window closes, for the paired
runs of `scripts/pacing-test.sh --demo`. `check` runs twice for two seconds with a timer of only
40 Hz. The timer cannot draw more than that. If the display leads, there are about 60 frames a
second, so the rate shows which of the two decided. Use a private display only.
-/

open LeanGtk LeanGtk.NesShell

private def play (interval : Duration) (vsync : Bool) (seconds : Option Nat) : IO Driver.Stats :=
  Driver.run (program {}) {
    size := ⟨256,240⟩,interval,applicationName := "Lantern Bay",vsync
    stopAfter := seconds.map (· * 1000000000)} fun | .audio r => Audio.silent r

/-- See above. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["timer"] => return (← play (tickTime 1) false none).code
  | ["vsync"] => return (← play (tickTime 1) true none).code
  | ["check"] =>
    -- The timer cannot reach 44, with its first frame and one from the grid. A busy machine can
    -- keep the display's rate below that, so there are three attempts.
    for vsync in [false,true,true,true] do
      let s ← play 25000000 vsync (some 2)
      if s.code != 0 || s.elapsed == 0 then return 3
      let rate := s.frames * 1000000000 / s.elapsed
      IO.println s!"  switch {if vsync then "on" else "off"}, timer 40 Hz: {s.frames} frames, {rate} per second"
      if !vsync && rate ≥ 44 then return 4
      if vsync && rate ≥ 44 then return 0
    return 5
  | _ => return 2
