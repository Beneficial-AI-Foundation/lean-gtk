import LeanGtk.Driver.App
import Tests.Apps.Counter

/-! # Native Counter (Plan.md §5.2, §7 phase 7)
Share the headless script's program, logical extent and clear color.
-/
open LeanGtk Tests.Apps.Counter

/-- Run the same Counter as the headless golden. -/
def main : IO UInt32 :=
  App.run program {size := ⟨Len.ofPx width, Len.ofPx height⟩, background := paper}
