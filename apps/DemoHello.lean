import LeanGtk.Driver.App
import LeanGtk.App.Hello

/-! # Interactive greeting (Plan.md §5.2, §7 phase 7) -/
open LeanGtk

/-- Toggle a single piece of app state from a native button. -/
def main : IO UInt32 :=
  App.run Hello.program {size := ⟨300,196⟩, background := .ofRgb 247 249 254}
