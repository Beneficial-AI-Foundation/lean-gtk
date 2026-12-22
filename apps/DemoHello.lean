import LeanGtk.Driver.App
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.Button

/-! # Interactive greeting (Plan.md §5.2, §7 phase 7) -/
open LeanGtk

/-- Toggle a single piece of app state from a native button. -/
def main : IO UInt32 :=
  let view := fun (night : Bool) =>
    (VStack (spacing := 14) do
      Icon (if night then .moon else .sun) (size := 32)
        |>.foreground (if night then .ofRgb 98 72 178 else .ofRgb 191 86 9)
      Text (if night then "Good evening!" else "Hello, Lean!")
        |>.font .title |>.foreground (.ofRgb 27 44 78)
      Button.prominent (if night then "Show sun" else "Show moon") (fun b => !b))
    |>.padding 22
  App.run (App.simple false view "Hello") {size := ⟨300,196⟩, background := .ofRgb 247 249 254}
