import LeanGtk.App.Program
import LeanGtk.App.Restricted
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.Button

/-! # Interactive greeting (Plan.md §5.2, §7 phase 7, review/PLAN.md §1c) -/

namespace LeanGtk.Hello

/-- The button switches between the daytime and evening greetings. -/
def view (night : Bool) : View (Update Bool) :=
  (VStack (spacing := 14) do
    Icon (if night then .moon else .sun) (size := 32)
      |>.foreground (if night then .ofRgb 98 72 178 else .ofRgb 191 86 9)
    Text (if night then "Good evening!" else "Hello, Lean!")
      |>.font .title |>.foreground (.ofRgb 27 44 78)
    Button.prominent (if night then "Show sun" else "Show moon") (fun b => !b))
  |>.padding 22

/-- The program run by demo-hello, initially showing the sun. -/
def program : Program Bool (Update Bool) Empty Unit :=
  App.simple false view "Hello"

/-- The greeting needs only the three classes used by the window runtime.
Display discovery, settings, fonts and credentials are separate host grants. -/
def profile : Windows.Restricted.Profile where
  policy := ⟨[.display, .scheduling, .shutdown]⟩
  display := by decide
  scheduling := by decide
  shutdown := by decide

end LeanGtk.Hello
