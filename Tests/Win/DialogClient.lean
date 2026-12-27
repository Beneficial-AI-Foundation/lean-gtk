import LeanGtk.App.Program
import LeanGtk.Backend.Mac.Panels
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # A program with a file dialog, for scripts/win-smoke.py (Plan.md §4.11 C-1, C-3)

F2 asks for a file, and the title tells the answer. F3 does the same and ends the program one second
later, while the dialog is still there.
-/

namespace Tests.Win.DialogClient
open LeanGtk

/-- A key with its activation, the end of a dialog, or the time to end. -/
inductive Msg where
  | gesture (event : Event) (act : UserActivation)
  | ended (result : Mac.Panels.Completion)
  | stop

/-- The model is the title. -/
def program : Program String Msg Empty Unit where
  init := ("Dialog", [])
  scene title := Window title (Spacer |>.background (Rgba.ofRgb 27 85 112))
  update
    | .gesture e act, s =>
      let ask := Cmd.openDialog act { id := 1, mode := .openFile, title := "lgtk smoke", types := ["png", "txt"] }
      match e.raw with
      | .key k => match k.logical with
        | .function 2 => (s, [ask])
        | .function 3 => (s, [ask, .after 1000000000 .stop])
        | _ => (s, [])
      | _ => (s, [])
    | .ended (.selected g), _ => ("Picked " ++ g.path, [])
    | .ended (.cancelled _), _ => ("Cancelled", [])
    | .ended (.failed _), _ => ("Failed", [])
    | .stop, s => (s, [.quit])
  subscriptions _ := [.activated Msg.gesture]

end Tests.Win.DialogClient
