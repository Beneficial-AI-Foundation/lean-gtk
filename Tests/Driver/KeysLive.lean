import LeanGtk.Driver.Run
import LeanGtk.View.Primitives

/-! # Keys of real layouts in a text field (Plan.md §4.10 B-6, docs/requests-plan-2.md §4.2)

Run only by `scripts/x11-keys.sh`, on a private Xvfb. The title of the window is `Keys: ` and the text
of the field, so the script reads back what was typed. Escape ends the program.
-/

namespace Tests.Driver.KeysLive
open LeanGtk LeanGtk.Driver

private inductive Msg where
  | edit (text : String)
  | key (e : KeyEvent)

private def program : Program String Msg Empty Unit where
  init := ("",[])
  update msg text := match msg with
    | .edit text => (text,[])
    | .key e => (text,if e.down && e.logical == .escape then [.quit] else [])
  subscriptions _ := [.rawKeys .key]
  scene text := Window s!"Keys: {text}" (TextField "Text" ⟨text,.edit⟩)

/-- Connect to `$DISPLAY`, which must be the private display that the script made. -/
def run : IO Unit := do
  let some name ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{name}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/x11-keys.sh")
  let stats ← Driver.run program {size := ⟨300,60⟩,scale := some .one,stopAfter := some 25000000000}
  if stats.code != 0 || stats.refused != 0 then throw (.userError s!"FAIL {repr stats}")

end Tests.Driver.KeysLive

/-- No arguments. -/
def main : IO Unit := Tests.Driver.KeysLive.run
