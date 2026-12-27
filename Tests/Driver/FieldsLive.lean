import LeanGtk.Driver.Run
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor

/-! # Copy, cut and paste between the fields of real programs (Plan.md §4.6 H-10, §4.10 B-7,
docs/requests-plan-2.md §4.3)

Run only by `scripts/x11-fields.sh`, on a private Xvfb. The program has two windows. The first one has a
field of one line, a field for a password and an editor of several lines, each in a row of its own. The
second one has a field of one line. The titles show the texts, so the script reads back what the program
was told. The password in a title is for this test alone. The program knows nothing of the clipboard: it
has no command and no shortcut for it. Escape closes the second window, and in the first one it ends the
program.
-/

namespace Tests.Driver.FieldsLive
open LeanGtk LeanGtk.Driver

private structure Model where
  line : String := ""
  secret : String := ""
  area : String := ""
  other : String := ""

private inductive Msg where
  | line (text : String)
  | secret (text : String)
  | area (text : String)
  | other (text : String)
  | key (main : Bool) (e : KeyEvent)

-- A title has one line. Of a long text it shows the length and the last characters.
private def shown (text : String) : String :=
  let text := text.replace "\n" "⏎"
  if text.length ≤ 40 then text else s!"#{text.length}:{text.drop (text.length-4)}"

private def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .line text,m => ({m with line := text},[])
  | .secret text,m => ({m with secret := text},[])
  | .area text,m => ({m with area := text},[])
  | .other text,m => ({m with other := text},[])
  | .key main e,m => (m,if e.down && e.logical == .escape then [if main then .quit else .closeWindow] else [])

private def editor (font : Face .default) (text : String) : View Msg := Id.run do
  let .ok b := TextBuffer.ofString .default text | return Text "too long"
  let .ok e := EditorLayout.make {primary := font} b ⟨380,60⟩ 16 20 | return Text "no layout"
  return TextEditor.editable "Area" e .area

private def program (font : Face .default) (name : String) : Program Model Msg Empty Unit where
  init := ({},[])
  update := update
  subscriptions _ := [.inWindow .main (.rawKeys (.key true)),.inWindow (.named "other") (.rawKeys (.key false))]
  scene m :=
    (Window s!"{name} 1 line={shown m.line} secret={shown m.secret} area={shown m.area}"
      (VStack (spacing := 0) do
        TextField "Line" ⟨m.line,.line⟩ |>.frame (width := some 380) (height := some 40)
        SecureField "Secret" ⟨m.secret,.secret⟩ |>.frame (width := some 380) (height := some 40)
        editor font m.area |>.frame (width := some 380) (height := some 60))).addWindow
      (.named "other") s!"{name} 2 line={shown m.other}"
      (TextField "Other" ⟨m.other,.other⟩ |>.frame (width := some 280) (height := some 40))
      {initial := some ⟨300,40⟩}

/-- Connect to `$DISPLAY`, which must be the private display that the script made. The driver must count
exactly this many refusals: one for each read that ended without a text. -/
def run (name : String) (refused : Nat) : IO Unit := do
  let some display ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{display}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/x11-fields.sh")
  let .ok font := Face.parse .default (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf")
    | throw (.userError "font")
  let stats ← Driver.run (program font name)
    {size := ⟨400,140⟩,scale := some .one,stopAfter := some 90000000000}
  if stats.code != 0 || stats.refused != refused then throw (.userError s!"FAIL {repr stats}")

end Tests.Driver.FieldsLive

/-- The first word of the titles, and the number of refusals to expect. -/
def main : List String → IO Unit
  | [name,refused] => do
    let some n := refused.toNat? | throw (.userError "usage: NAME REFUSALS")
    Tests.Driver.FieldsLive.run name n
  | _ => throw (.userError "usage: NAME REFUSALS")
