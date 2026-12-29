import LeanGtk.App.Restricted
import LeanGtk.App.Hello
import LeanGtk.View.Builder
import LeanGtk.View.Primitives

/-! # A restricted program that tries to read the clipboard (Plan.md §4.11 C-1, C-5, review/PLAN.md §2)

`scripts/test-restricted-clipboard.py` runs it on a private display and owns the clipboard there. The title
shows what the program knows, so that the script can wait for it. -/

namespace Tests.X11.RestrictedClipboard
open LeanGtk Windows.Restricted

/-- The text of the field, and the texts that a command brought. -/
structure Model where
  field : String := ""
  command : String := ""

/-- The field changed, a read of the program itself ended, or a key was pressed. -/
inductive Msg where
  | field (text : String)
  | command (text : String)
  | gesture (event : Event) (act : UserActivation)

private def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .field text,m => ({m with field := text},[])
  | .command text,m => ({m with command := m.command ++ text},[])
  | .gesture e act,m =>
    match e.raw with
    | .key k =>
      match k.logical with
      | .function 3 => (m,[.clipboardRead .command])
      | .function 4 => (m,[.clipboardWrite act "copied"])
      | .escape => (m,[.quit])
      | _ => (m,[])
    | _ => (m,[])

/-- It asks for the clipboard at the start and at each F3. F4 copies and Escape ends it. -/
def program : Program Model Msg Empty Unit where
  init := ({},[.clipboardRead .command])
  update
  subscriptions _ := [.activated .gesture]
  scene m := Window s!"Reads-{m.field}-{m.command}" (TextField "Field" ⟨m.field,.field⟩)

/-- What the window needs, and these classes. -/
def profile (classes : List Capability) : Result Profile :=
  Windows.Restricted.profile ⟨classes ++ Hello.profile.policy.grants⟩

end Tests.X11.RestrictedClipboard
