import LeanGtk.Driver.Run
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField

/-! # Copy, cut and paste in the fields of a real Win32 window (Plan.md §4.6 H-10, §4.10 B-7, §4.11 C-1;
docs/requests-plan-2.md §4.3)

`scripts/win-clipboard.py --fields` starts it as `tests --win-field`, in a window station of its own, and
gives it keys. The program has a field of one line and a field for a password. It knows nothing of the
clipboard: it has no command and no shortcut for it. Its title shows how many keys went down and what the
program was told of both fields, so the script reads back the effect of every key. The password in a title
is for this test alone. Escape ends the program. `Tests/Win/Clipboard.lean` gives the same program the same
keys without a window.
-/

namespace Tests.Win.FieldLive
open LeanGtk LeanGtk.Driver

/-- The number of keys that went down, and the texts of the fields. -/
structure Model where
  keys : Nat := 0
  line : String := ""
  secret : String := ""

/-- What the program is told. -/
inductive Msg where
  | line (text : String)
  | secret (text : String)
  | key (event : KeyEvent)

/-- The title for a state of the program. -/
def title (m : Model) : String := s!"Field {m.keys} [{m.line}] [{m.secret}]"

/-- The program. -/
def program : Program Model Msg Empty Unit where
  init := ({}, [])
  update
    | .line line, m => ({ m with line }, [])
    | .secret secret, m => ({ m with secret }, [])
    | .key e, m => if !e.down then (m, [])
      else ({ m with keys := m.keys + 1 }, if e.logical == .escape then [.quit] else [])
  subscriptions _ := [.rawKeys .key]
  scene m := Window (title m) (VStack do
    TextField "Line" ⟨m.line, .line⟩
    SecureField "Secret" ⟨m.secret, .secret⟩)

/-- Run it. The driver must not refuse anything. Needs Windows. -/
def run : IO Unit := do
  unless System.Platform.isWindows do throw (.userError "needs Windows")
  let stats ← Driver.run program { size := ⟨320, 120⟩, stopAfter := some 100000000000 }
  if stats.code != 0 || stats.refused != 0 then throw (.userError s!"FAIL the run: {repr stats}")

end Tests.Win.FieldLive
