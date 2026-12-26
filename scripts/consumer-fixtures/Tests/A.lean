import LeanGtk
import Tests.Fuzz.Common

/-! # A small program of the consumer and its test (task 23.1) -/

namespace Tests.A
open LeanGtk

/-- A line of text. -/
def view (_ : Unit) : View (Update Unit) :=
  (Text s!"Hello from the {Tests.Fuzz.Common.owner}" |>.font .title).padding 20

/-- Find the text and draw the window as a PNG file. -/
def script : UITest ByteArray := do
  let app ← launch (App.simple () view "Consumer")
  app.expect (.text "Hello from the consumer")
  app.snapshot

end Tests.A
