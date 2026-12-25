import LeanGtk.App.Program
import LeanGtk.View.Primitives

/-! # A program that shows the user's settings in its title, for scripts/win-smoke.py (Plan.md §4.9 X-7) -/

namespace Tests.Win.LookClient
open LeanGtk

/-- The model is the title. -/
def program : Program String Appearance Empty Unit where
  init := ("Look", [])
  scene title := Window title (Text "Look")
  update a _ := (s!"Look dark={a.dark} contrast={a.highContrast} still={a.reduceMotion} text={a.textScale}", [])
  subscriptions _ := [.appearance id]

end Tests.Win.LookClient
