import LeanGtk.Driver.App
import Tests.Scenes.Editor

/-! # Letterpress, the interactive editor on X11 (Plan.md §4.4 T-3, T-8, §7 phase 11)

Run lake exe demo-editor on a local X11 display. Edit the proof, drag to
select, or use the find field and F3 / Shift+F3 to cycle through matches.
-/

open LeanGtk Tests.Scenes.Editor

/-- Open the same window exercised by Tests.Apps.Editor. -/
def main : IO UInt32 :=
  App.run program {size,applicationName := "Letterpress",background := paper}
