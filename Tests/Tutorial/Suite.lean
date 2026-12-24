import Tests.Docs.Blocks
import Tests.Tutorial.Input
import Tests.Tutorial.List
import Tests.Tutorial.Task
import Tests.Tutorial.Timer
import Tests.Tutorial.Check

/-! # The tutorial's code (`docs/tutorial.md`, Plan.md §5.9, §9)

The blocks of the page are the marked parts of the modules beside this one. The programs of the
steps run here without a display. `Hello.lean` is the root of an executable and is compiled by
`lake build Tests` only. -/

namespace Tests.Tutorial
open LeanGtk

private def number : Query := .textField "Number"

private def step2 : UITest Unit := do
  let app ← launch Input.program
  app.type number "12"
  app.expect (.text "12 is even")
  app.tap (.button "Clear")
  app.expect (.text "Type a whole number from 2 up")

private def step3 : UITest Unit := do
  let app ← launch List.program
  for n in ["12","7"] do
    app.type number n
    app.tap (.button "Add")
  app.tap (.button "Remove 12")
  app.expect (.text "7")

private def step4 : UITest Unit := do
  let app ← launch (Check.immediate Task.program)
  app.type number "360"
  app.tap (.button "Add")
  app.expect (.text "2 × 2 × 2 × 3 × 3 × 5")

private def step5 : UITest Unit := do
  let app ← launch Timer.program
  app.type number "91"
  app.tap (.button "Add")
  app.advance Timer.second
  app.expect (.text "working, 1 s")

/-- A row added to a nonempty list fades in: the picture right after the tap differs from the settled one. -/
private def fades : UITest Bool := do
  let app ← launch (Check.immediate Notebook.program)
  app.type number "91"
  app.tap (.button "Add")
  Check.settle app
  app.type number "97"
  app.tap (.button "Add")
  let first ← app.snapshot
  app.advance 100000000
  let middle ← app.snapshot
  for _ in [:10] do app.advance 100000000
  return first != middle && middle != (← app.snapshot)

private def passes {α : Type} (label : String) (r : Result α) (ok : α → Bool) : IO Nat :=
  match r with
  | .ok a => expect s!"tutorial: {label}" (ok a)
  | .error e => expect s!"tutorial: {label}: {e}" false

/-- The page shows the code of these modules, and the program of every step works. -/
def suite : Suite where
  name := "docs.tutorial"
  run := do
    let fonts ← Driver.startupFonts none
    let cfg : UITest.Config := {fonts, width := 420, height := 480}
    let mut n ← Docs.check ("docs" / "tutorial.md")
    for (label,script) in [("input",step2),("list",step3),("task",step4),("timer",step5),
        ("waiting",Check.waiting)] do
      n := n + (← passes label (UITest.run cfg script) fun _ => true)
    n := n + (← passes "script" (UITest.run cfg Check.script) fun _ => true)
    n := n + (← passes "fade" (UITest.run cfg fades) (·.1))
    return n

end Tests.Tutorial
