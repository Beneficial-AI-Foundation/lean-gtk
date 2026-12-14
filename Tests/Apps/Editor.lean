import Tests.Apps.Counter
import Tests.Scenes.Editor

/-! # Letterpress runtime script and full-window goldens (Plan.md §4.4 T-3, T-8, §5.9) -/

namespace Tests.Apps.Editor
open LeanGtk Tests.Scenes.Editor

private def require (ok : Bool) (message : String) : UITest Unit :=
  ⟨fun ctx => if ok then .ok ((),ctx) else .error (.invalidArgument message)⟩

private def proof := Query.role (.custom "EditableTextEditor") "Proof text"
private def ctrl : Modifiers := {control := true}

private def checkText (app : UITest.App) (expected : String) : UITest Unit := do
  require ((← app.find proof).text == expected) "unexpected logical manuscript"

-- Actual visual boundary coordinates relative to the installed editor.
-- The first paragraph wraps, putting the bilingual line below a blank row.
private def greeting (app : UITest.App) : UITest Unit := do
  let r := (← app.find proof).frame
  let right : Point := ⟨r.x1-1,r.y0+98⟩
  let left : Point := ⟨r.x1-41,r.y0+98⟩
  app.event (.pointer {action := .move,position := right})
  app.event (.pointer {action := .down 1,position := right})
  app.event (.pointer {action := .move,position := left})
  app.event (.pointer {action := .up 1,position := left})
  app.expectSnapshot "editor-selection"
  app.event (.text (.commit "Hi"))
  checkText app (sample.replace "שלום עולם" "Hi עולם")
  app.key (.character 'z') ctrl
  checkText app sample
  app.key .home
  app.key .left
  app.event (.text (.commit "!"))
  checkText app (sample.replace "שלום עולם" "ש!לום עולם")
  app.key (.character 'z') ctrl
  checkText app sample

/-- Reach search, drag across the RTL run, exercise physical movement, and
edit and undo across a soft line. Each captured PNG comes from the runtime. -/
def script : UITest Unit := do
  let app ← launch program
  app.expect (.text "1 of 3")
  app.expectSnapshot "editor-start"
  app.tap (.button "Next")
  app.expect (.text "2 of 3")
  app.tap (.textField "Find")
  app.key (.character 'a') ctrl
  app.event (.text (.commit "hello"))
  app.expect (.text "1 of 2")
  app.key (.function 3) {shift := true}
  app.expect (.text "2 of 2")
  app.expectSnapshot "editor-search"
  app.key (.function 3)
  app.expect (.text "1 of 2")
  greeting app
  app.key .home ctrl
  app.key .end {shift := true}
  app.event (.text (.commit "Our first "))
  let edited := sample.replace
    "We rolled a thin layer of indigo ink across the plate and pulled the first " "Our first "
  checkText app edited
  app.expectSnapshot "editor-edited"
  app.key (.character 'z') ctrl
  checkText app sample
  app.key (.character 'z') {ctrl with shift := true}
  checkText app edited

private def sampleLayout : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default sample | return false
  let .ok e := layout b | return false
  let .ok visual := BidiLayout.ofEditor e | return false
  let .ok s := FindBar.start b "ink" | return false
  let some rtl := visual.rows[3]? | return false
  return rtl.rtl && visual.rows.size == 8 && e.scroll.y == 0 && s.results.hits.size == 3 &&
    s.results.hits.all (fun h => (visual.spans h.start h.stop).size == h.stop-h.start) &&
    (visual.rows.all fun r => r.visual.glyphs.all fun g => !g.missing || !g.visible)

/-- Validate sample coverage, replay all inputs, then compare the four captures. -/
def suite : Suite where
  name := "apps.editor"
  run := do
    let failures ← expect "wrapped proof, resolved glyphs and visible ink" sampleLayout
    return failures + (← checkScript 744 552 paper script)

end Tests.Apps.Editor
