import Tests.Apps.Counter

/-! # Keyed Todo rows, insertion, completion and deletion (Plan.md §5.3, §5.9) -/

namespace Tests.Apps.Todo

open LeanGtk

private def ink := Rgba.ofRgb 19 57 52
private def teal := Rgba.ofRgb 14 100 85
private def paper := Rgba.ofRgb 238 246 241
private def muted := Rgba.ofRgb 73 100 91

private structure Item where
  id : Nat
  title : String
  done : Bool := false

private structure Model where
  next : Nat := 2
  items : List Item := [⟨0,"Buy oats",false⟩,⟨1,"Water basil",false⟩]
  draft : String := ""

private inductive Msg where
  | write (s : String)
  | add
  | toggle (id : Nat)
  | clear

private def update (msg : Msg) (m : Model) : Model :=
  match msg with
  | .write s => {m with draft := s}
  | .add =>
    let title := m.draft.trimAscii.toString
    if title.isEmpty then m else
      {next := m.next+1, items := m.items ++ [⟨m.next,title,false⟩]}
  | .toggle id =>
    {m with items := m.items.map fun i => if i.id == id then {i with done := !i.done} else i}
  | .clear => {m with items := m.items.filter (!·.done)}

private def row (item : Item) : View Msg :=
  (HStack (spacing := 14) do
    Button (if item.done then "Undo" else "Done") (.toggle item.id)
      |>.font .caption |>.accessibilityLabel ((if item.done then "Reopen " else "Finish ") ++ item.title)
      |>.background (if item.done then .ofRgb 218 234 224 else .ofRgb 255 255 255)
    Text item.title |>.foreground (if item.done then muted else ink))
    |>.insets {top := 5,bottom := 5}

private def view (m : Model) : View Msg :=
  let complete := m.items.countP (·.done)
  (VStack (alignment := .leading) (spacing := 14) do
    HStack (spacing := 18) do
      Text "Today" |>.font .title |>.foreground ink
      Text s!"{complete} of {m.items.length} done" |>.font .caption |>.foreground muted
    HStack (spacing := 12) do
      TextField "New task" ⟨m.draft,.write⟩
      Button "Add" .add |>.disabled m.draft.trimAscii.isEmpty
        |>.foreground (.ofRgb 255 255 255) |>.background teal
    ForEach m.items Item.id row
    if complete > 0 then Button "Clear completed" .clear |>.font .caption)
    |>.padding 20

private def program : Program Model Msg Empty Unit where
  init := ({},[])
  update msg m := (update msg m,[])
  scene m := Window "Todo" (view m)

/-- Address controls by accessible label, including after earlier siblings disappear. -/
def script : UITest Unit := do
  let app ← launch program
  app.type (.textField "New task") "Pack lunch"
  app.tap (.button "Add")
  app.expect (.text "0 of 3 done")
  app.tap (.button "Finish Buy oats")
  app.expect (.text "1 of 3 done")
  app.expectSnapshot "todo-progress"
  app.tap (.button "Reopen Buy oats")
  app.expect (.text "0 of 3 done")
  app.tap (.button "Finish Buy oats")
  app.tap (.button "Clear completed")
  app.expect (.text "0 of 2 done")
  app.tap (.button "Finish Pack lunch")
  app.expect (.button "Reopen Pack lunch")
  app.expect (.text "Water basil")
  app.expect (.text "1 of 2 done")
  app.expectSnapshot "todo-cleared"

/-- Check the keyed list before and after removing a completed sibling. -/
def suite : Suite := ⟨"apps.todo",checkScript 220 270 paper script⟩

end Tests.Apps.Todo
