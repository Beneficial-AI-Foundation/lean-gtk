import Tests.Apps.Counter

/-! # Form validation and keyboard navigation (Plan.md §5.9, §9) -/

namespace Tests.Apps.Form

open LeanGtk

private def ink := Rgba.ofRgb 53 35 80
private def plum := Rgba.ofRgb 112 53 137
private def paper := Rgba.ofRgb 250 246 252
private def muted := Rgba.ofRgb 98 89 107

private structure Model where
  name : String := ""
  city : String := ""
  submitted : Bool := false

private inductive Msg where
  | name (s : String)
  | city (s : String)
  | submit
  | edit

private def update (msg : Msg) (m : Model) : Model :=
  match msg with
  | .name s => {m with name := s, submitted := false}
  | .city s => {m with city := s, submitted := false}
  | .submit => {m with submitted := true}
  | .edit => {m with submitted := false}

private def valid (m : Model) : Bool := !m.name.trimAscii.isEmpty && !m.city.trimAscii.isEmpty

private def label (s : String) : View Msg := Text s |>.font .caption |>.foreground muted

private def view (m : Model) : View Msg :=
  (VStack (spacing := 13) (alignment := .leading) do
    label "PRINT WORKSHOP"
    if m.submitted && valid m then
      Text "Badge ready" |>.font .title |>.foreground ink
      (VStack (spacing := 4) (alignment := .leading) do
        Text m.name |>.font .headline |>.foreground plum
        Text m.city |>.foreground ink)
        |>.padding 16 |>.background (.ofRgb 239 226 246)
      Button "Edit details" .edit
    else
      Text "Make a badge" |>.font .title |>.foreground ink
      HStack (spacing := 16) do
        (VStack (spacing := 5) (alignment := .leading) do
          label "Name"
          TextField "Full name" ⟨m.name,.name⟩) |>.frame (width := some 130) (alignment := {horizontal := .leading})
        VStack (spacing := 5) (alignment := .leading) do
          label "City"
          TextField "Home city" ⟨m.city,.city⟩
      if m.submitted then
        Text "Enter a name and city." |>.font .caption |>.foreground (.ofRgb 162 38 75)
      else label "Both fields are required."
      Button "Create badge" .submit |>.foreground (.ofRgb 255 255 255) |>.background plum)
    |>.padding 22

private def program : Program Model Msg Empty Unit where
  init := ({},[])
  update msg m := (update msg m,[])
  scene m := Window "Workshop" (view m)

/-- Check a rejected submission, correct a typo, submit by keyboard and edit again. -/
def script : UITest Unit := do
  let app ← launch program
  app.type (.textField "Full name") "Ada Lovelace"
  app.tap (.button "Create badge")
  app.expect (.text "Enter a name and city.")
  app.expectSnapshot "form-required"
  app.type (.textField "Home city") "Londonx"
  app.key .backspace
  app.expect (.text "London")
  app.key .tab
  app.key .enter
  app.expect (.text "Badge ready")
  app.expect (.text "Ada Lovelace")
  app.expect (.text "London")
  app.expectSnapshot "form-badge"
  app.tap (.button "Edit details")
  app.expect (.textField "Home city")
  app.expect (.text "London")

/-- Full workflow through the same update and presentation code as native hosts. -/
def suite : Suite := ⟨"apps.form",checkScript 290 240 paper script⟩

end Tests.Apps.Form
