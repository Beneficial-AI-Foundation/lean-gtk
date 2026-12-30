import LeanGtk
import Tests.Docs.Blocks
import Tests.Kit.Golden
import Tests.Tutorial.Check

/-! # Pictures of `docs/gallery/` (Plan.md §5, §9)

Each scene is one view, laid out and painted by the headless backend in the light and the dark
theme. `docs/gallery/README.md` prints the code between the marks beside the pictures.
`LGTK_GOLDEN_UPDATE=1` writes the pictures; without it they are compared byte for byte. -/

namespace Tests.Docs.Gallery
open LeanGtk

/-- What the controls of the gallery edit. Handlers are state transformers. -/
structure Model where
  name : String := "Ada"
  code : String := "1815"
  wifi : Bool := true
  backup : Bool := false
  size : String := "M"
  volume : Rat := 60
  copies : Int := 2
  city : Nat := 1
  open_ : Bool := true
  tab : String := "Notes"

private abbrev Msg := Update Model

private def nothing : Msg := id

-- doc: text
def text : View Msg :=
  VStack (alignment := .leading) (spacing := 10) do
    Text "Title" |>.font .title
    Text "Headline" |>.font .headline
    Text "Body text in the default font"
    Text "let x := 42" |>.font .monospaced
    Text "A caption in the secondary color" |>.font .caption |>.foreground .secondary
    Label "A label with a symbol" .info
    HStack do
      Chip "chip"
      Link "A link" nothing
-- doc: end

-- doc: buttons
def buttons : View Msg :=
  VStack (alignment := .leading) (spacing := 10) do
    HStack (spacing := 10) do
      Button "Standard" nothing
      Button.prominent "Prominent" nothing
    HStack (spacing := 10) do
      Button.plain "Plain" nothing
      Button.destructive "Destructive" nothing
    HStack (spacing := 10) do
      IconButton .pencil "Edit" nothing
      IconButton .trash "Delete" nothing
      Button "Disabled" nothing |>.disabled
-- doc: end

-- doc: choices
def choices (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 12) do
    HStack (spacing := 12) do
      Toggle "Wi-Fi" (bind% m.wifi)
      Checkbox "Back up now" (bind% m.backup)
    Picker "Size" (bind% m.size) #[("S","Small"),("M","Medium"),("L","Large")] .segmented
    RadioGroup "Size again" (bind% m.size) #[("S","Small"),("M","Medium"),("L","Large")]
-- doc: end

-- doc: values
def values (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 14) do
    HStack (spacing := 12) do
      Text "Volume"
      Slider "Volume" (bind% m.volume) 0 100 5 180
    Stepper "Copies" (bind% m.copies) 1 9
    ProgressView "Upload" m.volume 100 240
    Gauge "Disk" m.volume 100
-- doc: end

-- doc: fields
/-- Two rows: labels as wide as they need, fields with the rest of the width. -/
def labelled : Grid where
  columns := #[.auto, .fraction 1]
  rows := #[.auto, .auto]
  cells := #[⟨0,0,1,1⟩, ⟨1,0,1,1⟩, ⟨0,1,1,1⟩, ⟨1,1,1,1⟩]
  columnGap := 12
  rowGap := 8
  valid := by decide
  apart := by decide

def fields (m : Model) : View Msg :=
  Form do
    Section "Account" (footer := "Nothing here is saved.") do
      View.Grid (grid := some labelled) do
        (Text "Name").frame (alignment := {horizontal := .leading})
        TextField "Name" (bind% m.name)
        (Text "Access code").frame (alignment := {horizontal := .leading})
        SecureField "Access code" (bind% m.code)
-- doc: end

-- doc: list
def list (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 12) do
    ListView.selectable #[(0,"Lisbon"),(1,"Nairobi"),(2,"Osaka")] (·.1) (bind% m.city) (·.2)
      (label := "Cities")
      |>.frame (width := some 280) (height := some 110)
        (alignment := {horizontal := .leading, vertical := .top})
    DisclosureGroup "Details" (bind% m.open_) do
      Text "Shown while the group is open"
-- doc: end

-- doc: tabs
def tabs (m : Model) : View Msg :=
  TabView (bind% m.tab) #[("Notes","Notes"),("Files","Files"),("Tags","Tags")] fun tab =>
    (Text s!"The page {tab}").padding 16
-- doc: end

-- doc: dialog
def dialog : View Msg :=
  let window := (Text "The window behind the dialog").padding 20
    |>.frame (maxWidth := .infinity) (maxHeight := .infinity)
      (alignment := {horizontal := .leading, vertical := .top})
  ConfirmationDialog ⟨360,240⟩ window "delete"
    "Delete the note?" "This cannot be undone."
    (confirm := {title := "Delete", message := nothing, destructive := true})
    (cancel := nothing) (size := ⟨280,136⟩)
-- doc: end

-- doc: menu
def menu : View Msg :=
  Layer.stack ⟨360,180⟩ (Text "A menu, open below the pointer" |>.padding 20) #[
    ContextMenu "edit" "Edit" ⟨40,56,41,57⟩ ⟨150,90⟩
      [{key := "copy", title := "Copy", message := nothing,
        shortcut := some {key := .character 'c', control := true}},
       {key := "cut", title := "Cut", message := nothing, enabled := false},
       {key := "paste", title := "Paste", message := nothing}]]
-- doc: end

-- doc: canvas
def canvas : View Msg :=
  let bars := [30,55,42,80,66].zipIdx.map fun (h,i) =>
    DisplayList.roundedRect
      ⟨.ofPx (i*44),.ofPx (100-h),.ofPx (i*44+32),.ofPx 100⟩ 4 (.solid (.ofRgb 74 130 220))
  VStack (alignment := .leading) (spacing := 14) do
    Canvas (.container bars) ⟨210,100⟩ (label := some "Five bars")
    HStack (spacing := 14) do
      for symbol in [Symbol.sun, .moon, .star, .heart, .search, .calendar] do
        Icon symbol
-- doc: end

/-- A picture: its name and what it shows. -/
structure Scene where
  /-- File name without theme and suffix. -/
  name : String
  /-- The view, without padding, theme and background. -/
  view : Model → View Msg
  /-- Space around the view. Scenes that fill the window have none. -/
  pad : Len := 20
  /-- Device height of the picture. -/
  height : Nat

/-- Every scene of the page, in its order. -/
def scenes : List Scene := [
  ⟨"text",fun _ => text,20,260⟩, ⟨"buttons",fun _ => buttons,20,142⟩,
  ⟨"choices",choices,20,280⟩, ⟨"values",values,20,256⟩, ⟨"fields",fields,8,160⟩,
  ⟨"list",list,20,220⟩, ⟨"tabs",tabs,20,120⟩, ⟨"dialog",fun _ => dialog,0,240⟩,
  ⟨"menu",fun _ => menu,0,180⟩, ⟨"canvas",fun _ => canvas,20,180⟩]

/-- Device width of a component picture. -/
def width : Nat := 360

private def picture (fonts : LayoutFonts .default) (s : Scene) (theme : Theme) :
    Result ByteArray := do
  let view := fun m => ((s.view m).padding s.pad
    |>.frame (maxWidth := .infinity) (maxHeight := .infinity)
      (alignment := {horizontal := .leading, vertical := .top})
    |>.background .canvas |>.theme theme)
  let shot : UITest ByteArray := do (← launch (App.simple ({} : Model) view)).snapshot
  return (← UITest.run {fonts,width,height := s.height,background := theme.color .canvas} shot).1

/-- The tutorial's program after a few numbers. The largest one is still being factored. -/
private def notebook (fonts : LayoutFonts .default) (dark : Bool) : Result ByteArray := do
  let program := Tutorial.Notebook.program
  let start : Tutorial.Notebook.Model := {
    dark, next := 4, draft := "2024"
    entries := [⟨3,9223372036854775783,none,2⟩,
      ⟨2,360360,some (Tutorial.Notebook.factors 360360),0⟩,
      ⟨1,97,some [97],0⟩,⟨0,91,some [7,13],0⟩]}
  let shot : UITest ByteArray := do (← launch {program with init := (start,[])}).snapshot
  return (← UITest.run {fonts,width := 420,height := 480} shot).1

private def compare (name : String) (png : Result ByteArray) : IO Nat := do
  match png with
  | .error e => expect s!"docs/gallery/{name}.png: {e}" false
  | .ok bytes =>
    let path : System.FilePath := s!"{name}.png"
    match ← Kit.goldenCheck ("docs" / "gallery") path bytes (← Kit.goldenUpdateMode) with
    | .same => return 0
    | .written => IO.eprintln s!"  written: docs/gallery/{name}.png"; return 0
    | .missing | .differs .. =>
      expect s!"docs/gallery/{name}.png is not current; LGTK_GOLDEN_UPDATE=1 writes it" false

/-- Render each picture and compare it with the committed file. -/
def suite : Suite where
  name := "docs.gallery"
  run := do
    let fonts ← Driver.startupFonts none
    let mut n ← Docs.check ("docs" / "gallery" / "README.md")
    n := n + (← Docs.check ("docs" / "protected-buttons.md"))
    for (theme,t) in [(Theme.light,"light"),(.dark,"dark")] do
      for s in scenes do
        n := n + (← compare s!"{s.name}-{t}" (picture fonts s theme))
      n := n + (← compare s!"notebook-{t}" (notebook fonts (t == "dark")))
    return n

end Tests.Docs.Gallery
