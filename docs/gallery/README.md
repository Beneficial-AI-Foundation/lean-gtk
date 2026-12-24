# Gallery

The common controls, in the light and the dark theme. The library drew these pictures without a
display, from the code beside them. The test suite `docs.gallery` draws them again and compares
every byte.

In the code, `m` is the state and `nothing` is an action that does nothing. `Msg` is the message
type, here a function from state to state. All of it is in
[Tests/Docs/Gallery.lean](../../Tests/Docs/Gallery.lean). To learn how a program is put together,
start with the [tutorial](../tutorial.md). [Widgets](../api/widgets.md) has the full list of controls.

## Text

Fonts for each purpose, a label with a symbol, a chip and a link.

| Light | Dark |
| --- | --- |
| ![Text, light](text-light.png) | ![Text, dark](text-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#text -->
```lean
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
```

## Buttons

Four button styles, icon buttons, and a button that is turned off.

| Light | Dark |
| --- | --- |
| ![Buttons, light](buttons-light.png) | ![Buttons, dark](buttons-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#buttons -->
```lean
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
```

## Choices

A switch, a checkbox, and the same choice as segments and as a list of radio buttons.

| Light | Dark |
| --- | --- |
| ![Choices, light](choices-light.png) | ![Choices, dark](choices-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#choices -->
```lean
def choices (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 12) do
    HStack (spacing := 12) do
      Toggle "Wi-Fi" (bind% m.wifi)
      Checkbox "Back up now" (bind% m.backup)
    Picker "Size" (bind% m.size) #[("S","Small"),("M","Medium"),("L","Large")] .segmented
    RadioGroup "Size again" (bind% m.size) #[("S","Small"),("M","Medium"),("L","Large")]
```

## Values

A slider, a stepper, a progress bar and a gauge.

| Light | Dark |
| --- | --- |
| ![Values, light](values-light.png) | ![Values, dark](values-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#values -->
```lean
def values (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 14) do
    HStack (spacing := 12) do
      Text "Volume"
      Slider "Volume" (bind% m.volume) 0 100 5 180
    Stepper "Copies" (bind% m.copies) 1 9
    ProgressView "Upload" m.volume 100 240
    Gauge "Disk" m.volume 100
```

## Fields

A form with a text field and a field that hides its text. The grid makes both fields fill the width.

| Light | Dark |
| --- | --- |
| ![Fields, light](fields-light.png) | ![Fields, dark](fields-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#fields -->
```lean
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
```

## Lists

A list with one selected row, and a group that opens and closes.

| Light | Dark |
| --- | --- |
| ![Lists, light](list-light.png) | ![Lists, dark](list-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#list -->
```lean
def list (m : Model) : View Msg :=
  VStack (alignment := .leading) (spacing := 12) do
    ListView.selectable #[(0,"Lisbon"),(1,"Nairobi"),(2,"Osaka")] (·.1) (bind% m.city) (·.2)
      (label := "Cities")
      |>.frame (width := some 280) (height := some 110)
        (alignment := {horizontal := .leading, vertical := .top})
    DisclosureGroup "Details" (bind% m.open_) do
      Text "Shown while the group is open"
```

## Tabs

Pages behind tabs. Only the chosen page is built.

| Light | Dark |
| --- | --- |
| ![Tabs, light](tabs-light.png) | ![Tabs, dark](tabs-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#tabs -->
```lean
def tabs (m : Model) : View Msg :=
  TabView (bind% m.tab) #[("Notes","Notes"),("Files","Files"),("Tags","Tags")] fun tab =>
    (Text s!"The page {tab}").padding 16
```

## Dialog

A question that blocks the window behind it.

| Light | Dark |
| --- | --- |
| ![Dialog, light](dialog-light.png) | ![Dialog, dark](dialog-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#dialog -->
```lean
def dialog : View Msg :=
  let window := (Text "The window behind the dialog").padding 20
    |>.frame (maxWidth := .infinity) (maxHeight := .infinity)
      (alignment := {horizontal := .leading, vertical := .top})
  ConfirmationDialog ⟨360,240⟩ window "delete"
    "Delete the note?" "This cannot be undone."
    (confirm := {title := "Delete", message := nothing, destructive := true})
    (cancel := nothing) (size := ⟨280,136⟩)
```

## Menu

A menu beside a point of the window. "Cut" is turned off.

| Light | Dark |
| --- | --- |
| ![Menu, light](menu-light.png) | ![Menu, dark](menu-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#menu -->
```lean
def menu : View Msg :=
  Layer.stack ⟨360,180⟩ (Text "A menu, open below the pointer" |>.padding 20) #[
    ContextMenu "edit" "Edit" ⟨40,56,41,57⟩ ⟨150,90⟩
      [{key := "copy", title := "Copy", message := nothing,
        shortcut := some {key := .character 'c', control := true}},
       {key := "cut", title := "Cut", message := nothing, enabled := false},
       {key := "paste", title := "Paste", message := nothing}]]
```

## Drawing

A drawing made of shapes, and some of the built-in symbols.

| Light | Dark |
| --- | --- |
| ![Drawing, light](canvas-light.png) | ![Drawing, dark](canvas-dark.png) |

<!-- code: Tests/Docs/Gallery.lean#canvas -->
```lean
def canvas : View Msg :=
  let bars := [30,55,42,80,66].zipIdx.map fun (h,i) =>
    DisplayList.roundedRect
      ⟨.ofPx (i*44),.ofPx (100-h),.ofPx (i*44+32),.ofPx 100⟩ 4 (.solid (.ofRgb 74 130 220))
  VStack (alignment := .leading) (spacing := 14) do
    Canvas (.container bars) ⟨210,100⟩ (label := some "Five bars")
    HStack (spacing := 14) do
      for symbol in [Symbol.sun, .moon, .star, .heart, .search, .calendar] do
        Icon symbol
```

## A whole program

The factor notebook that the [tutorial](../tutorial.md) builds.

| Light | Dark |
| --- | --- |
| ![Notebook, light](notebook-light.png) | ![Notebook, dark](notebook-dark.png) |
