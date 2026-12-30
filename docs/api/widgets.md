<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->

# Widgets

Controls show a value and send a message; they keep no copy of the value. Most take a
[`Binding`](view.md#binding) and a title that is also the accessible name.

[All pages](README.md)

## LeanGtk.Widgets.Text

Defined in [LeanGtk/Widgets/Text.lean](../../LeanGtk/Widgets/Text.lean).

### `Label`

```lean
def Label {μ : Type} (title : String) (symbol : Symbol) (iconSize : Len := 18) : View μ
```

Pair a title with a leading symbol. The stack follows layout direction
and both parts inherit the surrounding foreground.

### `Link`

```lean
def Link {μ : Type} (title : String) (action : μ) : View μ
```

A named, underlined link. Pointer, Enter, Space and accessibility activation
send the same application message. Opening a destination is an application effect.
Blank titles use a visible fallback so the link always has a name.

### `Chip`

```lean
def Chip {μ : Type} (tag : String) : View μ
```

A noninteractive caption with a pill outline. Contrast and type size follow
the current palette and text-scale environment.

## LeanGtk.Widgets.Button

Defined in [LeanGtk/Widgets/Button.lean](../../LeanGtk/Widgets/Button.lean).

### `Button.styled`

```lean
def Button.styled {μ : Type} (label : String) (action : μ) (style : ButtonStyle) : View μ
```

Choose a local button appearance without introducing a wrapper node.

### `Button.standard`

```lean
def Button.standard {μ : Type} (label : String) (action : μ) : View μ
```

Reset an inherited appearance to the neutral control fill.

### `Button.prominent`

```lean
def Button.prominent {μ : Type} (label : String) (action : μ) : View μ
```

A high-emphasis action with the inherited tint as its resting fill.

### `Button.plain`

```lean
def Button.plain {μ : Type} (label : String) (action : μ) : View μ
```

An unobtrusive action with a transparent resting background.

### `Button.destructive`

```lean
def Button.destructive {μ : Type} (label : String) (action : μ) : View μ
```

A destructive appearance. The application remains responsible for confirmation.

### `IconButton`

```lean
def IconButton {μ : Type} (symbol : Symbol) (label : String) (action : μ) : View μ
```

An icon-only button with a required spoken label. A centred vector symbol
uses the resolved button foreground and leaves room for the focus ring.

## LeanGtk.Widgets.Icon

Defined in [LeanGtk/Widgets/Icon.lean](../../LeanGtk/Widgets/Icon.lean).

### `Icon`

```lean
def Icon {μ : Type} (symbol : Symbol) (size : Len := 24) (label : Option String := none) : View μ
```

A scalable icon in logical pixels. Give standalone icons an accessible label.

## LeanGtk.Widgets.Toggle

Defined in [LeanGtk/Widgets/Toggle.lean](../../LeanGtk/Widgets/Toggle.lean).

### `Toggle`

```lean
def Toggle {μ : Type} (title : String) (isOn : Binding Bool μ) : View μ
```

Switch with an explicit state word so colour is never the only cue.

### `Checkbox`

```lean
def Checkbox {μ : Type} (title : String) (isChecked : Binding Bool μ) : View μ
```

Checkbox with a text mark that scales with the label, including when
the selected font has no ballot-box glyphs.

### `RadioGroup`

```lean
def RadioGroup {μ α : Type} [DecidableEq α] (title : String) (selection : Binding α μ)
    (options : Array (α × String)) (key : Option (α → Value) := none) : View μ
```

A titled set of mutually exclusive choices. Tab focuses individual
buttons. Enter or Space selects the focused item. Arrows move the selection,
and Home and End jump to the first and last values. Use distinct values
for distinct choices. Supply a stable key when the list can be reordered.

## LeanGtk.Widgets.Picker

Defined in [LeanGtk/Widgets/Picker.lean](../../LeanGtk/Widgets/Picker.lean).

### `PickerStyle`

```lean
inductive PickerStyle : Type
```

A vertical list or a contiguous horizontal row in the current layout direction.

- `.inline` — One choice per line, 4 logical pixels apart.
- `.segmented` — All choices in one row, without gaps.

### `Picker`

```lean
def Picker {α μ : Type} [DecidableEq α] (title : String) (selection : Binding α μ)
    (options : Array (α × String)) (style : PickerStyle := PickerStyle.inline)
    (key : Option (α → Value) := none) : View μ
```

Select a value. Tab reaches each option, Enter and Space activate it,
arrows adjust the selection, and Home and End choose the endpoints. Supply
distinct values and optional stable keys for reorderable choices.

## LeanGtk.Widgets.Slider

Defined in [LeanGtk/Widgets/Slider.lean](../../LeanGtk/Widgets/Slider.lean).

### `Slider`

```lean
def Slider {μ : Type} (title : String) (value : Binding Rat μ) (minimum : Rat := 0)
    (maximum : Rat := 1) (step : Rat := 1 / 100) (width : Len := 160) : View μ
```

A named slider with discrete stops. At zero span it displays the single
possible value and offers no adjustments.

## LeanGtk.Widgets.Stepper

Defined in [LeanGtk/Widgets/Stepper.lean](../../LeanGtk/Widgets/Stepper.lean).

### `Stepper`

```lean
def Stepper {μ : Type} (title : String) (value : Binding Int μ) (minimum : Int := 0)
    (maximum : Int := 100) (step : Int := 1) : View μ
```

A named integer editor. Reversed endpoints are accepted, and the minimum
step is one. Home, End, arrows, pages, scrolling and buttons use the same range.

## LeanGtk.Widgets.Progress

Defined in [LeanGtk/Widgets/Progress.lean](../../LeanGtk/Widgets/Progress.lean).

### `ProgressView`

```lean
def ProgressView {μ : Type} (title : String) (value : Rat) (total : Rat := 1)
    (width : Len := 160) : View μ
```

A horizontal progress bar with a visible label and rounded percentage.

### `Gauge`

```lean
def Gauge {μ : Type} (title : String) (value : Rat) (total : Rat := 1) (width : Len := 112) : View μ
```

A segmented semicircular gauge with a percentage readout.

## LeanGtk.Widgets.TextField

Defined in [LeanGtk/Widgets/TextField.lean](../../LeanGtk/Widgets/TextField.lean).

### `TextField.singleLine`

```lean
def TextField.singleLine {μ : Type} (label : String) (text : Binding String μ) : View μ
```

Normalize the initial value and every emitted replacement, including
programmatic changes delivered via the retained change handler.

## LeanGtk.Widgets.SecureField

Defined in [LeanGtk/Widgets/SecureField.lean](../../LeanGtk/Widgets/SecureField.lean).

### `SecureField`

```lean
def SecureField {μ : Type} (label : String) (text : Binding String μ) : View μ
```

A plain field's editing semantics with one bullet per grapheme.
Store the unmasked value in the editor initializer, outside NodeProps.

It differs from a plain field where that would show the text: the program is told of every edit, also if the
text stays the same, the keys for words go to the ends, and the limits are `Limits.secretLength` and
`Limits.secretCharacterBytes` with the one error `Error.secretRefused` (`docs/login-observer.md`).

## LeanGtk.Widgets.TextEditor

Defined in [LeanGtk/Widgets/TextEditor.lean](../../LeanGtk/Widgets/TextEditor.lean).

### `TextEditor.Style`

```lean
structure TextEditor.Style : Type
```

Selection tint lies behind the inherited text ink. Hide the caret when
unfocused or during the off part of a blink cycle.

- `selection : Rgba := Rgba.ofStraight { r := 55, g := 126, b := 240, a := 84 }` — Fill behind the selected text.
- `showCaret : Bool := true` — Draw the caret when nothing is selected. `TextEditor.editable` draws it only while it has the focus.

### `TextEditor.editable`

```lean
def TextEditor.editable {lim : Limits} {μ : Type} (label : String) (layout : EditorLayout lim)
    (onChange : String → μ) (style : TextEditor.Style := { })
    (bidi : Option Bidi.Direction := none) : View μ
```

Controlled multiline editor. Rebuild the layout from each accepted
onChange string under the same limits as the runtime. Keep the owner stable
to retain undo, selection and scroll. Plain Tab inserts a tab, Control+Tab
and Shift+Tab leave the editor. Use a new key for a different document.
Set bidi to some .auto, some .ltr or some .rtl for visual movement and hits,
disjoint selection rectangles and mirrored paint. None keeps logical order.

### `TextEditor`

```lean
def TextEditor {μ : Type} {lim : Limits} (label : String) (layout : EditorLayout lim)
    (onPoint : Option (Nat → Affinity → μ) := none) (style : TextEditor.Style := { })
    : View μ
```

Present an editor prepared with `EditorLayout.make`. Forward point samples
to the model for selection and rebuild with the previous scroll after edits.
Pass the actual logical viewport when available for exact fractional scaling.

## LeanGtk.Widgets.TextSelection

Defined in [LeanGtk/Widgets/TextSelection.lean](../../LeanGtk/Widgets/TextSelection.lean).

### `ViewM.selectable`

```lean
def ViewM.selectable {μ : Type} {lim : Limits} (v : ViewM μ PUnit) (layout : EditorLayout lim)
    (tint : Rgba := { }.selection) : View μ
```

Turn a matching Text leaf into a read-only, focusable selection surface.
Prepare the desired type size and viewport with EditorLayout.make. The same
layout paints the glyphs and highlights. A stale layout leaves Text untouched.
Install TextSelection.handler and TextSelection.bindings for input.

## LeanGtk.Widgets.FindBar

Defined in [LeanGtk/Widgets/FindBar.lean](../../LeanGtk/Widgets/FindBar.lean).

### `FindBar.Action`

```lean
inductive FindBar.Action : Type
```

Pure requests from the field, navigation controls and document shortcuts.

- `.change (query : String)` — Search for another text.
- `.matchCase (enabled : Bool)` — Switch between exact search and search that ignores ASCII letter case.
- `.next` — Go to the next match, from the last one to the first.
- `.previous` — Go to the match before, from the first one to the last.
- `.close` — Hide the bar and the highlights, and keep the query.
- `.open` — Show the bar again.
- `.refresh` — Search again if the text has changed. The bar stays shown or hidden.

### `FindBar.State`

```lean
structure FindBar.State (lim : Limits) : Type
```

Cached matches for one text snapshot. The index is zero-based.

- `results : TextSearch.Results lim` — The matches, with the text and the query that they belong to.
- `index : Nat := 0` — Position of the current match in `results.hits`. Zero if there are no matches.
- `visible : Bool := true` — Whether the bar and the highlights are shown.

### `FindBar.start`

```lean
def FindBar.start {lim : Limits} (b : TextBuffer lim) (query : String := "")
    (mode : TextSearch.Mode := TextSearch.Mode.exact) : Result (FindBar.State lim)
```

Build a new find session. With a nonempty result the first hit is active.

### `FindBar.State.update`

```lean
def FindBar.State.update {lim : Limits} (s : FindBar.State lim) (b : TextBuffer lim)
    (a : FindBar.Action) : Result (FindBar.State lim)
```

Recompute on text or query changes. Otherwise wrap in either direction
without shaping or rescanning. Closing hides highlights and retains the query.

### `FindBar.State.editor`

```lean
def FindBar.State.editor {lim : Limits} {μ : Type} (s : FindBar.State lim) (label : String)
    (e : EditorLayout lim) (onPoint : Option (Nat → Affinity → μ) := none)
    (style : FindBar.Style := { }) (editorStyle : TextEditor.Style := { }) : View μ
```

The ordinary editor leaf with its point handler and accessible content
intact. Stale or over-budget highlights fall back to an unmarked editor.
Use `State.paint` directly for detailed errors.

### `FindBar`

```lean
def FindBar {lim : Limits} {μ : Type} (s : FindBar.State lim) (send : FindBar.Action → μ)
    : ViewM μ PUnit
```

Single-line query field, result count, case setting and navigation.
Route emitted actions through `FindBar.State.update`. Closing removes the
bar from the tree until the host sends `.open`.

## LeanGtk.Widgets.Form

Defined in [LeanGtk/Widgets/Form.lean](../../LeanGtk/Widgets/Form.lean).

### `Section`

```lean
def Section {μ : Type} (title : String) (content : ViewM μ PUnit) (footer : String := "") : View μ
```

A named heading followed by sibling controls in their declaration order.
The optional footer is supporting text after the controls.

### `Form`

```lean
def Form {μ : Type} (content : ViewM μ PUnit) (label : String := "Form") : View μ
```

A scrollable sequence of controls and sections. Entries are eager,
with one stable slot per top-level child.

## LeanGtk.Widgets.List

Defined in [LeanGtk/Widgets/List.lean](../../LeanGtk/Widgets/List.lean).

### `ListRow`

```lean
def ListRow {μ : Type} (content : ViewM μ PUnit) (indent : Len := 0) : View μ
```

A list row wraps the entire emitted block. Its leading inset also supports
tree indentation without changing the identity of the wrapped controls.

### `View.List`

```lean
def View.List {ρ α κ μ : Type} [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) (label : String := "List") : View μ
```

A keyed, eagerly materialized list. Qualify with View to keep Lean's List
type available. The final item builder may emit any number of controls.

### `ListView`

```lean
def ListView {ρ α κ μ : Type} [ForIn Id ρ α] [Storable κ] (items : ρ) (key : α → κ)
    (content : α → ViewM μ PUnit) (label : String := "List") : View μ
```

Unqualified spelling of View.List.

### `ListView.selectable`

```lean
def ListView.selectable {ρ α κ μ : Type} [ForIn Id ρ α] [Storable κ] [DecidableEq κ]
    (items : ρ) (key : α → κ) (selection : Binding κ μ) (title : α → String)
    (label : String := "List") : View μ
```

A single-choice list keyed by the same stable value held in the binding.
The selected row carries both a visible mark and the exposed checked state.

## LeanGtk.Widgets.Lazy

Defined in [LeanGtk/Widgets/Lazy.lean](../../LeanGtk/Widgets/Lazy.lean).

### `LazyRows.Painter`

```lean
abbrev LazyRows.Painter : Type := Nat → IRect → DisplayList
```

A thumbnail or other item drawn in device space.

### `LazyGrid`

```lean
def LazyGrid {μ : Type} (count columns : Nat) (rowHeight : Len) (size : Size)
    (paint : LazyRows.Painter) (offset : Len := 0)
    (onAdjust : Option (Adjustment → Option μ) := none) (label : String := "Grid") : View μ
```

Controlled grid of fixed-height painted cells. Width is shared equally
with device edges rounded down. Supply the scroll position in logical units.
The optional adjustment handler receives wheel deltas and local coordinates.

### `LazyVStack`

```lean
def LazyVStack {μ : Type} (count : Nat) (rowHeight : Len) (size : Size)
    (paint : LazyRows.Painter) (offset : Len := 0)
    (onAdjust : Option (Adjustment → Option μ) := none) (label : String := "List") : View μ
```

One-column virtual list with the same device-pixel clipping as LazyGrid.

## LeanGtk.Widgets.Disclosure

Defined in [LeanGtk/Widgets/Disclosure.lean](../../LeanGtk/Widgets/Disclosure.lean).

### `DisclosureGroup.header`

```lean
def DisclosureGroup.header {μ : Type} (title : String) (expanded : Binding Bool μ) : View μ
```

Branch header usable as a single outline row. Right and left request
expansion and collapse through the same adjustment route as assistive actions.

### `DisclosureGroup`

```lean
def DisclosureGroup {μ : Type} (title : String) (expanded : Binding Bool μ)
    (content : ViewM μ PUnit) : View μ
```

A controlled disclosure with one optional indented content block.

### `OutlineNode`

```lean
structure OutlineNode (α : Type) : Type
```

A finite tree with application data at every branch and leaf.

- `value : α` — The application's data for this row.
- `children : Array (OutlineNode α) := #[]` — The rows below it. A node without children is a leaf.

### `OutlineGroup`

```lean
def OutlineGroup {μ α κ : Type} [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ)
    (title : α → String) (expanded : α → Binding Bool μ) (onLeaf : α → μ)
    (label : String := "Outline") : View μ
```

A scrollable tree of individually keyed disclosure and leaf buttons.

## LeanGtk.Widgets.Divider

Defined in [LeanGtk/Widgets/Divider.lean](../../LeanGtk/Widgets/Divider.lean).

### `DividerAxis`

```lean
inductive DividerAxis : Type
```

Orientation of the dividing rule itself.

- `.horizontal` — A line from side to side, between rows.
- `.vertical` — A line from top to bottom, between columns.

### `Divider`

```lean
def Divider {μ : Type} (axis : DividerAxis := DividerAxis.horizontal)
    (length : Option Len := none) (thickness : Len := 1) : View μ
```

A separator in the theme boundary colour. Fill the available length
under finite proposals, using the preferred length under unbounded layout.
An explicit length requests a fixed span.

## LeanGtk.Widgets.ScrollView

Defined in [LeanGtk/Widgets/ScrollView.lean](../../LeanGtk/Widgets/ScrollView.lean).

### `ScrollView.named`

```lean
def ScrollView.named {μ : Type} (label : String) (content : ViewM μ PUnit) : View μ
```

A named variant of the primitive ScrollView. No wrapper node or synthetic
scrollbar child changes the identity paths of the content.

## LeanGtk.Widgets.TabView

Defined in [LeanGtk/Widgets/TabView.lean](../../LeanGtk/Widgets/TabView.lean).

### `TabView`

```lean
def TabView {α μ : Type} [Storable α] [DecidableEq α] (selection : Binding α μ)
    (tabs : Array (α × String)) (page : α → ViewM μ PUnit) (label : String := "Tabs")
    (direction : LayoutDirection := LayoutDirection.ltr) : View μ
```

A typed selection and one mounted page. Supply distinct values for the
tabs. A stale selection leaves all tabs available and mounts no stale page.
Home and End follow declaration order. Horizontal arrows follow visual order.

## LeanGtk.Widgets.Navigation

Defined in [LeanGtk/Widgets/Navigation.lean](../../LeanGtk/Widgets/Navigation.lean).

### `NavigationLink`

```lean
def NavigationLink {α μ : Type} (title : String) (path : Binding (Array α) μ) (destination : α)
    : View μ
```

A link appends one typed route to the path at the time of presentation.

### `NavigationStack`

```lean
def NavigationStack {α μ : Type} [Storable α] (path : Binding (Array α) μ)
    (root : ViewM μ PUnit) (destination : α → ViewM μ PUnit) (backTitle : String := "Back")
    : View μ
```

Show the root for an empty path. A nonempty path always has one Back
button above the page selected by its final route.

## LeanGtk.Widgets.SplitView

Defined in [LeanGtk/Widgets/SplitView.lean](../../LeanGtk/Widgets/SplitView.lean).

### `NavigationSplitView`

```lean
def NavigationSplitView {μ : Type} (width : Len) (showSidebar : Binding Bool μ)
    (sidebar detail : ViewM μ PUnit) (sidebarWidth : Len := 220) (minDetail : Len := 300)
    : View μ
```

A keyboard-accessible show/hide control and either one or two keyed
panes. Narrow windows use a full-width sidebar with a Show detail action.

## LeanGtk.Widgets.Alert

Defined in [LeanGtk/Widgets/Alert.lean](../../LeanGtk/Widgets/Alert.lean).

### `Alert.Action`

```lean
structure Alert.Action (μ : Type) : Type
```

A named decision with model-computed enablement.

- `title : String` — Text of the button. A blank title becomes "OK".
- `message : μ` — Sent when the button is activated.
- `enabled : Bool := true` — Whether the button can be used.
- `destructive : Bool := false` — Use the warning color, for an action that destroys something.

### `Alert`

```lean
def Alert {μ : Type} (title explanation : String) (primary : Alert.Action μ)
    (cancel : Option μ := none) : View μ
```

Alert content for a Sheet. Keep Cancel before the secure default in
tab order. Do not make it translucent: then the default can never be pressed. The title and explanation remain separate readable labels.

### `ConfirmationDialog`

```lean
def ConfirmationDialog {μ : Type} (window : Size) (base : ViewM μ PUnit)
    (key title explanation : String) (confirm : Alert.Action μ) (cancel : μ)
    (size : Size := { w := 320, h := 160 })
    (direction : LayoutDirection := LayoutDirection.ltr) : View μ
```

A two-choice, modal confirmation with an explicit cancellation path.

## LeanGtk.Widgets.Sheet

Defined in [LeanGtk/Widgets/Sheet.lean](../../LeanGtk/Widgets/Sheet.lean).

### `Sheet`

```lean
def Sheet {μ : Type} (window : Size) (base : ViewM μ PUnit) (key : String) (size : Size)
    (content : ViewM μ PUnit) (direction : LayoutDirection := LayoutDirection.ltr) : View μ
```

A centered, clipped and scrollable modal panel. Disable a fresh wrapper
around every background sibling without changing the model's own flags.
Choose a new key when changing the meaning of a default action.

## LeanGtk.Widgets.Layer

Defined in [LeanGtk/Widgets/Layer.lean](../../LeanGtk/Widgets/Layer.lean).

### `Layer`

```lean
inductive Layer (μ : Type) : Type
```

An open layer. Distinct keys preserve identities as sibling layers close.
Tooltips accept text only. There is no interactive subtree behind a tooltip label.

- `.popover (key : String) (anchor : Rect) (size : Size) (content : ViewM μ PUnit) (side : Placement.Side := Placement.Side.below) (gap : Len := 4)` — A panel with its own controls next to `anchor`, a rectangle in window coordinates. Content taller than `size` scrolls. If `side` has too little room, the panel goes to the opposite side when that has more.
- `.tooltip (key : String) (anchor : Rect) (size : Size) (title : String) (side : Placement.Side := Placement.Side.above) (gap : Len := 4)` — A short text next to `anchor`. It takes no pointer input, and is placed like a popover.

### `Layer.stack`

```lean
def Layer.stack {μ : Type} (window : Size) (base : ViewM μ PUnit) (layers : Array (Layer μ))
    (direction : LayoutDirection := LayoutDirection.ltr) : View μ
```

Compose layers back to front. The host supplies the same direction used
to choose the physical side. A transparent tooltip never hides a pointer target.

## LeanGtk.Widgets.Menu

Defined in [LeanGtk/Widgets/Menu.lean](../../LeanGtk/Widgets/Menu.lean).

### `Menu.Item`

```lean
structure Menu.Item (μ : Type) : Type
```

A command as rendered in one snapshot. Keys are stable within a menu.

- `key : String` — Identity of the row within its menu.
- `title : String` — Text of the row, and its accessible name. A blank title becomes "Menu item".
- `message : μ` — Sent when the row is chosen.
- `enabled : Bool := true` — Whether the row can be chosen.
- `shortcut : Option Shortcut.Chord := none` — Keys shown in the row. Showing them does not make them work; `MenuCommands` does both.
- `origin : Menu.Origin` — Where the row comes from, for `MenuCommands.Command.activated`.

### `Menu`

```lean
def Menu {μ : Type} (title : String) (items : List (Menu.Item μ)) : View μ
```

A named list of keyboard and pointer targets in command order.

### `ContextMenu`

```lean
def ContextMenu {μ : Type} (key title : String) (anchor : Rect) (size : Size)
    (items : List (Menu.Item μ)) : Layer μ
```

Open a command list beside a selection, pointer rect or menu bar heading.
Pass the layer to Layer.stack while the menu is open.

## LeanGtk.Widgets.MenuBar

Defined in [LeanGtk/Widgets/MenuBar.lean](../../LeanGtk/Widgets/MenuBar.lean).

### `MenuBar.Group`

```lean
structure MenuBar.Group (μ : Type) : Type
```

Stable identifier, localized heading and its current command list.

- `key : String` — Identity of the menu. The binding of the open menu holds this key.
- `title : String` — The heading in the bar. A blank title becomes "Menu".
- `items : List (Menu.Item μ)` — The rows, from top to bottom.

### `MenuBar`

```lean
def MenuBar {μ : Type} (opened : Binding (Option String) μ) (groups : List (MenuBar.Group μ)) : View μ
```

A row of named menu buttons. Supply distinct group keys.

### `MenuBar.popup`

```lean
def MenuBar.popup {μ : Type} (opened : Option String) (groups : List (MenuBar.Group μ))
    (anchor : String → Option Rect) (size : Size) : Option (Layer μ)
```

Place the current group's popup at its measured heading. A stale key or
missing anchor contributes no layer. The model decides when to dismiss.
Rows from `MenuCommands.Table.groups` keep their command, so that a click or a key on
a row sends `MenuCommands.Command.activated` if the table is in force.

## LeanGtk.Widgets.Toolbar

Defined in [LeanGtk/Widgets/Toolbar.lean](../../LeanGtk/Widgets/Toolbar.lean).

### `Toolbar.Measured`

```lean
structure Toolbar.Measured (μ : Type) : Type
```

Cached natural sizes from the normal button measurement path.

- `items : List (Menu.Item μ × Size)` — The commands with the size of their buttons, in logical pixels.
- `more : Size` — Size of the button that opens the rest.

### `Toolbar.measure`

```lean
def Toolbar.measure {μ : Type} {lim : Limits} (fonts : LayoutFonts lim)
    (items : List (Menu.Item μ)) (env : Env := { }) : Result (Toolbar.Measured μ)
```

Prepare each label once per snapshot. The trigger uses a key outside
the command key space, so even a command called More remains distinct.

### `Toolbar`

```lean
def Toolbar {μ : Type} (opened : Binding Bool μ) (bar : Toolbar.Measured μ) (width : Len) : View μ
```

A strip of keyed buttons with a More trigger when needed. Pair with
Toolbar.popup on a custom surface or use Toolbar.window for a top bar.

### `Toolbar.window`

```lean
def Toolbar.window {μ : Type} (window : Size) (opened : Binding Bool μ)
    (bar : Toolbar.Measured μ) (content : ViewM μ PUnit)
    (direction : LayoutDirection := LayoutDirection.ltr)
    (menuSize : Size := { w := 240, h := 220 }) : View μ
```

A top toolbar, page and scrollable overflow popup in one presented tree.
Leading placement follows the window direction without reversing source order.

## LeanGtk.Widgets.WindowChrome

Defined in [LeanGtk/Widgets/WindowChrome.lean](../../LeanGtk/Widgets/WindowChrome.lean).

### `StatusLine`

```lean
def StatusLine {μ : Type} (message : String) : View μ
```

A single line of window status with a separate semantic label. The
enclosing band provides the final size and clip.

### `WindowChrome`

```lean
structure WindowChrome : Type
```

Trusted state, independent of the content subtree.

- `size : Size` — Size of the window content in logical pixels.
- `identity : String` — The application's name in the strip. A blank name becomes "Application".
- `fullScreen : Bool := true` — Show the strip above the content. It is 32 logical pixels high, or as high as a smaller window.
- `status : Option String := none` — Text of the status line below the content, at most 24 logical pixels high. `none` shows no line.

### `WindowChrome.view`

```lean
def WindowChrome.view {μ : Type} (w : WindowChrome) (content : ViewM μ PUnit) : View μ
```

Host-owned frames isolate the document even when it declares offsets,
overflowing children or its own drawing. Pass a content-local size to layers.

## LeanGtk.Widgets.FileChooser

Defined in [LeanGtk/Widgets/FileChooser.lean](../../LeanGtk/Widgets/FileChooser.lean).

### `FileChooser.Kind`

```lean
inductive FileChooser.Kind : Type
```

The two entry kinds supported by the chooser.

- `.file` — A file. It can be selected, but not in a dialog that chooses folders.
- `.directory` — A folder. Selecting it opens it.

### `FileChooser.Entry`

```lean
structure FileChooser.Entry : Type
```

A displayable basename supplied by the host.

- `name : String` — The name without its folder.
- `kind : FileChooser.Kind` — File or folder.

### `FileChooser.Listing`

```lean
inductive FileChooser.Listing : Type
```

Only a ready listing may be selected.

- `.loading` — The host has not answered yet.
- `.failed (reason : Error)` — The folder could not be listed, or its entries were rejected.
- `.ready (entries : Array FileChooser.Entry)` — The entries, in the order in which the host gave them.

### `FileChooser.Action`

```lean
inductive FileChooser.Action : Type
```

A confirmation includes the selection shown when the button was drawn.

- `.select (name : String)` — Open the folder or select the file with this name.
- `.edit (name : String)` — Set the file name in a save dialog.
- `.parent` — Go back to the folder before this one.
- `.retry` — List the current folder again.
- `.confirm (name : String)` — Accept the choice with this name.
- `.cancel` — Close the chooser without a choice.

### `FileChooser.Model`

```lean
structure FileChooser.Model : Type
```

Presentation data computed from the active dialog.

- `title : String` — Heading of the dialog.
- `directory : String` — The current folder, shown as text.
- `listing : FileChooser.Listing` — The entries, or why there are none.
- `name : String` — The selected or typed file name.
- `accept : String` — Title of the button that confirms.
- `canConfirm : Bool` — Whether that button can be used.
- `canGoUp : Bool` — Whether the "Up" button can be used.
- `save : Bool` — Show a field for the file name.
- `directoriesOnly : Bool` — Disable the rows of files.
- `types : List String := []` — The types of files that are offered, without the dot, or none for every file. The host has left the other files out of `listing`.

### `FileChooser.Model.endings`

```lean
def FileChooser.Model.endings (m : FileChooser.Model) : String
```

What a person is told about the types: ".png, .jpg".

### `FileChooser.view`

```lean
def FileChooser.view {μ : Type} (m : FileChooser.Model) (send : FileChooser.Action → μ)
    (listHeight : Len := 192) : View μ
```

An eager scrolling list with fixed navigation and explicit accept/cancel
buttons. The save dialog has an editable basename.

## LeanGtk.Widgets.Image

Defined in [LeanGtk/Widgets/Image.lean](../../LeanGtk/Widgets/Image.lean).

### `ImageSizing`

```lean
inductive ImageSizing : Type
```

Policy for the relation between a decoded image and its allocated frame.

- `.fit` — Keep the proportions and show the whole image. Margins may remain.
- `.fill` — Keep the proportions and cover the frame. The image may be cut at two sides.
- `.stretch` — Fill the frame exactly. The proportions may change.

### `Image.fitted`

```lean
def Image.fitted {μ : Type} (image : Image) (size : Size)
    (sizing : ImageSizing := ImageSizing.fit) (label : Option String := none)
    (filter : ImageFilter := ImageFilter.bilinear) : View μ
```

Place a decoded image in a preferred logical size. Select a background
with `.background .surface` or another theme token on the result.

## LeanGtk.Widgets.Canvas

Defined in [LeanGtk/Widgets/Canvas.lean](../../LeanGtk/Widgets/Canvas.lean).

### `Canvas`

```lean
def Canvas {μ : Type} (drawing : DisplayList) (size : Size) (label : Option String := none) : View μ
```

Display user drawing commands at their logical size. The preferred size
controls layout, while the actual frame controls clipping.

## LeanGtk.Widgets.PixelView

Defined in [LeanGtk/Widgets/PixelView.lean](../../LeanGtk/Widgets/PixelView.lean).

### `PixelScaling`

```lean
inductive PixelScaling : Type
```

Stretch to the assigned frame or preserve aspect ratio with centred bars.

- `.nearest` — Stretch to the frame. The proportions may change.
- `.letterboxNearest` — Largest size that fits with the proportions kept. Bars in the border color fill the rest.
- `.integerNearest` — Largest centred whole-number zoom that fits. If even 1× cannot fit, fall back to letterbox nearest to preserve the entire frame.

### `PixelView.checked`

```lean
def PixelView.checked {μ : Type} (lim : Limits) (buffer : PixelBuffer)
    (scaling : PixelScaling := PixelScaling.letterboxNearest) (size : Option Size := none)
    (border : Rgba := Rgba.ofRgb 0 0 0) (label : Option String := none) : Result (View μ)
```

Validate the frame before constructing a view, reporting any source error.

### `PixelView`

```lean
def PixelView {μ : Type} (buffer : PixelBuffer)
    (scaling : PixelScaling := PixelScaling.letterboxNearest) (size : Option Size := none)
    (border : Rgba := Rgba.ofRgb 0 0 0) (label : Option String := none) : View μ
```

Display a packed frame. An invalid frame becomes an explicit text placeholder.
Use `PixelView.checked` to handle errors or enforce application-specific limits.

## LeanGtk.Widgets.TiledCanvas

Defined in [LeanGtk/Widgets/TiledCanvas.lean](../../LeanGtk/Widgets/TiledCanvas.lean).

### `TiledCanvas.Layout`

```lean
structure TiledCanvas.Layout : Type
```

Original page dimensions and viewport in logical pixels. Offset is
measured after zoom. Change revision on edits or document replacement.

- `page : Nat` — Which page is shown. Another number discards the tiles.
- `content : Size` — Size of the page at zoom 1, in logical pixels.
- `viewport : Size` — Size of the visible part, in logical pixels.
- `revision : Nat := 0` — Version of the page's content. Another number discards the tiles.
- `zoom : Rat := 1` — Magnification. It must be positive.
- `scale : Scale := Scale.one` — Device pixels per logical pixel of the window.
- `offset : Point := { x := 0, y := 0 }` — Distance from the top left corner of the zoomed page to that of the viewport, in logical pixels.

### `TiledCanvas.Layout.pan`

```lean
def TiledCanvas.Layout.pan (l : TiledCanvas.Layout) (delta : Point) : TiledCanvas.Layout
```

Pan by a wheel or keyboard displacement.

### `TiledCanvas.Layout.zoomAt`

```lean
def TiledCanvas.Layout.zoomAt (l : TiledCanvas.Layout) (zoom : Rat) (anchor : Point)
    : TiledCanvas.Layout
```

Preserve the page point under a viewport-local anchor up to rounding
and boundary clamping. The update rejects nonpositive zoom factors.

### `TiledCanvas.Job`

```lean
structure TiledCanvas.Job : Type
```

The worker renders the rectangle at (col × 512, row × 512) at this
density and returns the request unchanged alongside its RGBA8 image.

- `request : TileCache.Request` — The tile to render: its page, column, row, and size in device pixels.
- `density : Rat` — Device pixels per logical pixel of the page at zoom 1.
- `revision : Nat` — `Layout.revision` at the time of the request.

### `TiledCanvas.State`

```lean
structure TiledCanvas.State (lim : Limits) (budget : Nat) : Type
```

Committed viewport, visible geometry and outstanding work.

- `layout : TiledCanvas.Layout` — The current layout, with the offset kept inside the page.
- `tiles : List TiledCanvas.Tile` — The visible tiles, row by row.
- `cache : TileCache.State lim budget` — The rendered tiles and the requests still open.

### `TiledCanvas.start`

```lean
def TiledCanvas.start (lim : Limits) (budget : Nat) (layout : TiledCanvas.Layout) : Result
    (TiledCanvas.State lim budget × List TiledCanvas.Job)
```

Start once per viewport. The budget must hold its visible working set.

### `TiledCanvas.State.update`

```lean
def TiledCanvas.State.update {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget)
    (layout : TiledCanvas.Layout) : Result
    (TiledCanvas.State lim budget × List TiledCanvas.Job)
```

Reuse resident and pending work across pans. Raster changes invalidate
both. Jobs leaving the viewport are canceled and their late replies ignored.

### `TiledCanvas.State.receive`

```lean
def TiledCanvas.State.receive {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget)
    (job : TiledCanvas.Job) (image : Image) : Result
    (TiledCanvas.State lim budget × List TiledCanvas.Job)
```

Accept an asynchronous completion. Return fresh jobs if FIFO eviction
removed an older visible tile while offscreen entries were still cached.

### `TiledCanvas.State.cancel`

```lean
def TiledCanvas.State.cancel {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget)
    (job : TiledCanvas.Job) : TiledCanvas.State lim budget
```

Drop a failed request and allow the next update to retry it.

### `TiledCanvas`

```lean
def TiledCanvas {μ : Type} {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget)
    (onPan : Point → μ) (placeholder : Rgba := Rgba.ofRgb 224 224 224)
    (label : String := "Page") : View μ
```

Display one page viewport. Apply the emitted wheel displacement to the
latest layout with `Layout.pan`, then call `State.update`. Supply the window's
current device scale and viewport size on resize or display changes.

## LeanGtk.Widgets.ContentOverlay

Defined in [LeanGtk/Widgets/ContentOverlay.lean](../../LeanGtk/Widgets/ContentOverlay.lean).

### `ContentOverlay.Note`

```lean
structure ContentOverlay.Note : Type
```

An anchored annotation. Its drawing uses coordinates local to its
top-left corner. Its size in whole page units bounds both drawing and hits.

- `id : Nat` — The application's number for the note, returned by `Placement.noteAt`.
- `anchor : Pt` — Top left corner in page coordinates.
- `size : ISize` — Width and height in page units. The drawing is cut to it.
- `drawing : DisplayList` — What to paint, relative to the anchor.

### `ContentOverlay.Mark`

```lean
inductive ContentOverlay.Mark : Type
```

Selection spans, search highlights, freehand paths and note drawings.
Supply marks in paint order, from bottom to top.

- `.bands (rects : List Rect) (color : Rgba)` — Several filled rectangles of one color, such as a selection over some lines.
- `.highlight (rect : Rect) (color : Rgba)` — One filled rectangle.
- `.ink (path : Path) (width : Rat) (color : Rgba)` — A line along a path, with round ends and corners. `width` is in page units and grows with the zoom.
- `.note (value : ContentOverlay.Note)` — An annotation with its own drawing.

### `ContentOverlay`

```lean
def ContentOverlay {μ : Type} {lim : Limits} {budget : Nat} (s : TiledCanvas.State lim budget)
    (marks : List ContentOverlay.Mark) : View μ
```

Paint a transparent page decoration. Use with `TiledCanvas … |>.overlay`
and the same canvas state. No input handler obscures the underlying page.
