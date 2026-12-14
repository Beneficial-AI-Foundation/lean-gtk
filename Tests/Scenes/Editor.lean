import Tests.Scenes.EditorType
import LeanGtk.App.Program
import LeanGtk.Driver.Assets
import LeanGtk.View.Theme
import LeanGtk.Widgets.FindBar
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Text

/-!
# Letterpress, a print journal in two directions (Plan.md §4.4 T-3, T-8, §7 phase 11)

Inter covers the Latin manuscript. An original five-letter fallback adds the
Hebrew greeting. The editable document stays in logical order. Search scans
the whole document and highlights visible matches without moving the user's
caret or losing undo. In longer documents, use Page Up and Page Down in the
editor to scroll. During composition the transient preview hides search marks.
-/

namespace Tests.Scenes.Editor
open LeanGtk

/-- Full window dimensions and native content bounds at scale one. -/
def size : Size := ⟨744,552⟩
/-- Warm grey surround under the proof sheet. -/
def paper := Rgba.ofRgb 242 239 232

/-- A soft-wrapped paragraph, a Hebrew-first bilingual line and a Latin-first line. -/
def sample :=
  "We rolled a thin layer of indigo ink across the plate and pulled the first proof. " ++
  "A few letters came out pale, so we tried a softer sheet of paper.\n\n" ++
  "שלום עולם   /   Hello, world\n" ++
  "The word שלום means both hello and peace.\n\n" ++
  "A little more ink made the second print sing. We left the last sheet by the window to let the ink dry."

/-- The editor owns its selection and history. The model owns committed text and search. -/
structure Model where
  body : String := sample
  query : String := "ink"
  index : Nat := 0

/-- Input shared by both drivers. -/
inductive Msg where
  | edit (text : String)
  | find (action : FindBar.Action)
  | key (event : KeyEvent)

private def find (m : Model) : Result (FindBar.State .default) := do
  let b ← TextBuffer.ofString .default m.body
  let s ← FindBar.start b m.query .ignoreAsciiCase
  return {s with index := m.index % s.results.hits.size}

private def search (m : Model) (action : FindBar.Action) : Model := Id.run do
  if let .change query := action then return {m with query,index := 0}
  let .ok s := find m | return m
  let .ok next := s.update s.results.source action | return m
  return {m with query := next.results.query,index := next.index}

private def update (m : Model) : Msg → Model
  | .edit body => {m with body,index := 0}
  | .find action => search m action
  | .key k =>
    if k.down && k.logical == .function 3 && !k.modifiers.control && !k.modifiers.alt then
      search m (if k.modifiers.shift then .previous else .next)
    else m

private def fonts : Result (Fallback .default) := do
  return {primary := ← Face.parse .default Driver.FontAsset.interRegular.bytes,
          others := #[← greetingFace]}

private def viewport : Size := ⟨628,252⟩

/-- Share the actual manuscript's wrapping and glyph advances with the script. -/
def layout (b : TextBuffer .default) : Result (EditorLayout .default) := do
  EditorLayout.make (← fonts) b viewport 18 28

-- BidiLayout.spans splits a logical match wherever its cells are separated
-- on screen. Bound the optional decoration independently of accepted text.
private def highlights (s : FindBar.State .default) (base : EditorLayout .default)
    (v : Option EditorVisual) (sz : Size) (frame : IRect) (scale : Scale) :
    Result DisplayList := do
  if s.results.hits.isEmpty || v.any (·.preedit.isSome) then return .container []
  let e := EditorVisual.reflow v base sz
  let b ← BidiLayout.ofEditor {e with scroll := (v.map (·.scroll)).getD e.scroll}
  let rows := b.rows.filter fun row =>
    let y := row.source.baseline - e.paragraph.metrics.baseline - b.scroll.y
    y < sz.h && y + e.paragraph.metrics.height > 0
  let visible := {b with rows}
  let some first := rows[0]? | return .container []
  let some last := rows.back? | return .container []
  let stop := last.source.start + last.source.clusters.length
  let mut boxes := #[]
  for hit in s.results.hits, j in [:s.results.hits.size] do
    if hit.stop ≤ first.source.start then continue
    if hit.start ≥ stop then break
    for box in visible.spans hit.start hit.stop do
      Limits.default.check .children (boxes.size+1)
      boxes := boxes.push (FindBar.Highlight.mk j box)
  FindBar.overlay .default boxes s.index frame scale {
    current := .ofRgb 255 190 92, other := .ofRgb 255 236 182 }

-- The reference renderer visits every glyph in a run at every pixel.
-- Preserve the exact glyph order, using T-7 ink bounds to skip distant runs.
-- Retain the validated original if the extra clips exceed the tree budget.
private def shortRuns (text : DisplayList) : DisplayList := Id.run do
  let .clip clip (.container ops) := text | return text
  let parts := ops.map fun op => Id.run do
    let .glyphRun gs ink := op | return op
    let mut runs := #[]
    for i in [:gs.size:12] do
      let t : TextPaint := ⟨gs.extract i (i+12),ink⟩
      runs := runs.push (DisplayList.clip (.rect t.inkBounds) t.displayList)
    return DisplayList.container runs.toList
  let split := DisplayList.clip clip (.container parts)
  return if (split.validate .default).isOk then split else text

private def manuscript (s : FindBar.State .default) : View Msg := Id.run do
  let .ok e := layout s.results.source | return Text "Cannot lay out proof"
  let v := TextEditor.editable "Proof text" e Msg.edit (bidi := some .auto)
  return v.mapNodes fun n =>
    let editor := n.props.editor.map fun c => {c with paint := fun visual focus sz frame scale ink =>
      let text := shortRuns (c.paint visual focus sz frame scale ink)
      match (highlights s e visual sz frame scale) with
      | .ok marks => .container [marks,text]
      | .error _ => text }
    {n with props.editor := editor}

private def dark : ColorValue := .ofRgb 27 55 57
private def muted : ColorValue := .ofRgb 74 97 98
private def white : ColorValue := .ofRgb 255 255 255

-- Three overlapping ink discs, printed as a single small raster stamp.
private def stamp := Image.ofFn 44 36 fun x y =>
  let inside := fun (a b : Int) => ((x : Int)-a)^2 + ((y : Int)-b)^2 ≤ 121
  if inside 15 23 then
    if inside 29 23 then .ofRgb 59 134 128 else .ofRgb 251 140 99
  else if inside 29 23 then .ofRgb 138 216 199
  else if inside 22 12 then .ofRgb 255 203 111
  else .ofRgb 27 55 57

private def header : View Msg :=
  (HStack (spacing := 11) do
    View.Image stamp
    Text "Letterpress" |>.font .title
    View.Spacer
    Text "STUDIO JOURNAL   /   07" |>.font .monospaced |>.foreground (.ofRgb 177 220 207))
    |>.frame (some 688) (some 68) |>.frame (some size.w) |>.foreground white |>.background dark

private def toolbar (s : FindBar.State .default) (query status : String) : View Msg :=
  (HStack (spacing := 10) do
    Icon .search (size := 19)
    View.Grid (grid := (Grid.checked #[.fixed 232] #[.fixed 34] #[{column := 0,row := 0}]).toOption) do
      TextField.singleLine "Find" ⟨query,fun q => .find (.change q)⟩
        |>.accessibilityLabel "Find" |>.background white
    Text status |>.frame (some 106) |>.foreground muted
    IconButton .chevronUp "Previous" (.find .previous) |>.disabled s.results.hits.isEmpty
    IconButton .chevronDown "Next" (.find .next) |>.disabled s.results.hits.isEmpty
    View.Spacer
    Text "F3   /   Shift + F3" |>.font .caption |>.foreground muted)
    |>.frame (some 628) (some 64) |>.frame (some 688) |>.background (.ofRgb 220 235 229)

private def sheet (s : FindBar.State .default) : View Msg :=
  (VStack (spacing := 0) do
    (HStack (spacing := 12) do
      Text "A greeting in two directions" |>.font .title
      View.Spacer
      Label "Proof" .pencil (iconSize := 16) |>.font .caption |>.foreground muted)
      |>.frame (some 628) (some 72)
    manuscript s
    View.Spacer)
    |>.frame (some 688) (some 350) |>.background white

private def view (m : Model) : View Msg := Id.run do
  -- A query over budget must not unmount the user's editor or block a correction.
  let result := find m
  let .ok s := result <|> find {m with query := ""} | return Text "Document too large"
  return (VStack (spacing := 0) do
    header
    View.Spacer |>.frame (height := some 20)
    toolbar s m.query (if result.isOk then s.status else "Search limit")
    sheet s
    (HStack do
      Text s!"{s.results.source.length} characters" |>.font .caption
      View.Spacer
      Text "PgUp / PgDn   Scroll      /      Ctrl + Z   Undo      /      Ctrl + Shift + Z   Redo" |>.font .caption)
      |>.frame (some 688) (some 50) |>.foreground muted)
    |>.frame (some size.w) (some size.h) |>.foreground dark |>.theme .light

/-- A fixed proof sheet with native editor capture, focus traversal and IME. -/
def program : Program Model Msg Empty Unit where
  init := ({},[])
  scene m := {Window "Letterpress" (view m) with
    options := {initial := some size,minimum := some size,maximum := some size}}
  update msg m := (update m msg,[])
  subscriptions _ := [.rawKeys Msg.key]

end Tests.Scenes.Editor
