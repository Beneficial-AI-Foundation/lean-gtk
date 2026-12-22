import LeanGtk.App.Fs
import LeanGtk.App.MenuCommands
import LeanGtk.App.Program
import LeanGtk.Driver.Assets
import LeanGtk.View.Builder
import LeanGtk.View.DragDrop
import LeanGtk.View.Theme
import LeanGtk.Tree.Paint
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.TextEditor

/-!
# Field Notes, a two-window notebook (Plan.md §4.6 H-5/H-7, §4.10 B-7, §4.11 C-1/C-3/C-4)

The library and editor share one model. Open browses a small immutable
in-memory collection. Files supplied by XDND are attachments represented by
validated local grants. Neither workflow reads a path from the filesystem.
Titles expose fixed status words and counters only.
-/

namespace Tests.Scenes.Notes
open LeanGtk

/-- Logical dimensions of the document window. -/
def size : Size := ⟨608,496⟩
/-- The library remains independent of the editor's focus and selection. -/
def librarySize : Size := ⟨288,420⟩
/-- Stable owner key across document changes. -/
def libraryKey := WindowKey.named "library"

/-- One editable document with its own attachments. -/
structure Note where
  title : String
  body : String
  attachments : Array FileDrop.Grant := #[]

private def first : Note :=
  ⟨"Along the headland",
    "The path turned east just beyond the old lighthouse.\nAt low tide the rocks were covered in tiny green anemones.\n\nNext time, bring a sketchbook and stay until sunset.",#[]⟩

private def samples : Array Note := #[
  {title := "Morning ferry",body := "The first ferry leaves at seven. Meet at the pier by the blue railings."},
  {title := "Packing list",body := "Waterproof jacket\nTrail map\nLunch and a flask of tea"},
  {title := "Sea glass",body := "Amber, bottle green and a single piece the colour of sea mist."}]

/-- Shared command identities for menu rows and physical keyboard shortcuts. -/
inductive Action where
  | create | openSample | rename | copy | paste | quit
  deriving DecidableEq

/-- Only the foreground dialog can submit a change. -/
inductive Dialog where
  | rename (draft : String)
  | openSample (chooser : FileChooser.State)

/-- The current document has a stable array index. A revision protects
asynchronous paste callbacks from changes to the document or selection. -/
structure Model where
  notes : Array Note := #[first,
    {title := "Tide pools",body := "Look for limpets, shore crabs and little colonies of mussels."},
    {title := "Trail supplies",body := "Binoculars\nWater bottle\nSpare pencil\nField guide"}]
  selected : Nat := 0
  revision : Nat := 0
  dialog : Option Dialog := none
  menu : Option String := none
  pending : Option Action := none
  nextDialog : Nat := 0
  opened : Option Grant := none
  status : String := "Ready"

/-- Exactly the selected note in states reachable through update. -/
def Model.note (m : Model) : Note := m.notes[m.selected]?.getD first

/-- Editor callbacks, dialog events and genuine activation notifications. -/
inductive Msg where
  | command (action : Action)
  | menu (opened : Option String)
  | gesture (event : Event) (token : UserActivation)
  | select (index : Nat)
  | edit (text : String)
  | draft (text : String)
  | confirm
  | dismiss
  | choose (input : FileChooser.Input)
  | pasted (revision : Nat) (text : String)
  | attach (drop : DroppedFiles)

private abbrev Response := Model × List (Cmd Msg Empty)

private def changed (m : Model) (note : Note) (status : String) : Model :=
  {m with notes := m.notes.setIfInBounds m.selected note,revision := m.revision+1,status,dialog := none,menu := none,pending := none}

private def add (m : Model) (note : Note) (status : String) : Model :=
  if m.notes.size ≥ 32 then {m with status := "Notebook full",dialog := none}
  else {m with notes := m.notes.push note,selected := m.notes.size,revision := m.revision+1,dialog := none,menu := none,status}

private def row (group key title : String) (action : Action) (letter : Char)
    (shift := false) (enabled : Model → Bool := fun _ => true) : MenuCommands.Command Model Msg :=
  {group,key,title,message := .command action,enabled,
   shortcut := some {key := .character letter,control := true,shift}}

/-- All menu enablement and shortcut chords come from one table. -/
def commands (m : Model) := MenuCommands.build m [
  row "File" "new" "New note" .create 'n' false (·.notes.size < 32),
  row "File" "open" "Open sample" .openSample 'o' false (·.notes.size < 32),
  row "File" "quit" "Quit" .quit 'q',
  row "Edit" "rename" "Rename" .rename 'r',
  row "Edit" "copy" "Copy note" .copy 'c' true (fun s => !s.note.body.isEmpty),
  row "Edit" "paste" "Append paste" .paste 'v' true]

private def chooser (m : Model) (output : FileChooser.Output) : Model :=
  match output with
  | .active s request =>
    let s := match request with
      | none => s
      | some (.list ticket) =>
        let listing := samples.map fun note => FileChooser.Entry.mk (note.title ++ ".txt") .file
        match FileChooser.step s (.reply ticket (some listing)) with
        | .active next _ => next
        | .finished _ => s
    {m with dialog := some (.openSample s),status := "Choosing"}
  | .finished none => {m with dialog := none,status := "Ready"}
  | .finished (some grant) =>
    match samples.find? fun n => grant.path == FileChooser.child "/Samples" (n.title ++ ".txt") with
    | none => {m with dialog := none,status := "Unavailable"}
    | some note => add {m with opened := some grant} note "Opened"

private def invoke (m : Model) (a : Action) (token : Option UserActivation) : Response := Id.run do
  if m.dialog.isSome then return (m,[])
  let m := {m with menu := none,pending := none}
  match a with
  | .create => return (add m {title := "Untitled",body := ""} "New",[])
  | .rename => return ({m with dialog := some (.rename m.note.title),status := "Renaming"},[])
  | .quit => return (m,[.quit])
  | .openSample | .copy | .paste =>
    -- Route emits the widget command before the activation subscription
    -- of that same release. Never retain the capability in the model.
    let some act := token | return ({m with pending := some a},[])
    if a == .copy then return ({m with status := "Copy requested"},[.clipboardWrite act m.note.body])
    if a == .paste then return ({m with status := "Pasting"},[.clipboardRead (.pasted m.revision)])
    if m.notes.size ≥ 32 then return ({m with status := "Notebook full"},[])
    let request : DialogRequest := ⟨m.nextDialog,.openFile,"Open a sample"⟩
    let .ok dialog := FileChooser.start request "/Samples" | return ({m with status := "Unavailable"},[])
    return (chooser {m with nextDialog := m.nextDialog+1} dialog,[.openDialog act request])

private def gesture (m : Model) (e : Event) (token : UserActivation) : Response := Id.run do
  if let some a := m.pending then
    let cleared := {m with pending := none}
    match e.raw with
    | .pointer {action := .up 1,..} | .key {logical := .enter,..} | .key {logical := .space,..} =>
      return invoke cleared a (some token)
    | _ => return (cleared,[])
  let .key k := e.raw | return (m,[])
  if k.logical == .escape then
    return ({m with dialog := none,menu := none,status := "Ready"},[])
  if m.dialog.isSome || k.composition != .plain then return (m,[])
  let some ⟨_,some (.command a)⟩ := (commands m).route [.window] (fun _ => none) (fun _ => none) e
    | return (m,[])
  return invoke m a (some token)

private def update (msg : Msg) (m : Model) : Response := Id.run do
  match msg with
  | .gesture e token => return gesture m e token
  | .dismiss => return ({m with dialog := none,menu := none,status := "Ready"},[])
  | .draft text =>
    let some (.rename _) := m.dialog | return (m,[])
    return ({m with dialog := some (.rename (text.take 24).toString)},[])
  | .confirm =>
    let some (.rename draft) := m.dialog | return (m,[])
    let title := draft.trimAscii.toString
    if title.isEmpty then return (m,[])
    return (changed m {m.note with title} "Renamed",[])
  | .choose input =>
    let some (.openSample session) := m.dialog | return (m,[])
    return (chooser m (FileChooser.step session input),[])
  | _ =>
    if m.dialog.isSome then return (m,[])
    match msg with
    | .menu menu => return ({m with menu},[])
    | .command a => return invoke m a none
    | .select i =>
      if i ≥ m.notes.size then return (m,[])
      return ({m with selected := i,revision := m.revision+1,menu := none,status := "Selected"},[])
    | .edit body => return (changed m {m.note with body} "Edited",[])
    | .pasted revision text =>
      if revision != m.revision then return (m,[])
      let body := if m.note.body.isEmpty then text else m.note.body ++ "\n" ++ text
      if body.utf8ByteSize > Limits.default.paragraphBytes then return ({m with status := "Too long"},[])
      return (changed m {m.note with body} "Pasted",[])
    | .attach drop => return (changed m {m.note with attachments := drop.files} "Attached",[])
    | _ => return (m,[])

private def scenery : List DisplayList :=
  let paint := fun (p : Path) (c : Rgba) => DisplayList.fill p .nonzero (.solid c)
  let water := Path.rect 0 50 560 26
  let cape := (Path.empty.moveTo ⟨0,25⟩).cubicTo ⟨95,15⟩ ⟨115,49⟩ ⟨238,56⟩
    |>.lineTo ⟨0,60⟩ |>.close
  let isle := (Path.empty.moveTo ⟨398,50⟩).cubicTo ⟨478,48⟩ ⟨496,28⟩ ⟨560,31⟩
    |>.lineTo ⟨560,51⟩ |>.close
  let shore := (Path.empty.moveTo ⟨0,41⟩).cubicTo ⟨116,44⟩ ⟨90,65⟩ ⟨260,76⟩
    |>.lineTo ⟨0,76⟩ |>.close
  let tree := fun (x y h : Rat) =>
    paint ((Path.empty.moveTo ⟨x,y-h⟩).lineTo ⟨x-h/4,y⟩ |>.lineTo ⟨x+h/4,y⟩ |>.close)
      (.ofRgb 23 76 72)
  [
    paint (.rect 0 0 560 76) (.ofRgb 247 228 194),
    paint (.circle 330 35 25) (.ofRgb 238 133 68),
    paint isle (.ofRgb 123 166 148),
    paint water (.ofRgb 130 195 191),
    paint cape (.ofRgb 63 135 125),
    paint shore (.ofRgb 23 76 72),
    tree 21 49 32,tree 41 52 42,tree 64 55 26,tree 88 59 32,tree 104 62 23,
    paint (.rect 303 53 54 2) (.ofRgb 255 225 156),
    paint (.rect 314 59 36 2) (.ofRgb 255 225 156),
    paint (.rect 308 66 22 2) (.ofRgb 255 225 156)]

-- At a native-scale position inside this fixed-size window, one direct
-- row copy avoids solving an inverse affine transform at each beach pixel.
-- Keep PixelView's ordinary sampling for resized or translated-out content.
private def placeCoast (img : Image) (frame : IRect) : DisplayList := Id.run do
  if frame.x0 ≥ 0 && frame.y0 ≥ 0 && frame.x1 ≤ 608 && frame.y1 ≤ 496 &&
      frame.width == img.w && frame.height == img.h then
    if let .ok canvas := Surface.new .default frame.x1.toNat frame.y1.toNat then
      return .image (img.copyRows img.bounds canvas ⟨frame.x0,frame.y0⟩) .nearest
  return PixelView.draw img .nearest (.ofRgb 0 0 0) frame

-- Rasterize in local coordinates once. Wrapping the vector paths in a
-- translated canvas would repeat path evaluation on every editor frame.
private def coast : View Msg :=
  match Surface.new .default 560 76 with
  | .error _ => Text "Coastal walks"
  | .ok blank =>
    let tile : PaintedTree := ⟨⟨default,blank.bounds,true,blank.bounds,scenery,255,#[]⟩,none⟩
    let img := tile.render (.ofRect blank.bounds) blank
    (PixelView.ofImage img .nearest).mapNodes fun n =>
      {n with props.draw := some fun frame _ _ => placeCoast img frame}

private def bodyFace := Face.parse .default Driver.FontAsset.interRegular.bytes

-- Keep the selection transaction responsive even when several input
-- events share a display turn. Small ink clips let the painter skip groups
-- of glyphs at almost every pixel of the manuscript (Plan.md §4.4 T-7).
private def groups (ink : Paint) (gs : List OutlineGlyph) (rev : List DisplayList) :
    List DisplayList :=
  match gs with
  | [] => rev.reverse
  | g :: tail =>
    let run : TextPaint := ⟨(g :: tail.take 11).toArray,ink⟩
    groups ink (tail.drop 11) (.clip (.rect run.inkBounds) run.displayList :: rev)
termination_by gs.length
decreasing_by simp; omega

private def chunk (op : DisplayList) : DisplayList :=
  match op with
  | .glyphRun gs ink => .container (groups ink gs.toList [])
  | _ => op

/-- Clip each group of twelve editor glyphs to its exact ink bounds, falling
back to the original command if the validated display budget would be exceeded. -/
def shortRuns (d : DisplayList) : DisplayList :=
  match d with
  | .clip (.rect r) (.container ops) =>
    let split := DisplayList.clip (.rect r) (.container (ops.map chunk))
    if (split.validate .default).isOk then split else d
  | _ => d

open DisplayList

private theorem clip_ink (t : TextPaint) (p : Px) (bg : Rgba) :
    ⟦clip (.rect t.inkBounds) t.displayList⟧ p bg = ⟦t.displayList⟧ p bg := by
  rw [denote_clip_rect]
  split
  · rfl
  · next h => exact (t.outside p bg h).symm

private theorem groups_eq (ink : Paint) (gs : List OutlineGlyph) (rev : List DisplayList)
    (p : Px) (bg : Rgba) :
    ⟦container (groups ink gs rev)⟧ p bg =
      ⟦glyphRun gs.toArray ink⟧ p (⟦container rev.reverse⟧ p bg) := by
  cases gs with
  | nil => rw [groups]; simp [denote,eval]
  | cons g tail =>
    rw [groups,groups_eq,List.reverse_cons,denote_append,denote_cons,denote_empty,clip_ink]
    simp only [TextPaint.displayList,denote,eval,← Array.foldl_toList,
      ← List.foldl_append,List.cons_append,List.take_append_drop]
termination_by gs.length
decreasing_by simp; omega

private theorem chunk_eq (op : DisplayList) (p : Px) (bg : Rgba) :
    ⟦chunk op⟧ p bg = ⟦op⟧ p bg := by
  unfold chunk
  split
  · rw [groups_eq]
    simp
  · rfl

private theorem ops_eq (ops : List DisplayList) (p : Px) (bg : Rgba) :
    ⟦container (ops.map chunk)⟧ p bg = ⟦container ops⟧ p bg := by
  induction ops generalizing bg with
  | nil => rfl
  | cons d ds ih => rw [List.map_cons,denote_cons,denote_cons d,chunk_eq,ih]

/-- Every pixel of the manuscript retains its exact color, including
overlapping glyphs, selections, IME marks, the caret and empty runs. -/
theorem shortRuns_eq (d : DisplayList) (p : Px) (bg : Rgba) :
    ⟦shortRuns d⟧ p bg = ⟦d⟧ p bg := by
  unfold shortRuns
  split
  · dsimp only
    split
    · rw [denote_clip_rect,denote_clip_rect,ops_eq]
    · rfl
  · rfl

private def manuscript (m : Model) : View Msg := Id.run do
  let .ok font := bodyFace | return Text "Missing body font"
  let .ok b := TextBuffer.ofString .default m.note.body | return Text "Note too long"
  let .ok layout := EditorLayout.make {primary := font} b ⟨560,172⟩ 17 25
    | return Text "Unable to lay out this note"
  let v := TextEditor.editable "Note body" layout Msg.edit |>.id m.selected
  return v.mapNodes fun n =>
    let editor := n.props.editor.map fun c =>
      {c with paint := fun visual focus sz frame scale ink =>
        shortRuns (c.paint visual focus sz frame scale ink)}
    {n with props.editor := editor}

private def paper : ColorValue := .ofRgb 255 253 247
private def ink : ColorValue := .ofRgb 22 71 66
private def mist : ColorValue := .ofRgb 227 242 235

private def desk (m : Model) : View Msg :=
  (VStack (spacing := 14) do
    (HStack (spacing := 8) do
      Label "Field Notes" .pencil |>.font .headline
      MenuBar ⟨m.menu,Msg.menu⟩ (commands m).groups
      View.Spacer
      Button.plain "Copy" (.command .copy) |>.disabled m.note.body.isEmpty
      Button.plain "Paste" (.command .paste)
      Button.prominent "New note" (.command .create)
        |>.foreground (if m.dialog.isSome || m.notes.size ≥ 32 then .secondary else .onAccent)
        |>.disabled (m.notes.size ≥ 32))
      |>.frame (some 560) (some 44)
    coast
    (HStack do
      Text m.note.title |>.font .title
      View.Spacer
      Button.plain "Rename" (.command .rename))
      |>.frame (some 560) (some 40)
    manuscript m
    (HStack do
      Text "Drop files here" |>.accessibilityLabel "Attach files" |>.onFileDrop Msg.attach
        |>.padding 10 |>.background mist |>.onFileDrop Msg.attach
      if !m.note.attachments.isEmpty then
        Text s!"{m.note.attachments.size} attached" |>.font .caption
      View.Spacer
      Text m.status |>.font .caption
      Text s!"   {m.note.body.length} chars" |>.font .caption |>.foreground .secondary)
      |>.frame (some 560) (some 44))
    |>.frame (some size.w) (some size.h) |>.foreground ink |>.background paper

private def rename (draft : String) : View Msg :=
  (VStack (alignment := .leading) (spacing := 12) do
    Text "Rename note" |>.font .headline
    TextField.singleLine "Note name" ⟨draft,Msg.draft⟩
    HStack do
      Button "Cancel" .dismiss
      Button.prominent "Save" .confirm |>.disabled draft.trimAscii.isEmpty)
    |>.padding 16 |>.background .surface

/-- All popups and sheets are toolkit layers on the document window. -/
def document (m : Model) : View Msg :=
  let anchor := fun key =>
    let x : Len := if key == "File" then 150 else 200
    some (⟨x,28,x+48,66⟩ : Rect)
  let menu := MenuBar.popup m.menu (commands m).groups anchor ⟨240,136⟩
  let base := Layer.stack size (desk m) menu.toList.toArray
  let result := match m.dialog with
    | none => base
    | some (.rename value) => Sheet size base "rename" ⟨320,172⟩ (rename value)
    | some (.openSample s) => Sheet size base "open" ⟨360,308⟩ (s.view .choose 140)
  result.theme .light

/-- A second window for switching notes, disabled during modal operations. -/
def library (m : Model) : View Msg :=
  (VStack (alignment := .leading) (spacing := 14) do
    Label "Notebook" .folder |>.font .title
    Text s!"{m.notes.size} notes    /    Coastal walks" |>.font .caption
    (ScrollView do
      for (n,i) in m.notes.toList.zipIdx do
        Button.styled n.title (.select i) (if i == m.selected then .prominent else .plain)
          |>.foreground (if m.dialog.isSome then .secondary else if i == m.selected then .onAccent else ink)
          |>.frame (some 216) (some 38) (alignment := {horizontal := .leading})
          |>.id i)
      |>.frame (some 248) (some 210) (alignment := {horizontal := .leading,vertical := .top})
      |>.clipped
    Button "Open sample" (.command .openSample) |>.disabled (m.notes.size ≥ 32))
    |>.padding 20 |>.frame (some librarySize.w) (some librarySize.h)
    |>.foreground ink |>.background mist |>.disabled m.dialog.isSome |>.theme .light

private def fixed (sz : Size) : WindowOptions :=
  {initial := some sz,minimum := some sz,maximum := some sz}

/-- No model-supplied text, clipboard bytes or filenames in native titles. -/
def title (m : Model) : String :=
  let state := match m.menu with
    | some "File" => "File menu"
    | some "Edit" => "Edit menu"
    | _ => m.status
  s!"Field Notes - {m.selected+1} - {state}"

private def scene (m : Model) : Scene Msg :=
  let main := { Window (title m) (document m) with options := fixed size }
  main.addWindow libraryKey "Field Notes - Library" (library m) (fixed librarySize)

/-- The same two-window program drives X11 and deterministic scripted inputs. -/
def program : Program Model Msg Empty Unit where
  init := ({},[])
  update := update
  scene := scene
  subscriptions _ := [.activated Msg.gesture]

end Tests.Scenes.Notes
