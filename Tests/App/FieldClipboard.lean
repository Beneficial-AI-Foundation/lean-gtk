import LeanGtk.Test.Harness
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # Copy and cut in a live text field (Plan.md §4.6 H-7/H-10, §4.9 X-6, §4.11 C-1; issue #49)

The checks run what `Spec/Security/FieldClipboard.lean` states, with the keys that a user presses. The
program has its own shortcuts on Control+C, Control+X and Control+V, and shows its state as text. -/

namespace Tests.App.FieldClipboard
open LeanGtk

private def lim : Limits := .default

private inductive Msg where
  | changed (text : String)
  | shortcut
  | press

private structure Model where
  value : String
  changes : Nat := 0
  shortcuts : Nat := 0
  presses : Nat := 0

private inductive Kind where
  | area | line | secret

private def field (font : Face lim) (kind : Kind) (m : Model) : View Msg :=
  match kind with
  | .line => TextField "Field" ⟨m.value,.changed⟩
  | .secret => SecureField "Field" ⟨m.value,.changed⟩
  | .area => Id.run do
    let .ok b := TextBuffer.ofString lim m.value | return Spacer
    let .ok e := EditorLayout.make {primary := font} b ⟨200,60⟩ 16 20 | return Spacer
    return TextEditor.editable "Field" e .changed

private def program (font : Face lim) (kind : Kind) (value : String) : Program Model Msg Empty Unit where
  init := ({value},[])
  update msg m := match msg with
    | .changed s => ({m with value := s,changes := m.changes+1},[.announce s])
    | .shortcut => ({m with shortcuts := m.shortcuts+1},[])
    | .press => ({m with presses := m.presses+1},[])
  scene m := Window "Clipboard" (VStack (spacing := 0) do
    field font kind m
    Button "Next" Msg.press
    Text s!"changes {m.changes} shortcuts {m.shortcuts}")

private def ctrl : Modifiers := {control := true}
private def select : Modifiers := {control := true,shift := true}

private def host : Host.Config Msg lim :=
  {routing.shortcuts := Shortcut.build
    (['c','x','v'].map fun c => ⟨{key := .character c,control := true},.shortcut,.window,true,false⟩)}

private def passes (font : Face lim) (kind : Kind) (value : String) (script : UITest.App → UITest Unit) :
    Bool :=
  match UITest.run {fonts := .single font,width := 240,height := 160}
      (do script (← UITest.launchWith (program font kind value) .ordinary host)) with
  | .ok (_,report) => (report.replay ()).isOk
  | .error _ => false

private def holds (what : String) (ok : Bool) : UITest Unit :=
  ⟨fun ctx => if ok then .ok ((),ctx) else .error (.invalidArgument what)⟩

private def clip (text : Option String) : UITest Unit := do
  holds "clipboard" ((← UITest.clipboard) == text)

private def says (app : UITest.App) (changes shortcuts : Nat) : UITest Unit :=
  app.expect (.text s!"changes {changes} shortcuts {shortcuts}")

private def chord (app : UITest.App) (c : Char) : UITest Unit := app.key (.character c) ctrl

/-- Put the caret at the end and select the last word. -/
private def lastWord (app : UITest.App) : UITest Unit := do
  app.key .tab
  app.key .end
  app.key .left select

private def copies (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    clip none
    lastWord app
    chord app 'c'
    clip (some "two")
    says app 0 0
    -- The selection is still there, so typing replaces it.
    app.event (.text (.commit "six"))
    says app 1 0
    app.key .left select
    app.key (.character 'C') {«meta» := true}
    clip (some "six")
    -- The key with Shift is not a key of the field.
    UITest.setClipboard "other"
    app.key (.character 'C') select
    clip (some "other")

private def cuts (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    chord app 'x'
    clip (some "two")
    says app 1 0
    -- Nothing is selected now, so a second cut keeps everything.
    chord app 'x'
    clip (some "two")
    says app 1 0
    -- One undo brings back the text with its selection.
    chord app 'z'
    says app 2 0
    UITest.setClipboard "other"
    chord app 'c'
    clip (some "two")
    app.key (.character 'a') ctrl
    chord app 'c'
    clip (some "one two")

private def secret (font : Face lim) : Bool :=
  passes font .secret "one two" fun app => do
    app.key .tab
    app.key (.character 'a') ctrl
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    clip (some "other")
    says app 0 0
    -- The text is still there and still selected.
    app.event (.text (.commit "x"))
    says app 1 0
    clip (some "other")

private def empty (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    app.key .tab
    app.key .end
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    -- Paste is not there yet. The field keeps its key, and nothing happens.
    chord app 'v'
    clip (some "other")
    says app 0 0

private def shortcuts (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    chord app 'c'
    says app 0 1
    clip none
    lastWord app
    chord app 'c'
    says app 0 1
    clip (some "two")
    -- The button takes the focus from the field. In several lines a plain Tab types a tab.
    app.key .tab (if kind matches .area then ctrl else {})
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    chord app 'v'
    says app 0 4
    clip (some "other")

private def composing (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    app.event (.text (.preedit "ab" 2))
    chord app 'c'
    chord app 'x'
    clip none
    says app 0 0
    -- The text of the input method is still open and replaces the selection.
    app.event (.text (.commit "ab"))
    says app 1 0
    app.key (.character 'a') ctrl
    chord app 'c'
    clip (some "one ab")
    -- A Compose sequence ends, without a write.
    app.event (.key {physical := 9,logical := .other 0xfe51,down := true,composition := .start})
    UITest.setClipboard "other"
    chord app 'c'
    clip (some "other")
    chord app 'c'
    clip (some "one ab")

private def config (font : Face lim) : Runtime.Config Msg lim :=
  {context := {fonts := .single font,constraints := .tight ⟨240,160⟩}
   target := {w := 240,h := 160},host}

private def press (logical : LogicalKey) (modifiers : Modifiers := {}) (again := false) : RawEvent :=
  .key {physical := 25,logical,modifiers,down := true,«repeat» := again}

/-- The write comes before the commands that `update` returns for the same key. -/
private def order (font : Face lim) : Bool := Id.run do
  let p := program font .line "one two"
  let .ok start := Headless.start p (config font) | return false
  let mut m := start
  for e in [press .tab,press .end,press .left select,press (.character 'x') ctrl] do
    let .ok next := Headless.send p m (.native e) | return false
    m := next
  let commands : List (Cmd Msg Empty) := m.steps.toList.flatMap fun s => s.output.records.map (·.command)
  let requests : List (Commands.Request Msg Empty) := m.steps.toList.flatMap fun s => s.output.records.map (·.request)
  let [.clipboardWrite token "two",.announce "one "] := commands | return false
  let (.privileged other (.clipboardWrite "two")) :: _ := requests | return false
  return token == other && m.clipboard == some "two" && m.state.model.value == "one "

/-- Several windows: a write of the second one, and the shared clipboard. -/
private def windows (font : Face lim) : Bool := Id.run do
  let about := WindowKey.named "about"
  let one := program font .line "one two"
  let p : Program Model Msg Empty Unit := {one with
    scene := fun m => (one.scene m).addWindow about "About" (field font .area m)}
  let .ok start := Headless.Multi.start p (config font) | return false
  let some owner := start.machine.state.roster.owner? about | return false
  let mut r := start
  for e in [press .tab,press .end,press .left select,press (.character 'x') ctrl] do
    let .ok next := Headless.Multi.send p r (.native owner e) | return false
    r := next
  let records : List (WindowRoster.Owner × Commands.Receipt Msg Empty) := r.steps.toList.flatMap (·.output.records.toList)
  let [(a,⟨.clipboardWrite _ "two",.privileged _ (.clipboardWrite "two")⟩),(b,⟨.announce "one ",_⟩)] := records
    | return false
  let .ok later := Headless.Multi.send p r (.native ⟨.main,1⟩ (press .tab)) | return false
  return a == owner && b == owner && r.clipboard == some "two" && later.clipboard == some "two" &&
    r.machine.state.model.value == "one "

/-- Issue #49: the keys for copy and cut in the field that has the keyboard. -/
def suite : Suite where
  name := "app.fieldClipboard"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse lim bytes | return ← expect "field clipboard font" false
    let mut failures := 0
    for (name,kind) in [("TextEditor",Kind.area),("TextField",.line)] do
      failures := failures + (← expect s!"{name}: copy writes the selected word" (copies font kind))
      failures := failures + (← expect s!"{name}: cut deletes it, and one undo restores it" (cuts font kind))
      failures := failures + (← expect s!"{name}: an empty selection changes nothing" (empty font kind))
      failures := failures + (← expect s!"{name}: shortcuts of the program" (shortcuts font kind))
      failures := failures + (← expect s!"{name}: a composition keeps its text" (composing font kind))
    let a ← expect "a secret field leaves the clipboard alone and keeps its text" (secret font)
    let b ← expect "the write comes before the commands of update" (order font)
    let c ← expect "a second window writes to the shared clipboard" (windows font)
    return failures+a+b+c

end Tests.App.FieldClipboard
