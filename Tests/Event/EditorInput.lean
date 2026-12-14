import LeanGtk.Event.EditorInput
import Tests.Kit.Suite

/-! # Multiline controller scripts (Plan.md §4.4 T-3, §4.6 H-10) -/

namespace Tests.Event.EditorInput
open LeanGtk LeanGtk.EditorInput

private abbrev Model := State .default
private abbrev Layout := EditorLayout .default
private def size : Size := ⟨180,120⟩
private def origin : Point := ⟨13,17⟩
private def ctrl : Modifiers := {control := true}

private def key (k : LogicalKey) (mods : Modifiers := {}) (tag : CompositionKey := .plain)
    (down := true) : RawEvent :=
  .key {physical := 20,logical := k,modifiers := mods,down,composition := tag}

private def send (s : Model) (e : Layout) (raw : RawEvent) (now := 0)
    (synthetic := false) : Result (Model × Bool) :=
  s.handle e now origin size ⟨raw,synthetic⟩

private def typing (e : Layout) : Bool := Id.run do
  let s := State.start (TextBuffer.empty .default)
  let .ok (hint,false) := send s e (key (.character 'e')) | return false
  let .ok (a,true) := send hint e (.text (.commit "e")) 1 | return false
  let .ok (second,false) := send a e (key (.character '\u0301')) 2 | return false
  let .ok (b,true) := send second e (.text (.commit "\u0301")) 3 | return false
  let .ok (undo,true) := send b e (key (.character 'z') ctrl) | return false
  let .ok (redo,true) := send undo e (key (.character 'Z') {ctrl with shift := true}) | return false
  let .ok (line,true) := send redo e (key .enter) | return false
  let .ok (tab,true) := send line e (key .tab) | return false
  let .ok (typed,true) := send tab e (.text (.commit "one two")) | return false
  let .ok (word,true) := send typed e (key .backspace ctrl) | return false
  let .ok (back,true) := send word e (key .backspace) 50 | return false
  let .ok (back2,true) := send back e (key .backspace) 60 | return false
  let .ok (before,true) := send back2 e (key (.character 'z') ctrl) | return false
  return hint.buffer.text.isEmpty && b.buffer.length == 1 && b.edits.history.past.length == 1 &&
    undo.buffer.text.isEmpty && redo.buffer.text == "e\u0301" &&
    word.buffer.text == "e\u0301\n\tone " && back2.buffer.text == "e\u0301\n\ton" &&
    before.buffer.text == word.buffer.text && (s.change? before) == some before.buffer.text &&
    !(send before e (key .left)).isOk

private def ime (e : Layout) : Bool := Id.run do
  let s := State.start (e.buffer.select 3 0)
  let .ok (a,true) := send s e (.text (.preedit "e\u0301" 18)) | return false
  let .ok (hold,true) := send a e (key .delete) | return false
  let .ok (ignored,false) := send hold e (.text (.commit "oops")) 1 true | return false
  let .ok (leave,true) := send hold e (key .escape) | return false
  for mods in [ctrl,{shift := true},{ctrl with shift := true}] do
    let .ok (through,false) := send hold e (key .tab mods) | return false
    if through.preedit.isSome || through.buffer.selected != "one" then return false
  for reset in [WindowEvent.focus false,.closed,.unmapped,.disconnected] do
    let .ok (clear,false) := send hold e (.window reset) | return false
    if clear.preedit.isSome || clear.buffer.selected != "one" then return false
  let .ok (committed,true) := send hold e (.text (.commit "猫\n")) | return false
  let .ok b := TextBuffer.ofString .default committed.buffer.text | return false
  let echo := State.sync (some committed) b
  let remount := State.sync none b
  let changed := State.sync (some hold) b
  let .ok (old,true) := send echo e (key (.character 'z') ctrl) | return false
  return hold.preedit.any (fun p => p.text == "e\u0301" && p.cursor == 2) &&
    ignored.buffer.selected == "one" && (s.change? a).isNone && leave.preedit.isNone &&
    leave.buffer.selected == "one" && committed.buffer.text == "猫\n two\r\nthree\n" &&
    old.edits.position == s.edits.position && old.buffer.text == s.buffer.text &&
    remount.edits.history.past.isEmpty && changed.preedit.isNone && changed.buffer.text == b.text

private def compose (e : Layout) : Bool := Id.run do
  let s := State.start (e.buffer.select 3 0)
  let dead := key (.other 0xfe51) {} .start
  let last := key (.character 'e') {} .continuation
  let .ok (a,true) := send s e dead | return false
  let .ok (held,false) := send a e (key (.other 0xfe51) {} .plain false) | return false
  let .ok (done,true) := send held e last | return false
  let .ok (noneLeft,true) := send done e last | return false
  let .ok (stale,true) := send a.reset e last | return false
  let .ok (ime,true) := send a e (.text (.preedit "外" 1)) | return false
  let .ok (external,true) := send ime e dead | return false
  let .ok (cancelled,true) := send a e (key .backspace {} .continuation) | return false
  return a.preedit.isSome && done.preedit.isNone && done.buffer.text == "é two\r\nthree\n" &&
    noneLeft.edits.history.past.length == 1 && noneLeft.buffer.text == done.buffer.text &&
    stale.buffer.text == s.buffer.text && stale.compose == .idle &&
    external.preedit.any (·.text == "外") && external.compose == .idle &&
    cancelled.preedit.isNone && cancelled.buffer.selected == "one"

private def pointing (e : Layout) : Bool := Id.run do
  let s := State.start e.buffer
  let sample := fun (action : PointerAction) (x y : Len) =>
    RawEvent.pointer {action,position := origin + ⟨x,y⟩}
  let down := sample (.down 1) 34 20
  let up := sample (.up 1) 34 20
  let .ok (_,false) := send s e (sample .move 4 60) | return false
  let .ok (a,true) := send s e down 1 | return false
  let .ok (b,true) := send a e up 2 | return false
  let .ok (word,true) := send b e down 10 | return false
  let .ok (held,true) := send word e (sample .move 60 20) 11 | return false
  let .ok (cancel,false) := send held e (sample (.up 1) 4 60) 12 true | return false
  let .ok (drag,true) := send word e (sample (.up 1) 4 60) 12 | return false
  let .ok (row,true) := send b e (key .down {shift := true}) | return false
  let .ok (all,true) := send row e (key (.character 'a') ctrl) | return false
  let .ok (deleted,true) := send all e (key .delete) | return false
  return b.buffer.caret == 3 && word.buffer.selected == "one" &&
    held.buffer.selected == "one two" && cancel.drag.isNone &&
    cancel.buffer.selected == held.buffer.selected && drag.buffer.selected == "one two\r\nthree" &&
    row.buffer.anchor == 3 && row.buffer.caret == 11 && row.edits.position.column.isSome &&
    all.buffer.selected == e.buffer.text && deleted.buffer.text.isEmpty

private def limits : Bool := Id.run do
  let s := State.start (TextBuffer.empty {Limits.default with paragraphBytes := 2,undo := 0})
  let .error (.limitExceeded .paragraphBytes 3 2) := s.text 0 (.preedit "猫" 0) | return false
  let .ok done := s.text 0 (.commit "é") | return false
  let .error (.limitExceeded .paragraphBytes 3 2) := done.text 1 (.commit "!") | return false
  let .ok same := done.command .undo | return false
  return same.buffer.text == "é" && done.edits.history.past.isEmpty && done.edits.history.evictions == 1

/-- Check physical dispatch, retained state, IME and pointer capture. -/
def suite : Suite where
  name := "event.editorInput"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "editor font" false
    let .ok b := TextBuffer.ofString .default "one two\r\nthree\n" | return ← expect "buffer" false
    let .ok e := (State.start (b.select 0 0)).layout {primary := face} size 20 40
      | return ← expect "editor layout" false
    let a ← expect "companion, coalescing and command routing" (typing e)
    let b ← expect "focus, external preedit and binding echo" (ime e)
    let c ← expect "local Compose ownership and single insertion" (compose e)
    let d ← expect "drag, repaired release and vertical selection" (pointing e)
    let f ← expect "bounded preedit, commit and disabled undo" limits
    return a+b+c+d+f

end Tests.Event.EditorInput
