import LeanGtk.Text.EditCommands
import Tests.Kit.Suite

/-! # Full editor command and transaction scripts (Plan.md §4.4 T-3) -/

namespace Tests.Text.EditCommands
open LeanGtk LeanGtk.EditCommands

private def grouped : Bool := Id.run do
  let initial := State.start (TextBuffer.empty .default)
  let .ok a := initial.apply (.coalesce 10 (.typeText "e")) | return false
  let .ok b := a.apply (.coalesce 20 (.typeText "\u0301")) | return false
  let .ok c := b.apply (.coalesce 750000020 (.typeText "!")) | return false
  let .ok undo := c.apply .undo | return false
  let .ok again := undo.apply .redo | return false
  let .ok late := c.apply (.coalesce 1500000021 (.typeText "x")) | return false
  let .ok jump := late.apply (.coalesce 0 (.typeText "y")) | return false
  let .ok breakLine := jump.apply (.coalesce 1 (.typeText "\n")) | return false
  let .ok final := breakLine.apply (.coalesce 2 (.typeText "z")) | return false
  return b.buffer.length == 1 && b.buffer.caret == 1 && c.history.past.length == 1 &&
    undo.buffer.text.isEmpty && again.buffer.text == "e\u0301!" && again.buffer.caret == 2 &&
    again.group.isNone && late.history.past.length == 2 && jump.history.past.length == 3 &&
    final.history.past.length == 5 && final.buffer.text == "e\u0301!xy\nz"

private def reversed : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "one two" | return false
  let initial := State.start b
  let p : Navigate.ResultPosition := ⟨7,4,.upstream,some 36⟩
  let .ok selected := initial.apply (.select p) | return false
  let .ok changed := selected.apply (.coalesce 1 (.typeText "A")) | return false
  let .ok typed := changed.apply (.coalesce 2 (.typeText "B")) | return false
  let .ok first := typed.apply .undo | return false
  let .ok previous := first.apply .undo | return false
  let .ok cut := previous.apply (.edit .cut) | return false
  let .ok word := cut.apply (.edit (.deleteWord .backward)) | return false
  let .ok branch := word.apply .redo | return false
  return selected.history.past.isEmpty && selected.buffer.selected == "two" &&
    first.buffer.text == "one A" && previous.position == p && previous.buffer.text == b.text &&
    cut.buffer.text == "one " && cut.history.future.isEmpty && branch.buffer.text.isEmpty

private def deletion : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "a👩‍💻bc" | return false
  let s := State.start (b.select 3 3)
  let .ok a := s.apply (.coalesce 1 .backspace) | return false
  let .ok d := a.apply (.coalesce 2 .backspace) | return false
  let .ok f := d.apply (.coalesce 3 .deleteForward) | return false
  let .ok noop := f.apply (.coalesce 4 .deleteForward) | return false
  let .ok back := noop.apply .undo | return false
  let .ok again := back.apply .undo | return false
  return d.buffer.text == "ac" && d.history.past.length == 1 && f.buffer.text == "a" &&
    noop.history.past.length == 2 && noop.group.isNone && back.buffer.text == "ac" &&
    again.buffer.text == "a👩‍💻bc" && again.buffer.caret == 3

private def transaction : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 12,undo := 1}
  let initial := State.start (TextBuffer.empty lim)
  let tx : Transaction := ⟨.insert "a", [.insert "\u0301",.newline,.tab,.insert "line"]⟩
  let .ok a := initial.apply (.transaction tx) | return false
  let .ok back := a.apply .undo | return false
  let .ok same := back.apply (.edit .backspace) | return false
  let .ok b := same.apply .redo | return false
  let .ok c := b.apply (.edit (.replace 7 3 "ok")) | return false
  let .ok d := c.apply .undo | return false
  let .error (.limitExceeded .paragraphBytes _ 12) :=
    initial.apply (.transaction {tx with rest := tx.rest ++ [.insert "overflow"]}) | return false
  let zero := State.start (TextBuffer.empty {lim with undo := 0})
  let .ok typed := zero.apply (.coalesce 0 (.typeText "A")) | return false
  let .ok unchanged := typed.apply .undo | return false
  return a.buffer.text == "a\u0301\n\tline" && a.buffer.length == 7 && back.buffer.length == 0 &&
    b.buffer.text == a.buffer.text && c.buffer.text == "a\u0301\n\tok" &&
    c.history.evictions == 1 && d.buffer.text == b.buffer.text && d.history.past.isEmpty &&
    unchanged.history.evictions == 1 && unchanged.buffer.text == "A" &&
    unchanged.history.past.isEmpty && unchanged.history.future.isEmpty

private def movement (face : Face Limits.default) : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "abcd\nx\nabcd" | return false
  let .ok layout := EditorLayout.make {primary := face} b ⟨100,120⟩ 20 40 | return false
  let s := State.start (b.select 3 3)
  let .ok a := s.apply (.move layout (.vertical .forward)) | return false
  let .ok m := a.apply (.move layout (.vertical .forward) true) | return false
  let .ok pasted := m.apply (.edit (.insert "value")) | return false
  let .ok back := pasted.apply .undo | return false
  let .ok next := back.apply (.move layout (.document .forward)) | return false
  let .ok restored := next.apply .redo | return false
  return a.buffer.caret == 6 && a.position.column == some 36 &&
    m.buffer.anchor == 6 && m.buffer.caret == 10 && back.position == m.position &&
    !(pasted.apply (.move layout (.lineEdge .forward))).isOk &&
    next.position.column.isNone && restored.buffer.text == pasted.buffer.text

/-- Whole-grapheme edits, exact command/group inversion and history policy. -/
def suite : Suite where
  name := "text.editCommands"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "parse monospace" false
    let a ← expect "typing combines, gap, rollback and newline split" grouped
    let b ← expect "reverse selection restored with affinity and column" reversed
    let c ← expect "whole-cluster deletion, direction and no-op" deletion
    let d ← expect "atomic batches, redo and zero capacity" transaction
    let e ← expect "exact visual navigation and stale layout refusal" (movement face)
    return a+b+c+d+e

end Tests.Text.EditCommands
