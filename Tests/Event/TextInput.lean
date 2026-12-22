import LeanGtk.Event.TextInput
import Tests.Kit.Suite

/-! # Text input stream probes (Plan.md §4.6 H-10) -/

namespace Tests.Event.TextInput

open LeanGtk

private def composition : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "A👩‍💻B" | return false
  let s := LeanGtk.TextInput.start (b.select 2 1)
  let .ok a := s.step (.preedit "ka" 2) | return false
  let .ok mid := a.handle ⟨.text (.preedit "e\u0301" 9),false⟩ | return false
  let some p := mid.composition | return false
  let .ok done := mid.handle ⟨.text (.commit "é"),false⟩ | return false
  return p.cursor == 2 && p.text == "e\u0301" && mid.buffer.selected == "👩‍💻" &&
    mid.history.length == 0 && done.buffer.text == "AéB" && done.composition.isNone &&
    done.history.length == 1 && done.history.undo.current.anchor == 2 &&
    done.history.undo.current.caret == 1 && done.history.undo.current.text == b.text

private def reset : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "saved" | return false
  let .ok history := (EditHistory.start (b.select 3 1)).apply (.insert "draft") | return false
  let s : LeanGtk.TextInput Limits.default := { history := history.undo }
  let .ok pending := s.run [.preedit "tr" 1, .preedit "trial" 4] | return false
  for w in [WindowEvent.focus false, .unmapped, .disconnected, .closed] do
    let .ok next := pending.handle ⟨.window w,false⟩ | return false
    if next.composition.isSome || next.buffer.text != "saved" ||
        next.buffer.anchor != 3 || next.buffer.caret != 1 ||
        next.history.redo.current.text != history.current.text then return false
  let .ok cancelled := pending.step .cancel | return false
  return cancelled.composition.isNone && cancelled.buffer.selected == "av" &&
    cancelled.history.past.isEmpty && cancelled.history.future.length == 1

private def ordering : Bool := Id.run do
  let s := LeanGtk.TextInput.start (TextBuffer.empty .default)
  let .ok done := s.run [.commit "a", .preedit "scratch" 1, .commit "a", .cancel,
    .preedit "different" 4, .commit "\u0301"] | return false
  return done.buffer.text == "aa\u0301" && done.history.length == 3 &&
    done.buffer.length == 2 && done.buffer.caret == 2 && done.history.undo.current.text == "aa"

private def limits : Bool := Id.run do
  let lim := { Limits.default with paragraphBytes := 4 }
  let .ok b := TextBuffer.ofString lim "abc" | return false
  let s := LeanGtk.TextInput.start b
  let .error (.limitExceeded .paragraphBytes 5 4) := s.step (.preedit "éabc" 1) | return false
  let .ok mid := s.step (.preedit "é" 1) | return false
  let .error (.limitExceeded .paragraphBytes 5 4) := mid.step (.commit "é") | return false
  let .ok t := mid.edit .selectAll | return false
  let .ok done := t.step (.commit "é") | return false
  return t.composition.isNone && done.buffer.text == "é"

/-- Overlay isolation, cancellation, repeated commits and byte limits. -/
def suite : Suite where
  name := "event.textInput"
  run := do
    let mut n := 0
    n := n + (← expect "selection, scalar cursor and commit undo" composition)
    n := n + (← expect "explicit and window cancellation retain redo" reset)
    n := n + (← expect "every commit ordered once, combining mark resegmented" ordering)
    n := n + (← expect "bounded overlay and atomic commit failure" limits)
    return n

end Tests.Event.TextInput
