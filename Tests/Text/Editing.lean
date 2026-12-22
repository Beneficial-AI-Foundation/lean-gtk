import LeanGtk.Text.History
import Tests.Kit.Suite

/-! # Cluster editing, selection, history and limits (Plan.md §4.4 T-3, §9) -/

namespace Tests.Text.Editing

open LeanGtk

private def edits (s : String) (commands : List Edit) (text : String)
    (anchor caret : Nat) : Bool :=
  let result := do
    let b ← TextBuffer.ofString .default s
    commands.foldlM TextBuffer.apply b
  match result with
  | .error _ => false
  | .ok b =>
    b.text == text && b.anchor == anchor && b.caret == caret &&
      b.clusters == Grapheme.clusters text && b.stop ≤ b.length

private def snapshots : Result Bool := do
  let lim := { Limits.default with undo := 2 }
  let b ← TextBuffer.ofString lim "a👩🏽‍💻b"
  let h := EditHistory.start (b.select 2 1)
  let h₁ ← h.apply (.insert "x")
  let h₂ ← h₁.apply (.insert "y")
  let h₃ ← h₂.apply (.insert "z")
  let branch ← h₃.undo.apply (.insert "q")
  return h.current.selected == "👩🏽‍💻" &&
    h₁.current.text == "axb" && h₁.undo.current.text == b.text &&
    h₁.undo.current.anchor == 2 && h₁.undo.current.caret == 1 &&
    h₃.length == 2 && h₃.evictions == 1 && h₃.undo.undo.current.text == "axb" &&
    h₃.undo.undo.undo.current.text == "axb" && h₃.undo.redo.current.text == "axyzb" &&
    branch.length == 2 && branch.future.isEmpty && branch.redo.current.text == "axyqb"

private def limits : Result Bool := do
  let lim := { Limits.default with paragraphBytes := 4, undo := 0 }
  let h ← (EditHistory.start (TextBuffer.empty lim)).apply (.insert "🌟")
  let smaller ← h.apply .selectAll
  let ok ← smaller.apply (.insert "é")
  let tooLarge := match h.apply (.insert "a") with
    | .error (.limitExceeded .paragraphBytes 5 4) => true
    | _ => false
  return tooLarge && h.length == 0 && h.undo.current.text == "🌟" && ok.current.text == "é"

private def run : IO Nat := do
  let mut n := 0
  n := n + (← expect "backspace removes a whole emoji cluster"
    (edits "a👩🏽‍💻" [.deleteBackward] "a" 1 1))
  n := n + (← expect "forward delete removes the combining mark with its base"
    (edits "ae\u0301b" [.select 1 1, .deleteForward] "ab" 1 1))
  n := n + (← expect "insert ZWJ merges both sides and snaps after the merged cluster"
    (edits "👩💻x" [.select 1 1, .insert "\u200D"] "👩‍💻x" 1 1))
  n := n + (← expect "delete a separator to merge neighbouring clusters"
    (edits "a\n\u0301b" [.select 1 1, .deleteForward] "a\u0301b" 1 1))
  n := n + (← expect "regional indicator parity changes beyond the insertion"
    (edits "🇧🇨🇩" [.select 0 0, .insert "🇦"] "🇦🇧🇨🇩" 1 1))
  n := n + (← expect "extend a backward selection by cluster"
    (edits "ab🇩🇪" [.move .cluster .backward true, .move .cluster .backward true] "ab🇩🇪" 3 1))
  n := n + (← expect "collapse a reversed selection to the right"
    (edits "abcd" [.select 3 1, .move .cluster .forward] "abcd" 3 3))
  n := n + (← expect "clamped indices and select all"
    (edits "abcd" [.select 90 20, .deleteForward, .selectAll, .insert "é"] "é" 1 1))
  n := n + (← expect "word motion uses Unicode letters and punctuation"
    (edits "a_1, βγ" [.move .word .backward, .move .word .backward true] "a_1, βγ" 5 0))
  n := n + (← expect "forward word motion"
    (edits "a_1, βγ" [.select 0 0, .move .word .forward] "a_1, βγ" 5 5))
  n := n + (← expect "line motion counts CRLF once and clamps to shorter line"
    (edits "ab🌟\r\nx\nyz" [.select 3 3, .move .line .forward] "ab🌟\r\nx\nyz" 5 5))
  n := n + (← expect "up through an empty line"
    (edits "a\n\nb" [.move .line .backward true] "a\n\nb" 4 2))
  n := n + (← expect "undo, redo, eviction, branching and reversed selection"
    (match snapshots with | .ok true => true | _ => false))
  n := n + (← expect "zero undo capacity and exact UTF-8 byte limits"
    (match limits with | .ok true => true | _ => false))
  return n

/-- Reference text editing examples. -/
def suite : Suite := ⟨"Text.Editing", run⟩

end Tests.Text.Editing
