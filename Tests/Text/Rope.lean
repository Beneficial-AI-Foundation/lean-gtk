import LeanGtk.Text.Fast.Rope
import Tests.Kit.Suite

/-! # Piece splices, grapheme joins and representation changes (Plan.md §4.4 T-3, §8.4 P-2) -/

namespace Tests.Text.Rope
open LeanGtk

private def same {lim : Limits} (r : Rope.Buffer lim) (b : TextBuffer lim) : Bool :=
  let a := r.abs
  a.text == b.text && a.clusters == b.clusters && a.anchor == b.anchor && a.caret == b.caret

private def trace (s : String) (edits : List Edit) : Bool := Id.run do
  let .ok initial := Rope.ofString .default s | return false
  let .ok ref := TextBuffer.ofString .default s | return false
  let mut current := initial
  let mut previous := ref
  for e in edits do
    let .ok next := current.apply e | return false
    let .ok expected := previous.apply e | return false
    unless same next expected do return false
    current := next
    previous := expected
  let .ok result := initial.applyAll edits | return false
  return same result previous && same initial ref

private def contextual : Bool :=
  trace "e" [.insert "\u0301",.deleteBackward,.insert "ab",.insert "\r",.insert "\n"] &&
  trace "👩💻x" [.select 1 1,.insert "\u200D",.deleteBackward,.insert "a"] &&
  trace "🇧🇨🇩" [.select 0 0,.insert "🇦",.deleteForward,.move .cluster .backward true] &&
  trace "a\n\u0301b" [.select 1 1,.deleteForward,.selectAll,.insert "x"]

private def allSplits : Bool := Id.run do
  for a in [:10] do
    for c in [:10] do
      for e in [Edit.insert "XY",.insert "",.deleteForward,.deleteBackward] do
        unless trace "abcdef" [.select 3 3,.insert "12",.select a c,e] do return false
  return true

private def sharing : Bool := Id.run do
  let .ok initial := Rope.ofString .default "abcdef" | return false
  let .ok result := initial.applyAll [.select 4 2,.insert "XY"] | return false
  let .table t := result | return false
  let [right,added,left] := t.pieces | return false
  let .table compact := result.compact | return false
  let .ok joined := result.apply (.insert "\u0301") | return false
  let .contextual b := joined | return false
  let .ok (.table back) := joined.apply .deleteBackward | return false
  return right.source.size == 6 && left.source == right.source &&
    right.first == 4 && right.count == 2 && left.first == 0 && left.count == 2 &&
    added.count == 2 && t.abs.text == "abXYef" && compact.pieces.length == 1 &&
    same result.compact t.abs && b.caret == 4 && back.abs.text == "abXef" &&
    initial.abs.text == "abcdef"

private def budget : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 4}
  let .error (.limitExceeded .paragraphBytes 5 4) := Rope.ofString lim "abcde" | return false
  let .ok r := Rope.ofString lim "abcd" | return false
  let .error (.limitExceeded .paragraphBytes 6 4) :=
    r.applyAll [.select 1 3,.insert "😀",.deleteBackward] | return false
  let .error (.limitExceeded .paragraphBytes 5 4) := r.apply (.insert "x") | return false
  let .ok next := r.applyAll [.select 3 1,.insert "é"] | return false
  return next.abs.text == "aéd" && next.abs.caret == 2

private def typing : Bool := Id.run do
  let s := String.intercalate "\n" (List.replicate 10000 "a")
  let .ok r := Rope.ofString .default s | return false
  let .ok (.table t) := r.applyAll (List.replicate 1000 (.insert "b")) | return false
  return t.pieces.length == 1001 && t.size == 20999 && t.caret == t.size &&
    t.abs.text == s.pushn 'b' 1000

/-- Compare every edit state and exercise the S5 end-typing workload. -/
def suite : Suite where
  name := "text.rope"
  run := do
    let mut n ← expect "400 directed splice cases including clamped endpoints" allSplits
    n := n + (← expect "CRLF, combining, flag parity and ZWJ seams" contextual)
    n := n + (← expect "piece offsets, persistent snapshots, compaction and fallback" sharing)
    n := n + (← expect "exact byte and first failure" budget)
    n := n + (← expect "select, collapse, extend and word and line motion"
      (trace "abc de\nf" [.select 6 2,.move .cluster .forward,.move .cluster .backward true,
        .move .word .backward,.move .line .forward,.move .line .backward true,.selectAll,
        .deleteBackward,.deleteBackward,.deleteForward]))
    return n + (← expect "1000 inserts after 10000 lines" typing)

end Tests.Text.Rope
