import LeanGtk.Text.Fast.Reshape
import Tests.Kit.Suite

/-! # Simple shaping across hard lines (Plan.md §4.12 P-3, §8.3 S5) -/

namespace Tests.Text.IncrementalShape
open LeanGtk

private def snapshot (r : ShapedRun .default) :=
  r.clusters.map fun c => c.glyphs.map fun g =>
    (g.char, g.faceIndex, g.gid, g.missing, g.visible, g.kern, g.advance)

private def edit (fonts : Fallback .default) (a b : String) (size : Len)
    (reuse : Bool) (count : Option Nat) : Bool := Id.run do
  let .ok (_,old) := TextReshape.get fonts none 12 a | return false
  let .ok (actual,next) := TextReshape.get fonts old size b | return false
  let .ok fresh := shape fonts size b | return false
  return next.any (·.reused) == reuse && next.map TextReshape.Cache.count == count &&
    snapshot actual == snapshot fresh

private def errors (bytes : ByteArray) : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 3}
  let .ok font := Face.parse lim bytes | return false
  let fonts : Fallback lim := {primary := font}
  let .ok (_,old) := TextReshape.get fonts none 12 "a\nx" | return false
  let .error (.limitExceeded .paragraphBytes 4 3) := TextReshape.get fonts old 0 "a\né"
    | return false
  let .error (.invalidArgument _) := TextReshape.get fonts old 0 "a\n" | return false
  return true

/-- Check reuse, contextual changes and error order against fresh shaping. -/
def suite : Suite where
  name := "text.incrementalShape"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok mono := Face.parse .default bytes | return ← expect "parse mono" false
    let .ok inter := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "parse Inter" false
    let text := String.intercalate "\n" (List.replicate 10000 "a")
    let mut n ← expect "S5 append after 9999 separators"
      (edit {primary := mono} text (text.push 'x') 12 true (some 19997))
    let check := edit ⟨inter,#[mono]⟩
    n := n + (← expect "kerning and combining mark"
      (check "AV\r\ne" "AV\r\ne\u0301AV" 12 true (some 2)))
    n := n + (← expect "CR becomes CRLF" (check "AV\r" "AV\r\n" 12 true (some 2)))
    n := n + (← expect "line separator" (check "A\u2028x" "A\u2028" 12 true (some 1)))
    n := n + (← expect "new prefix" (check "a\nb" "b\nb" 12 false (some 1)))
    n := n + (← expect "font size" (check "a\nb" "a\nb" 14 false (some 1)))
    n := n + (← expect "removed break" (check "A\nV" "AV" 12 false none))
    n := n + (← expect "empty" (check "A\nV" "" 12 false none))
    n := n + (← expect "error precedence" (errors bytes))
    return n

end Tests.Text.IncrementalShape
