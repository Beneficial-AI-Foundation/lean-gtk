import LeanGtk.Text.Fast.Insert
import Tests.Kit.Suite

/-! # End insertion, changing boundaries and rejection (Plan.md §4.4 T-3, §8.4 S5) -/

namespace Tests.Text.AppendEdit
open LeanGtk

private def same {lim : Limits} (b : TextBuffer lim) (edit : Edit) : Bool :=
  match b.apply edit, b.applyFast edit with
  | .ok expected, .ok actual =>
    expected.text == actual.text && expected.clusters == actual.clusters &&
      expected.caret == actual.caret && expected.anchor == actual.anchor
  | _, _ => false

private def joined (left right : String) (count : Nat) : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default left | return false
  let .ok next := b.applyFast (.insert right) | return false
  return same b (.insert right) && next.text == left ++ right &&
    next.anchor == count && next.caret == count && next.length == count

private def limits : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 3}
  let .ok b := TextBuffer.ofString lim "a" | return false
  let .ok full := b.applyFast (.insert "é") | return false
  let .error (.limitExceeded .paragraphBytes 7 3) := full.applyFast (.insert "😀") | return false
  let .error (.limitExceeded .paragraphBytes 7 3) := full.apply (.insert "😀") | return false
  return full.caret == 2 && same full (.insert "")

private def fallback : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "ab👩‍💻d" | return false
  return same (b.select 1 1) (.insert "x") && same (b.select 1 4) (.insert "y") &&
    same (b.select 4 1) (.insert "z") && same b .deleteBackward && same b .selectAll

/-- Include S5's initial 10,000 lines as well as non-ASCII splice boundaries. -/
def suite : Suite where
  name := "text.appendEdit"
  run := do
    let a ← expect "combining marks, emoji, flags, CRLF and empty strings"
      (joined "e" "\u0301" 1 && joined "👩" "‍💻" 1 && joined "🇨" "🇦" 1 &&
        joined "\r" "\n" 1 && joined "" "" 0 && joined "" "ab" 2)
    let b ← expect "exact byte limit and rejected multibyte input" limits
    let c ← expect "interior caret, both selection directions and other commands" fallback
    let d ← expect "S5 end insertion" (joined (String.intercalate "\n"
      (List.replicate 10000 "a")) "x" 20000)
    return a+b+c+d

end Tests.Text.AppendEdit
