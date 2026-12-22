import LeanGtk.Text.Break
import Tests.Kit.Suite

/-! # Unicode line breaking examples (Plan.md §4.4 T-4, §9) -/

namespace Tests.Text.LineBreak

open LeanGtk.LineBreak

private def lines (limit : Nat) (s : String) (measure : String → Nat := fun _ => 1) :
    List String :=
  (breakLines limit (measureText measure s)).map fun l => String.join (l.flatten.map Cluster.text)

/-- Exercise mandatory separators, soft cuts, overlong words and intact clusters. -/
def suite : Suite where
  name := "text.lineBreak"
  run := do
    let mut n := 0
    n := n + (← expect "empty paragraph and all-zero advances"
      (lines 0 "" == [] && lines 0 "a b c" (fun _ => 0) == ["a b c"]))
    n := n + (← expect "longest fitting prefix, equality allowed"
      (lines 4 "a b c" == ["a b ", "c"] && lines 3 "a b c" == ["a ", "b c"]))
    n := n + (← expect "retain and measure all trailing spaces"
      (lines 3 "a  b  " == ["a  ", "b  "] && lines 2 "a  b" == ["a  ", "b"]))
    n := n + (← expect "hard breaks, CRLF cluster and consecutive empty paragraphs"
      (lines 50 "a\r\n\nb\rc\u0085d\u2028e\u2029" ==
        ["a\r\n", "\n", "b\r", "c\u0085", "d\u2028", "e\u2029"]))
    n := n + (← expect "hyphen versus nonbreaking hyphen and nonbreaking space"
      (lines 2 "a-b" == ["a-", "b"] && lines 2 "a‑b" == ["a‑b"] &&
        lines 1 "a\u00a0b" == ["a\u00a0b"]))
    n := n + (← expect "ideographic opportunities, combining mark and closing punctuation"
      (lines 1 "漢字。" == ["漢", "字。"] && lines 1 "a\u0301漢" == ["a\u0301","漢"]))
    n := n + (← expect "no emergency cut inside a long word, even at zero width"
      (lines 0 "long word" == ["long ", "word"]))
    n := n + (← expect "variable advances and exact line width"
      (lines 5 "i W i" (fun g => if g == "W" then 3 else 1) == ["i ", "W i"]))
    return n

end Tests.Text.LineBreak
