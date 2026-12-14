import LeanGtk.Text.Truncate
import Tests.Kit.Suite

/-! # Grapheme-safe truncation with a bundled font (Plan.md §4.4 T-9) -/

namespace Tests.Text.Truncation

open LeanGtk

private abbrev Fonts := Fallback Limits.default

private def text (l : TextLine Limits.default) : String :=
  String.join (l.clusters.map ShapedCluster.text)

private def cuts (f : Fonts) (cluster : String) : Bool := Id.run do
  let .ok r := shape f 20 (cluster ++ "abcd") | return false
  let .ok mark := shape f 20 "…" | return false
  let some head := r.clusters.head? | return false
  let w : Len := ⟨head.advance + mark.advance⟩
  let .ok a := r.truncate w | return false
  let .ok b := r.truncate (w - ⟨1⟩) .trailing | return false
  return a.width == w && text a == cluster ++ "…" && text b == "…" &&
    b.x + b.width == w - ⟨1⟩

private def extremes (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "abcd" | return false
  let .ok mark := shape f 20 "…" | return false
  let .ok z := shape f 20 "" | return false
  let .ok a := r.truncate ⟨r.advance⟩ | return false
  let .ok b := r.truncate ⟨mark.advance⟩ | return false
  let .ok c := z.truncate 0 | return false
  let .error e := r.truncate (Len.mk mark.advance - ⟨1⟩) | return false
  return text a == "abcd" && text b == "…" && text c == "" && e == Truncate.tooNarrow &&
    !(z.truncate (-1)).isOk

private def placed (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "x\nabcde" | return false
  let p := Paragraph.layout r
  let some second := p.lines[1]? | return false
  let .ok l := second.truncate r 40 .center | return false
  return text l == "ab…" && l.x == 2 && l.width == 36 &&
    l.start == 2 && l.baseline == second.baseline

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok mono := Face.parse .default bytes | return ← expect "parse monospace" false
  let f : Fonts := { primary := mono }
  let mut n := 0
  n := n + (← expect "exact cut and one subpixel short on combining and ZWJ graphemes"
    (cuts f "á" && cuts f "👩‍💻"))
  n := n + (← expect "unchanged, ellipsis-only, empty and explicit rejection" (extremes f))
  n := n + (← expect "preserve second-line baseline and center the suffix" (placed f))
  return n

/-- Shaped ellipsis, complete graphemes and truncation edge cases. -/
def suite : Suite := ⟨"text.truncation", run⟩

end Tests.Text.Truncation
