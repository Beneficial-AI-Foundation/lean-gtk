import LeanGtk.Text.Paragraph
import Tests.Kit.Suite

/-! # Paragraph probes in logical pixels (Plan.md §4.4 T-4, T-6, T-7) -/

namespace Tests.Text.Paragraph

open LeanGtk

private abbrev Fonts := Fallback Limits.default

private def text (l : TextLine Limits.default) : String :=
  String.join (l.clusters.map ShapedCluster.text)

-- JetBrains Mono has a 600-unit advance and 1000 units/em: at 20 px each cell is 12 px.
private def wraps (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "ab cd\n\ne" | return false
  let p := Paragraph.layout r { width := some 36, alignment := .center, lineHeight := 40 }
  let base := p.metrics.baseline
  return p.lines.map text == ["ab ", "cd\n", "\n", "e"] &&
    p.lines.map TextLine.start == [0,3,6,7] &&
    p.lines.map TextLine.width == [36,24,0,12] &&
    p.lines.map TextLine.x == [0,6,18,12] &&
    p.lines.map TextLine.baseline == [base,base+40,base+80,base+120] &&
    p.size == ⟨36,160⟩ && 0 < base && base < 40 &&
    r.minWidth == 36 && r.advance == 72 * 64 &&
    (p.lines.map TextLine.advance).sum == (r.glyphs.map ShapedGlyph.advance).sum

private def hardBreaks (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "a\r\nbc\n" | return false
  let p := Paragraph.layout r { alignment := .trailing }
  return p.lines.map text == ["a\r\n","bc\n",""] &&
    p.lines.map TextLine.start == [0,2,5] && p.lines.map TextLine.x == [12,0,24] &&
    p.size.w == 24 && p.contentWidth == 24 && p.size.h == (3 : Int) * p.metrics.height

private def narrowed (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "abc" | return false
  let p := Paragraph.layout r { width := some 10, alignment := .trailing }
  let q := Paragraph.layout r { width := some (-1) }
  return p.lines.map text == ["abc"] && p.lines.map TextLine.x == [0] &&
    p.contentWidth == 36 && p.size.w == 10 && q.size.w == 0 && q.contentWidth == 36

private def empty (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "" | return false
  let p := Paragraph.layout r
  return p.lines.map text == [""] && p.size.w == 0 && p.size.h == p.metrics.height &&
    0 < p.size.h && p.metrics.baseline ≤ p.size.h && r.advance == 0

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok mono := Face.parse .default bytes | return ← expect "parse monospace" false
  let f : Fonts := { primary := mono }
  let mut n := 0
  n := n + (← expect "soft wraps, empty interior line, aligned baselines and advance" (wraps f))
  n := n + (← expect "unbounded layout, CRLF and terminal empty line" (hardBreaks f))
  n := n + (← expect "unbreakable overflow and negative width" (narrowed f))
  n := n + (← expect "empty text has a baseline" (empty f))
  return n

/-- Wrapped and unwrapped line layout using pinned font metrics. -/
def suite : Suite := ⟨"text.paragraph", run⟩

end Tests.Text.Paragraph
