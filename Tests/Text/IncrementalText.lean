import LeanGtk.Text.Fast.Relayout
import Tests.Kit.Suite

/-! # Hard-line restart checks (Plan.md §4.12 P-3, §8.3 S5) -/

namespace Tests.Text.IncrementalText
open LeanGtk

private def style : ParagraphStyle := {width := some 160, lineHeight := 16}

private def snapshot (p : Paragraph .default) :=
  (p.size, p.metrics, p.lines.map fun l =>
    (l.start, l.x, l.baseline, l.advance, l.clusters.map ShapedCluster.text))

private def check (fonts : Fallback .default) (initial edited : String)
    (s s' : ParagraphStyle) (hit : Bool) (count : Option Nat) : Bool := Id.run do
  let .ok a := shape fonts 12 initial | return false
  let .ok b := shape fonts 12 edited | return false
  let (_, old) := TextRelayout.layout none a s
  let (p, next) := TextRelayout.layout old b s'
  unless snapshot p == snapshot (Paragraph.layout b s') do return false
  match next with
  | none => return !hit && s'.width.isNone
  | some c => return c.reused == hit && count.all (· == c.lineCount)

/-- Exercise reuse and invalidation, including the S5 editor's exact dimensions. -/
def suite : Suite where
  name := "text.incrementalText"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "parse mono" false
    let run := check {primary := font}
    let text := String.intercalate "\n" (List.replicate 10000 "a")
    let narrow := {style with width := some 12, alignment := .center}
    let mut n ← expect "S5 suffix" (run text (text.push 'x') style style true (some 9999))
    n := n + (← expect "wrapped prefix and trailing empty line"
      (run "a b c\r\ny" "a b c\r\n" narrow narrow true none))
    n := n + (← expect "changed shaped prefix" (run "a\nb" "x\nb" style style false none))
    n := n + (← expect "new separator" (run "a\nb" "a\nb\n" style style false (some 2)))
    n := n + (← expect "geometry change" (run "a\nb" "a\nb" style narrow false none))
    n := n + (← expect "natural width" (run "a\nb" "a\n" style {} false none))
    n := n + (← expect "empty" (run "a\nb" "" style style false (some 0)))
    return n

end Tests.Text.IncrementalText
