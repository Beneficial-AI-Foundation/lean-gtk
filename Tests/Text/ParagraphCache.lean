import LeanGtk.Text.Fast.ParagraphCache
import LeanGtk.Text.Render
import Tests.Kit.Suite

/-! # Paragraph cache probes with bundled fonts (Plan.md §4 P-3, §8.4) -/

namespace Tests.Text.ParagraphCache
open LeanGtk

private abbrev Fonts := Fallback .default
private abbrev Para := Paragraph .default
private def text := "ab cd\n"
private def narrow : ParagraphStyle := {width := some 36, alignment := .center, lineHeight := 36}
private def wide : ParagraphStyle := {narrow with width := some 84}

private def pixels (p : Para) : Option ByteArray := do
  let t ← (p.paint (.solid (.ofRgb 14 27 96))).toOption
  let s ← (Surface.new .default 40 78).toOption
  let out := t.render (.ofRect s.bounds) s
  guard (out.bytes != s.bytes)
  return out.bytes

private def wrapping (fonts : Fonts) : Bool := Id.run do
  let c := LeanGtk.ParagraphCache.empty fonts 5 16
  let (.ok a, c) := c.get 20 text narrow | return false
  if (c.lookup 20 text wide).isSome || (c.lookup 20.5 text narrow).isSome ||
      (c.lookup 20 "ab ce\n" narrow).isSome ||
      (c.lookup 20 text {narrow with alignment := .trailing}).isSome ||
      (c.lookup 20 text {narrow with lineHeight := 40}).isSome then return false
  let (.ok b, c) := c.get 20 text wide | return false
  let (.ok d, c) := c.get 20 text {narrow with alignment := .trailing} | return false
  let (.ok e, c) := c.get 20 text {narrow with lineHeight := 40} | return false
  let (.ok warm, c) := c.get 20 text narrow | return false
  let .ok fresh := shape fonts 20 text | return false
  let some bytes := pixels (Paragraph.layout fresh narrow) | return false
  return a.lines.map TextLine.start == [0,3,6] && a.lines.map TextLine.x == [0,6,18] &&
    b.lines.map TextLine.start == [0,6] && d.lines.map TextLine.x == [0,12,36] &&
    e.size.h == 120 && c.entries.length == 4 && pixels warm == some bytes

private def invalidation (fonts next : Fonts) : Bool := Id.run do
  let c := LeanGtk.ParagraphCache.empty fonts 4 16
  let (.ok mono, c) := c.get 20 text narrow | return false
  let (.ok _, c) := c.get 20 text wide | return false
  let (.ok _, c) := c.get 20 "AV" narrow | return false
  let c := c.invalidate fun _ _ style => style == wide
  if (c.lookup 20 text wide).isSome || (c.lookup 20 text narrow).isNone then return false
  let c := c.invalidate fun _ source _ => source == text
  if (c.lookup 20 text narrow).isSome || (c.lookup 20 "AV" narrow).isNone then return false
  let cold := c.reset next
  if (cold.lookup 20 "AV" narrow).isSome then return false
  let (.ok inter, _) := cold.get 20 text narrow | return false
  return mono.run.advance != inter.run.advance

private def retention (fonts : Fonts) : Bool := Id.run do
  let c := LeanGtk.ParagraphCache.empty fonts 2 1
  let (.ok unlimited, c) := c.get 20 "x" {} | return false
  let (.ok zero, c) := c.get 20 "x" {width := some 0} | return false
  let (.ok _, c) := c.get 20 "é" {} | return false
  let (.error (.invalidArgument _), c) := c.get 0 "y" {} | return false
  if (c.lookup 20 "é" {}).isSome || (c.lookup 20 "x" {}).isNone then return false
  let (.ok blank, c) := c.get 20 "" {} | return false
  let (.ok _, off) := (LeanGtk.ParagraphCache.empty fonts 0 8).get 20 text {} | return false
  return unlimited.size.w == 12 && zero.size.w == 0 && blank.lines.length == 1 &&
    c.entries.length == 2 && (c.lookup 20 "x" {}).isNone &&
    (c.lookup 20 "x" {width := some 0}).isSome && off.entries.isEmpty

/-- Exact styles, glyph reuse, invalidation, admission and rendered byte equality. -/
def suite : Suite where
  name := "text.paragraphCache"
  run := do
    let .ok mono := Face.parse .default (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf")
      | return ← expect "parse JetBrains Mono" false
    let .ok inter := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "parse Inter" false
    let fonts : Fonts := ⟨mono, #[inter]⟩
    let mut n ← expect "width, alignment, height, trailing newline and paint bytes" (wrapping fonts)
    n := n + (← expect "style, text and font invalidation" (invalidation fonts ⟨inter, #[mono]⟩))
    n := n + (← expect "unbounded vs zero width, error, eviction and bypass" (retention fonts))
    return n

end Tests.Text.ParagraphCache
