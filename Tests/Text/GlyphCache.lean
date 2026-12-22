import LeanGtk.Text.Fast.GlyphCache
import Tests.Kit.Suite

/-! # Glyph coverage reuse and eviction (Plan.md §4.3 R-9, §4.12 P-3, §8.4) -/

namespace Tests.Text.GlyphCache
open LeanGtk

private def same (a b : Mask) : Bool :=
  a.x0 == b.x0 && a.y0 == b.y0 && a.w == b.w && a.h == b.h && a.data == b.data

private def window : IRect := ⟨-8,-8,48,48⟩
private def glyph (x y : Rat) : OutlineGlyph :=
  ⟨Path.rect 0 0 4 4, .translate x y⟩

private def keys : Bool := Id.run do
  let g := glyph 0 0
  let c := LeanGtk.GlyphCache.empty 8 4096 32
  let (m, c) := c.get g window
  if m.data.size == 0 || (c.lookup g window).isNone then return false
  for other in [glyph 1 0, glyph 0 1, glyph (1/64) 0, glyph 0 (1/64),
      {g with placement := .scale 2 2}, {g with outline := Path.rect 0 0 3 4}] do
    if (c.lookup other window).isSome then return false
  let (sub, c) := c.get (glyph (1/2) 0) window
  let small : IRect := ⟨1,1,3,3⟩
  if (c.lookup g small).isSome then return false
  let (part, c) := c.get g small
  let (hit, c) := c.get g window
  return c.entries.length == 3 && same m hit && sub.get 0 0 != m.get 0 0 &&
    part.get 0 0 == 0 && part.get 1 1 == m.get 1 1 && same part (TextPaint.glyphMask g small)

private def limits : Bool := Id.run do
  let a := glyph 0 0
  let b := glyph 1 0
  let d := glyph 2 0
  let m := TextPaint.glyphMask a window
  let n := m.data.size
  if n == 0 then return false
  let c := LeanGtk.GlyphCache.empty 4 (2*n) 32
  let (_, c) := c.get a window
  let (_, c) := c.get b window
  let (_, c) := c.get a window
  let (_, c) := c.get d window
  if (c.lookup a window).isSome || (c.lookup b window).isNone || (c.lookup d window).isNone then
    return false
  let big := {a with placement := Aff.scale 4 4}
  let (out, c) := c.get big window
  let (_, off) := (LeanGtk.GlyphCache.empty 0 n 32).get a window
  let (uncached, tiny) := (LeanGtk.GlyphCache.empty 1 n (a.outline.cmds.size-1)).get a window
  let (_, blank) := (LeanGtk.GlyphCache.empty 1 0 32).get a .empty
  let (_, blank) := blank.get b .empty
  return out.data.size > 2*n && same out (TextPaint.glyphMask big window) &&
    (c.lookup b window).isSome && (c.lookup d window).isSome && (c.lookup big window).isNone &&
    off.entries.isEmpty && tiny.entries.isEmpty && same uncached m &&
    blank.entries.length == 1 && (blank.lookup a .empty).isNone && (blank.lookup b .empty).isSome

private def bundled (face : Face .default) : Bool := Id.run do
  let .ok run := shape {primary := face} 24 "Ag" | return false
  let .ok t := run.paint (.solid (.ofRgb 50 80 90)) ⟨0.5,28⟩ | return false
  let mut c := LeanGtk.GlyphCache.empty 4 4096 4096
  for g in t.glyphs do
    let (m, next) := c.get g window
    let some warm := next.lookup g window | return false
    let (again, next) := next.get g window
    unless m.data.size > 0 && same warm again && same warm (TextPaint.glyphMask g window) do
      return false
    c := next
  return t.glyphs.size == 2 && c.entries.length == 2

/-- Exercise exact keys, retention budgets, zero area and real glyph coverage. -/
def suite : Suite where
  name := "text.glyphCache"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "parse JetBrains Mono" false
    let mut n ← expect "outline, size, position, fractional phase and clip" keys
    n := n + (← expect "byte eviction, command cap, zero slots and empty masks" limits)
    n := n + (← expect "bundled glyph hit matches fresh coverage bytes" (bundled face))
    return n

end Tests.Text.GlyphCache
