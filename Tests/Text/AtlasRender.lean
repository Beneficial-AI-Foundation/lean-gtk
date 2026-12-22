import LeanGtk.Text.Fast.AtlasRender
import Tests.Kit.Suite

/-! # Coherent packed run rendering (Plan.md §4.3 R-9, §4.12 P-1/P-3) -/

namespace Tests.Text.AtlasRender
open LeanGtk

private def glyph (x : Rat) : OutlineGlyph :=
  ⟨Path.rect 0 0 4 4, .translate x (3/4)⟩

private def run : TextPaint :=
  ⟨#[glyph (1/2), glyph (3/2), glyph (1/2)], .solid (.ofStraight ⟨20,120,240,128⟩)⟩

private def reuse : Bool := Id.run do
  let .ok s := Surface.new .default 8 6 | return false
  let full := GRegion.ofRect s.bounds
  let (out, c) := (AtlasCache.empty 16 8 4 32).render run full s
  if out.bytes != (LeanGtk.render run.displayList full s).bytes ||
      c.entries.size != 2 || c.page.count != 2 then return false
  if (c.lookup (glyph (1/2)) s.bounds).isNone || (c.lookup (glyph (1/4)) s.bounds).isSome ||
      (c.lookup (glyph (1/2)) ⟨1,0,8,6⟩).isSome then return false
  let holes : IRegion := ⟨[⟨0,0,2,6⟩, ⟨4,0,8,6⟩]⟩
  let other := { run with paint := Paint.solid (.ofRgb 255 0 0) }
  let (warm, next) := c.render other holes out
  return next.entries.size == 2 && warm.bytes == (LeanGtk.render other.displayList holes out).bytes &&
    warm.get 3 2 == out.get 3 2 && warm.get 1 2 != out.get 1 2

private def bypass : Bool := Id.run do
  let .ok s := Surface.new .default 8 6 | return false
  let clip := GRegion.ofRect s.bounds
  let expected := (LeanGtk.render run.displayList clip s).bytes
  let (tiny, a) := (AtlasCache.empty 1 1 4 32).render run clip s
  let (full, b) := (AtlasCache.empty 16 8 1 32).render run clip s
  let (limited, c) := (AtlasCache.empty 16 8 4 0).render run clip s
  return tiny.bytes == expected && full.bytes == expected && limited.bytes == expected &&
    a.entries.isEmpty && b.entries.size == 1 && c.entries.isEmpty

private def emptyRun : Bool := Id.run do
  let some s := Surface.ofBytes? 2 1 ⟨#[255, 1, 2, 0, 80, 2, 0, 0]⟩ | return false
  let clip := GRegion.ofRect (⟨0,0,1,1⟩ : IRect)
  let t := { run with glyphs := #[] }
  let (out, c) := (AtlasCache.empty 0 0 0 0).render t clip s
  return c.entries.isEmpty && out.bytes == (LeanGtk.render t.displayList clip s).bytes &&
    out.bytes != s.bytes

/-- Compare complete destination bytes on hit, miss and bypass paths. -/
def suite : Suite where
  name := "text.atlasRender"
  run := do
    let mut n ← expect "overlap, exact key, new paint and clip holes" reuse
    n := n + (← expect "page, slot and command budgets" bypass)
    return n + (← expect "empty run canonicalizes only clipped bytes" emptyRun)

end Tests.Text.AtlasRender
