import LeanGtk.Text.Fast.ShapeCache
import LeanGtk.Text.Render
import Tests.Kit.Suite

/-! # Cold and retained shaping with bundled faces (Plan.md §4 P-3, §8.4) -/

namespace Tests.Text.ShapeCache
open LeanGtk

private abbrev Fonts := Fallback .default

private def pixels (run : ShapedRun .default) : Option ByteArray := do
  let p ← (run.paint (.solid (.ofRgb 20 40 80)) ⟨1,1⟩).toOption
  let s ← (Surface.new .default 72 30).toOption
  let image := p.render (.ofRect s.bounds) s
  guard (image.bytes != s.bytes)
  return image.bytes

private def hit (fonts : Fonts) : Bool := Id.run do
  let text := "AVe\u0301"
  let c := LeanGtk.ShapeCache.empty fonts 3 8
  let (.ok _, c) := c.get 16 text | return false
  if (c.lookup 16 text).isNone || (c.lookup 16.5 text).isSome ||
      (c.lookup 16 "AVé").isSome then return false
  let (.ok warm, c) := c.get 16 text | return false
  let .ok fresh := shape fonts 16 text | return false
  let some bytes := pixels fresh | return false
  return c.entries.length == 1 && pixels warm == some bytes

private def eviction (fonts : Fonts) : Bool := Id.run do
  let c := LeanGtk.ShapeCache.empty fonts 3 2
  let (.ok _, c) := c.get 12 "A" | return false
  let (.ok _, c) := c.get 12 "é" | return false
  let (.ok _, c) := c.get 14 "é" | return false
  let (.ok _, c) := c.get 12 "A" | return false
  let (.ok _, c) := c.get 12 "" | return false
  if c.entries.length != 3 || (c.lookup 12 "A").isSome ||
      (c.lookup 12 "é").isNone || (c.lookup 14 "é").isNone then return false
  let c := c.invalidate "é"
  return (c.lookup 12 "é").isNone && (c.lookup 14 "é").isNone &&
    (c.lookup 12 "").isSome && c.entries.length == 1

private def bypass (fonts : Fonts) : Bool := Id.run do
  let c := LeanGtk.ShapeCache.empty fonts 1 1
  let (.ok _, c) := c.get 12 "A" | return false
  let (.ok _, c) := c.get 12 "é" | return false
  let (.error (.invalidArgument _), c) := c.get 0 "B" | return false
  let (.ok _, off) := (LeanGtk.ShapeCache.empty fonts 0 8).get 12 "A" | return false
  return (c.lookup 12 "A").isSome && (c.lookup 12 "é").isNone &&
    (c.lookup 0 "B").isNone && off.entries.isEmpty

private def replaceFonts (fonts next : Fonts) : Bool := Id.run do
  let c := LeanGtk.ShapeCache.empty fonts 2 8
  let (.ok first, c) := c.get 16 "AV" | return false
  let cold := c.reset next
  if (cold.lookup 16 "AV").isSome then return false
  let (.ok second, c) := cold.get 16 "AV" | return false
  return first.advance != second.advance && (c.lookup 16 "AV").isSome

/-- Check rendered bytes, key identity, bounded insertion, invalidation and bypass. -/
def suite : Suite where
  name := "text.shapeCache"
  run := do
    let .ok inter := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "parse Inter" false
    let .ok mono := Face.parse .default (← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf")
      | return ← expect "parse JetBrains Mono" false
    let fonts : Fonts := ⟨inter, #[mono]⟩
    let mut n ← expect "exact size and text keys, warm and cold pixels" (hit fonts)
    n := n + (← expect "FIFO eviction and invalidate all sizes" (eviction fonts))
    n := n + (← expect "UTF-8 budget, invalid size and disabled cache" (bypass fonts))
    n := n + (← expect "fallback order reset" (replaceFonts fonts ⟨mono, #[inter]⟩))
    return n

end Tests.Text.ShapeCache
