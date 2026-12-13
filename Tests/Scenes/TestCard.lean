import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.Composite
import Tests.Scenes.Scene

/-!
# The test card (task 1.11)

A 256 × 192 scene drawn with the Phase 1 primitives only (`Surface.fillRect`, `Surface.set`,
`over₈`), deterministic, whose golden is `Tests/golden/scenes/test-card.png` (Plan.md §9; the
Phase 1 exit criterion of §7). Top to bottom:

* an opaque dark background over rows 0 … 143; rows 144 … 191 stay transparent;
* 4 × 4 squares centred on the four corners, mostly outside the surface (clipping);
* eight solid colour bars (rows 8 … 39);
* four horizontal alpha ramps (white, red, green, blue; alpha `255·i/239` in column `8 + i`)
  composited with `over₈` over the background (rows 48 … 95);
* a checkerboard of 8-pixel cells (rows 100 … 139) with a translucent rectangle over it;
* on the transparent band: two alpha ramps and two overlapping translucent rectangles, so the
  PNG holds partially transparent pixels and exercises un-premultiplication;
* last, 1-pixel lines on all four edges of the surface (top red, bottom green, left blue,
  right yellow; the side lines are drawn after the top and bottom ones).
-/

namespace Tests.Scenes.TestCard

open LeanGtk Tests.Scenes

/-- Width of the test card. -/
def width : Nat := 256

/-- Height of the test card. -/
def height : Nat := 192

/-- A colour from straight channels and alpha (premultiplied by `Rgba.ofStraight`). -/
def rgba (r g b a : UInt8) : Rgba := Rgba.ofStraight ⟨r, g, b, a⟩

/-- Composites `c` over pixel `(x, y)` with `over₈`. -/
def blend (s : Surface) (x y : Nat) (c : Rgba) : Surface :=
  let d := s.get x y
  s.set x y (over₈ c d)

/-- Composites `c` over every pixel of `[x0, x1) × [y0, y1)`. -/
def blendRect (s : Surface) (x0 y0 x1 y1 : Nat) (c : Rgba) : Surface := Id.run do
  let mut s := s
  for y in [y0:y1] do
    for x in [x0:x1] do
      s := blend s x y c
  return s

/-- A horizontal alpha ramp of the straight colour `(r, g, b)` over `[x0, x1) × [y0, y1)`:
column `x0 + i` has alpha `⌊255 · i / (x1 - x0 - 1)⌋` (`0` at the left, `255` at the right). -/
def hramp (s : Surface) (x0 y0 x1 y1 : Nat) (r g b : UInt8) : Surface := Id.run do
  let n := x1 - x0
  let mut s := s
  for y in [y0:y1] do
    for i in [0:n] do
      let a := if n ≤ 1 then 255 else 255 * i / (n - 1)
      s := blend s (x0 + i) y (rgba r g b a.toUInt8)
  return s

/-- A checkerboard of `cell`-pixel squares over `[x0, x1) × [y0, y1)`, colour `c0` where
`(x - x0) / cell + (y - y0) / cell` is even and `c1` elsewhere. -/
def checker (s : Surface) (x0 y0 x1 y1 cell : Nat) (c0 c1 : Rgba) : Surface := Id.run do
  let mut s := s
  for y in [y0:y1] do
    for x in [x0:x1] do
      let even := ((x - x0) / cell + (y - y0) / cell) % 2 == 0
      s := s.set x y (if even then c0 else c1)
  return s

/-- The solid colours of the bars, left to right. -/
def bars : List Rgba := [
  Rgba.ofRgb 255 0 0, Rgba.ofRgb 0 255 0, Rgba.ofRgb 0 0 255, Rgba.ofRgb 0 255 255,
  Rgba.ofRgb 255 0 255, Rgba.ofRgb 255 255 0, Rgba.ofRgb 255 255 255, Rgba.ofRgb 0 0 0]

/-- Draws the test card on a transparent `width × height` surface. -/
def draw (s : Surface) : Surface := Id.run do
  let mut s := s
  -- background (the lower band stays transparent)
  s := s.fillRect ⟨0, 0, 256, 144⟩ (Rgba.ofRgb 40 40 40)
  -- corner squares, three quarters outside the surface
  let orange := Rgba.ofRgb 255 128 0
  s := s.fillRect ⟨-2, -2, 2, 2⟩ orange
  s := s.fillRect ⟨254, -2, 258, 2⟩ orange
  s := s.fillRect ⟨-2, 190, 2, 194⟩ orange
  s := s.fillRect ⟨254, 190, 258, 194⟩ orange
  -- colour bars
  let mut x : Int := 8
  for c in bars do
    s := s.fillRect ⟨x, 8, x + 30, 40⟩ c
    x := x + 30
  -- alpha ramps over the background
  s := hramp s 8 48 248 60 255 255 255
  s := hramp s 8 60 248 72 255 0 0
  s := hramp s 8 72 248 84 0 255 0
  s := hramp s 8 84 248 96 0 0 255
  -- checkerboard with a translucent rectangle over it
  s := checker s 8 100 248 140 8 (Rgba.ofRgb 200 200 200) (Rgba.ofRgb 90 90 90)
  s := blendRect s 44 108 212 132 (rgba 0 128 255 128)
  -- the transparent band: ramps and overlapping translucent rectangles over nothing
  s := hramp s 8 148 248 158 255 0 0
  s := hramp s 8 158 248 168 200 100 50
  s := blendRect s 8 172 136 184 (rgba 0 255 0 64)
  s := blendRect s 72 176 200 188 (rgba 0 0 255 128)
  -- 1-pixel lines on the four edges
  s := s.fillRect ⟨0, 0, 256, 1⟩ (Rgba.ofRgb 255 0 0)
  s := s.fillRect ⟨0, 191, 256, 192⟩ (Rgba.ofRgb 0 255 0)
  s := s.fillRect ⟨0, 0, 1, 192⟩ (Rgba.ofRgb 0 0 255)
  s := s.fillRect ⟨255, 0, 256, 192⟩ (Rgba.ofRgb 255 255 0)
  return s

/-- Renders the test card. -/
def render (_ : Unit) : Result Surface := do
  let s ← Surface.new Limits.default width height
  return draw s

/-- The test-card scene. -/
def scene : Scene where
  name := "test-card"
  summary := "rectangles, alpha ramps, a checkerboard, translucency and the surface edges"
  render := render

end Tests.Scenes.TestCard
