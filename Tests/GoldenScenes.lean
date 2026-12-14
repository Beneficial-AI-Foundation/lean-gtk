import Tests.Kit.Suite
import Tests.Kit.Golden
import Tests.Scenes

/-!
# Golden scenes (task 1.11)

Plan.md §9 ("Golden images: PNG files compared byte for byte") and the Phase 1 exit
criterion (§7). For every scene registered in `Tests/Scenes.lean`:

* it renders, and `Png.encode` accepts it;
* the PNG equals `Tests/golden/<group>/<name>.png` byte for byte (`Tests.Kit.golden`; a missing
  golden fails unless `LGTK_GOLDEN_UPDATE=1`);
* the independent decoder `scripts/png-check.py` (Python `zlib`, no shared code) decodes the
  golden to exactly the straight pixels `Rgba.toStraight (s.get x y)` of the rendered surface
  (`Tests.Scenes.straightBytes`). Skipped with a notice when `python3` cannot be started.

Scene names are unique and usable as file names. Spot checks pin what the test card claims
to show (edge lines, clipped corner squares, ramp end points, partially transparent pixels),
so that a golden regenerated from a wrong drawing does not pass unnoticed.
-/

namespace Tests.GoldenScenes

open LeanGtk Tests.Kit Tests.Scenes

/-- A name is non-empty and made of lower-case letters, digits and `-` only. -/
def nameOk (n : String) : Bool :=
  !n.isEmpty && n.all fun c => c.isLower || c.isDigit || c == '-'

/-- Runs `scripts/png-check.py <png> --compare <raw>` on a temporary raw dump. Returns the
number of failures; `0` with a notice when `python3` cannot be started. -/
def pngCheck (png : System.FilePath) (raw : ByteArray) : IO Nat := do
  IO.FS.withTempFile fun h tmp => do
    h.write raw
    h.flush
    let out ← try
        some <$> IO.Process.output
          { cmd := "python3", args := #["-I", "scripts/png-check.py", png.toString,
              "--compare", tmp.toString] }
      catch e =>
        IO.eprintln s!"  note: png-check skipped for {png} (python3 not started: {e})"
        pure none
    match out with
    | none => return 0
    | some o =>
      if o.exitCode == 0 then return 0
      IO.eprintln s!"  FAIL png-check {png} (exit {o.exitCode}): {o.stdout.trimAscii} {o.stderr.trimAscii}"
      return 1

/-- Golden comparison and independent decoding of one scene. -/
def checkScene (sc : Scene) : IO Nat := do
  match sc.render () with
  | .error e =>
    IO.eprintln s!"  FAIL scene {sc.name}: render error: {e}"
    return 1
  | .ok s =>
    match Png.encode s with
    | .error e =>
      IO.eprintln s!"  FAIL scene {sc.name}: encode error: {e}"
      return 1
    | .ok png =>
      let bad ← golden sc.goldenPath png
      if bad != 0 then return bad
      pngCheck (goldenRoot / sc.goldenPath) (straightBytes s)

/-- Straight colour of pixel `(x, y)` as a tuple. -/
def px (s : Surface) (x y : Int) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let c := Rgba.toStraight (s.get x y)
  (c.r, c.g, c.b, c.a)

/-- Spot checks of the test card. -/
def testCardChecks : IO Nat := do
  match TestCard.render () with
  | .error e =>
    IO.eprintln s!"  FAIL test-card renders: {e}"
    return 1
  | .ok s =>
    let mut f := 0
    f := f + (← expect "test-card size" (s.w == 256 && s.h == 192))
    -- edge lines (side lines drawn last, so they own the corners)
    f := f + (← expect "top edge red" (px s 100 0 == (255, 0, 0, 255)))
    f := f + (← expect "bottom edge green" (px s 100 191 == (0, 255, 0, 255)))
    f := f + (← expect "left edge blue" ((List.range 192).all fun y => px s 0 y == (0, 0, 255, 255)))
    f := f + (← expect "right edge yellow"
      ((List.range 192).all fun y => px s 255 y == (255, 255, 0, 255)))
    f := f + (← expect "top edge whole" ((List.range 254).all fun x => px s (x + 1) 0 == (255, 0, 0, 255)))
    f := f + (← expect "bottom edge whole"
      ((List.range 254).all fun x => px s (x + 1) 191 == (0, 255, 0, 255)))
    -- corner squares clipped to 2 × 2 (one pixel inside the edge lines)
    f := f + (← expect "corner square inside" (px s 1 1 == (255, 128, 0, 255) &&
      px s 254 1 == (255, 128, 0, 255) && px s 1 190 == (255, 128, 0, 255) &&
      px s 254 190 == (255, 128, 0, 255)))
    f := f + (← expect "corner square ends" (px s 2 2 == (40, 40, 40, 255) &&
      px s 2 189 == (0, 0, 0, 0)))
    -- bars
    f := f + (← expect "bars" (px s 8 8 == (255, 0, 0, 255) && px s 37 39 == (255, 0, 0, 255) &&
      px s 38 20 == (0, 255, 0, 255) && px s 247 20 == (0, 0, 0, 255) &&
      px s 248 20 == (40, 40, 40, 255)))
    -- ramps: transparent at the left end, the colour at the right end, monotone in between
    f := f + (← expect "white ramp ends" (px s 8 50 == (40, 40, 40, 255) &&
      px s 247 50 == (255, 255, 255, 255)))
    f := f + (← expect "blue ramp ends" (px s 8 90 == (40, 40, 40, 255) &&
      px s 247 90 == (0, 0, 255, 255)))
    f := f + (← expect "white ramp monotone"
      ((List.range 239).all fun i => (px s (8 + i) 50).1 ≤ (px s (9 + i) 50).1))
    -- the transparent band
    f := f + (← expect "band transparent" (px s 4 150 == (0, 0, 0, 0) && px s 8 150 == (0, 0, 0, 0)))
    f := f + (← expect "band ramp alpha" ((List.range 240).all fun i =>
      (px s (8 + i) 150).2.2.2 == (255 * i / 239).toUInt8))
    f := f + (← expect "band ramp colour" (px s 100 150 == (255, 0, 0, (255 * 92 / 239).toUInt8)))
    f := f + (← expect "band overlap translucent" ((px s 100 180).2.2.2 > 128 &&
      (px s 100 180).2.2.2 < 255))
    -- checkerboard
    f := f + (← expect "checkerboard" (px s 8 100 == (200, 200, 200, 255) &&
      px s 16 100 == (90, 90, 90, 255) && px s 16 108 == (200, 200, 200, 255)))
    return f

/-- The golden-scene suite. -/
def suite : Suite where
  name := "golden scenes"
  run := do
    let mut f := 0
    f := f + (← expect "at least one scene" (!all.isEmpty))
    f := f + (← expect "scene names unique" (names.eraseDups.length == names.length))
    for n in names do
      f := f + (← expect s!"scene name {n.quote} is a file name" (nameOk n))
    f := f + (← expect "find? test-card" ((find? "test-card").isSome && (find? "nope").isNone))
    f := f + (← testCardChecks)
    for sc in all do
      f := f + (← checkScene sc)
    return f

end Tests.GoldenScenes
