import Tests.Scenes
import Tests.Kit.Gen
import LeanGtk.Graphics.Fill

/-!
# `lgtk-snap` (task 1.11)

Renders a scene registered in `Tests/Scenes.lean` to a PNG file (Plan.md §9; the Phase 1
exit criterion of §7).

    lgtk-snap <scene> [OUT.png] [--raw OUT.rgba]
    lgtk-snap --list
    lgtk-snap --random-paths SEED OUT.bin

The last mode writes 1,000 deterministic reference masks for the Cairo comparison
(Plan.md §7 phase 2, §9). Each record is 24 unsigned coordinate bytes followed by
a 32 × 32 row-major A8 mask. The record index selects the path family and fill rule.

`OUT.png` defaults to `<scene>.png` in the working directory. `--raw` also writes the straight
`R, G, B, A` bytes of every pixel (row-major), the input of
`python3 -I scripts/png-check.py OUT.png --compare OUT.rgba`.
Exit status: `0` success, `1` unknown scene, render, encoding or write error, `2` usage error.
-/

open LeanGtk Tests.Scenes

/-- The usage text. -/
def usage : String :=
  "usage: lgtk-snap <scene> [OUT.png] [--raw OUT.rgba]\n       lgtk-snap --list\n       lgtk-snap --random-paths SEED OUT.bin"

/-- Parsed command line: scene, PNG path, raw path. -/
structure Args where
  /-- Scene name. -/
  scene : String
  /-- PNG output path, if given. -/
  out? : Option String := none
  /-- Raw output path, if given. -/
  raw? : Option String := none

/-- Parses `<scene> [OUT.png] [--raw OUT.rgba]` (the options may come in any order). -/
def parseArgs : List String → Option String → Option String → Option String → Option Args
  | [], some sc, out?, raw? => some { scene := sc, out?, raw? }
  | [], none, _, _ => none
  | "--raw" :: p :: rest, sc, out?, none => parseArgs rest sc out? (some p)
  | "--raw" :: _, _, _, _ => none
  | a :: rest, sc, out?, raw? =>
    if a.startsWith "-" then none
    else match sc, out? with
      | none, _ => parseArgs rest (some a) out? raw?
      | some _, none => parseArgs rest sc (some a) raw?
      | some _, some _ => none

-- Each byte maps exactly to the 1/256 pixel grid, including coordinates outside
-- the viewport. Twelve random points generate one or two self-intersecting contours.
private def randomMask (i : Nat) (coords : ByteArray) : ByteArray := Id.run do
  let coord := fun j => (Buf.rd coords j).toNat * (5 : Rat) / 32 - 4
  let pt := fun j => Pt.mk (coord (2*j)) (coord (2*j+1))
  let mut path := Path.empty
  for j in [0, 6] do
    if j == 0 || i % 4 ≥ 2 then
      path := path.moveTo (pt j)
    else
      path := path.lineTo (pt j)
    if i % 8 ≥ 4 then
      path := path.cubicTo (pt (j+1)) (pt (j+2)) (pt (j+3))
    else
      for k in [1:4] do path := path.lineTo (pt (j+k))
    path := (path.lineTo (pt (j+4))).lineTo (pt (j+5))
    if j == 6 || i % 4 ≥ 2 then path := path.close
  let clip : IRect := ⟨0,0,32,32⟩
  let rule := if i % 2 == 0 then FillRule.nonzero else FillRule.evenOdd
  let mask := Raster.fill (Raster.flattenPath {} clip Aff.id path) rule clip
  return Buf.buildRows 32 32 fun y x => mask.get x y

private def writeRandomPaths (seed : UInt64) (out : String) : IO Unit := do
  IO.FS.withFile out .write fun file => do
    let mut rng := Tests.Kit.Rng.mk seed
    for i in [:1000] do
      let (r, next) := rng.split
      rng := next
      let coords := ByteArray.mk ((r.take 24).map UInt64.toUInt8).toArray
      file.write coords
      file.write (randomMask i coords)

/-- Entry point. -/
def main (argv : List String) : IO UInt32 := do
  match argv with
  | ["--random-paths", seed, out] =>
    let some n := seed.toNat? | IO.eprintln usage; return 2
    if n ≥ 2^64 then IO.eprintln usage; return 2
    try
      writeRandomPaths n.toUInt64 out
      IO.println s!"lgtk-snap: 1000 random paths, seed={n} -> {out}"
      return 0
    catch e =>
      IO.eprintln s!"lgtk-snap: {e}"
      return 1
  | ["--list"] =>
    for sc in all do IO.println s!"{sc.name}\t{sc.summary}"
    return 0
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | _ =>
  let some a := parseArgs argv none none none
    | IO.eprintln usage; return 2
  let some sc := find? a.scene
    | IO.eprintln s!"lgtk-snap: unknown scene {a.scene.quote} (known: {", ".intercalate names})"
      return 1
  let s ← match sc.render () with
    | .ok s => pure s
    | .error e => IO.eprintln s!"lgtk-snap: {sc.name}: render error: {e}"; return 1
  let png ← match Png.encode s with
    | .ok b => pure b
    | .error e => IO.eprintln s!"lgtk-snap: {sc.name}: encode error: {e}"; return 1
  let out := a.out?.getD s!"{sc.name}.png"
  try
    IO.FS.writeBinFile out png
    if let some r := a.raw? then IO.FS.writeBinFile r (straightBytes s)
  catch e =>
    IO.eprintln s!"lgtk-snap: {e}"
    return 1
  IO.println s!"lgtk-snap: {sc.name} {s.w}x{s.h} -> {out} ({png.size} bytes)"
  return 0
