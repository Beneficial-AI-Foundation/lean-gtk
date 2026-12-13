import Tests.Scenes

/-!
# `lgtk-snap` (task 1.11)

Renders a scene registered in `Tests/Scenes.lean` to a PNG file (Plan.md §9; the Phase 1
exit criterion of §7).

    lgtk-snap <scene> [OUT.png] [--raw OUT.rgba]
    lgtk-snap --list

`OUT.png` defaults to `<scene>.png` in the working directory. `--raw` also writes the straight
`R, G, B, A` bytes of every pixel (row-major), the input of
`python3 -I scripts/png-check.py OUT.png --compare OUT.rgba`.
Exit status: `0` success, `1` unknown scene, render, encoding or write error, `2` usage error.
-/

open LeanGtk Tests.Scenes

/-- The usage text. -/
def usage : String :=
  "usage: lgtk-snap <scene> [OUT.png] [--raw OUT.rgba]\n       lgtk-snap --list"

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

/-- Entry point. -/
def main (argv : List String) : IO UInt32 := do
  match argv with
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
