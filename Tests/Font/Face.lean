import LeanGtk.Text.Font.Face
import Tests.Kit.Suite

/-! # Pinned TrueType faces (Plan.md §4.4 T-5, §9, §10)

Read the unmodified files from disk. Counts, weights, units and the advance of A
are independent values from the pinned maxp, OS/2, head and hmtx records.
-/

namespace Tests.Font.Face

open LeanGtk

private def cases : List (String × Nat × Nat × Nat) := [
  ("Inter-Regular", 2937, 400, 1413),
  ("Inter-Medium", 2937, 500, 1452),
  ("Inter-SemiBold", 2937, 600, 1490),
  ("Inter-Bold", 2937, 700, 1529),
  ("Inter-Italic", 2901, 400, 1413),
  ("JetBrainsMono-Regular", 1743, 400, 600)]

private def check (file : ByteArray) (count weight advance : Nat) (mono : Bool) :
    Result Unit := do
  let f ← LeanGtk.Face.parse .default file
  if f.numGlyphs != count || f.unitsPerEm != (if mono then 1000 else 2048) ||
      (f.tables.metrics.os2.map (·.weightClass)) != some weight then
    throw (.invalidArgument "font metadata")
  let some a := f.glyphOfUnicode 65 | throw (.notFound "A")
  let some v := f.glyphOfUnicode 86 | throw (.notFound "V")
  if f.advanceOfGlyph a != some advance || f.line.ascender ≤ 0 || f.line.descender ≥ 0 then
    throw (.invalidArgument "line or advance metrics")
  let pair ← f.kern a v
  if (if mono then pair != 0 else pair ≥ 0) then
    throw (.invalidArgument s!"unexpected AV adjustment {pair}")
  for cp in [32,65,233,0x3B1] do
    let some gid := f.glyphOfUnicode cp | throw (.notFound s!"code point {cp}")
    let o ← f.outline gid
    if o.path.cmds.isEmpty != (cp == 32) then throw (.invalidArgument s!"outline for {cp}")
  if (f.outline count).isOk || (f.kern a count).isOk || (f.advanceOfGlyph count).isSome then
    throw (.invalidArgument "out of bounds glyph accepted")
  let strict := { Limits.default with fontBytes := file.size - 1 }
  match LeanGtk.Face.parse strict file with
  | .error (.limitExceeded .fontBytes ..) => return ()
  | _ => throw (.invalidArgument "font limit ignored")

private def run : IO Nat := do
  let mut n := 0
  for (name, count, weight, advance) in cases do
    let bytes ← IO.FS.readBinFile s!"assets/fonts/{name}.ttf"
    match check bytes count weight advance (name.startsWith "JetBrains") with
    | .ok () => pure ()
    | .error e => n := n + (← expect s!"{name}: {e}" false)
    n := n + (← expect s!"{name}: truncated file"
      (!(LeanGtk.Face.parse .default (bytes.extract 0 12)).isOk))
    n := n + (← expect s!"{name}: invalid script"
      (!(LeanGtk.Face.parse .default bytes "latin").isOk))
  return n

/-- Exercise every bundled face through the same public API as untrusted fonts. -/
def suite : Suite := ⟨"Font.Face", run⟩

end Tests.Font.Face
