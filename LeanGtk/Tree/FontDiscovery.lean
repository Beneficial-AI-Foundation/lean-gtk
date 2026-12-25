import LeanGtk.Tree.ToLayout
import LeanGtk.Text.Font.Discovery

/-! # Static layout fonts from one startup grant (Plan.md §3.4, §4.4, §4.11 C-0)

The host chooses a single directory before opening the display. Only ordinary
direct children with a nonempty basename and the exact suffix are eligible.
Layout sees checked faces, never an operation that can request more files.
-/

namespace LeanGtk
open FontDiscovery

/-- Explicit local startup authority. Entry and byte budgets can only lower the
defaults. Prefer a named face per semantic style or keep its embedded primary. -/
structure FontDirectory where
  /-- Absolute path of the folder, without `.`, `..` or empty parts. Only files directly in it that
  end in `.ttf` are read. On Windows it starts with a drive, as in `C:/fonts` or `C:\\fonts`. -/
  path : String
  /-- Most entries that the folder may have, files of other types included. Values above 256 count
  as 256. -/
  maxEntries : Nat := 256
  /-- Most bytes of all font files together. Values above the default count as the default. -/
  maxBytes : Nat := Limits.default.fontBytes
  /-- The font to use for a text style, by name. If `none`, or if the folder does not have it, the
  bundled font stays first. -/
  prefer : Font → Option Request := fun _ => none

namespace FontDirectory

/-- Exact, case-sensitive extension accepted by the directory reader. -/
def suffix := ".ttf"

/-- Reject ambiguous spelling, traversal, the filesystem root and paths
that would be truncated by the native interface before doing any IO. -/
def validate (d : FontDirectory) : Result Unit := do
  if d.path.utf8ByteSize ≥ 4096 || !d.path.startsWith "/" || d.path.contains '\x00' then
    throw (.invalidArgument "expected absolute font directory path")
  for part in (d.path.splitOn "/").drop 1 do
    if part.isEmpty || part == "." || part == ".." then
      throw (.invalidArgument "invalid font directory component")

/-- The same check for Windows, and the path in the form that Windows takes literally. Without that
form it would drop dots and spaces at the end of a part and read `con` as a device. A path starts with
a drive letter: not a path of this drive's current folder, and not a network share, because opening one
sends the user's name to another machine. -/
def windowsPath (d : FontDirectory) : Result String := do
  if d.path.utf8ByteSize ≥ 4096 then throw (.invalidArgument "expected absolute font directory path")
  match d.path.toList with
  | drive :: ':' :: slash :: rest =>
    if !drive.isAlpha || !(slash == '/' || slash == '\\') then
      throw (.invalidArgument "expected a drive and an absolute font directory path")
    let parts := (String.ofList (rest.map fun c => if c == '/' then '\\' else c)).splitOn "\\"
    for part in parts do
      if part.isEmpty || part == "." || part == ".." ||
          part.any (fun (c : Char) => c.val < 32 || "<>:\"|?*".contains c) then
        throw (.invalidArgument "invalid font directory component")
    return "\\\\?\\" ++ String.ofList [drive, ':', '\\'] ++ "\\".intercalate parts
  | _ => throw (.invalidArgument "expected a drive and an absolute font directory path")

/-- The checked path for the reader of the system. -/
def native (d : FontDirectory) (windows : Bool) : Result String := do
  if windows then d.windowsPath else
    d.validate
    return d.path

/-- Count all immediate entries, even files with other extensions. -/
def entryLimit (d : FontDirectory) := min d.maxEntries 256

/-- Aggregate byte limit for all matching files, including malformed ones. -/
def byteLimit (d : FontDirectory) := min d.maxBytes Limits.default.fontBytes

/-- Check the driver's byte pairs again before indexing. Reject invalid UTF-8
rather than using a lossy string conversion as a catalog identity. -/
def catalog (d : FontDirectory) (raw : Array (ByteArray × ByteArray)) :
    Result (Catalog .default) := do
  if raw.size > d.entryLimit then throw (.invalidArgument "font file count")
  let mut grants := #[]
  let mut total := 0
  for (id,data) in raw do
    total := total + data.size
    if total > d.byteLimit || id.size > 255 then throw (.invalidArgument "font grant too large")
    let some name := String.fromUTF8? id | throw (.invalidArgument "non-UTF8 font identifier")
    if name.contains '/' || name.contains '\x00' || !name.endsWith suffix || name == suffix then
      throw (.invalidArgument "invalid font identifier")
    grants := grants.push (Grant.mk name data)
  load .default grants

/-- Build a static fallback chain once per role. A missing preferred face
leaves the bundled primary in place. Keep other regular faces first in
stable ID order and append remaining variants. -/
def install (d : FontDirectory) (cat : Catalog .default) (base : LayoutFonts .default) :
    Result (LayoutFonts .default) := do
  if cat.entries.isEmpty then throw (.notFound "no usable granted fonts")
  let entries := (cat.order {} "Latin").2
  let chain := fun role =>
    let bundled := base.face role
    match (d.prefer role).bind cat.find? with
    | none => {bundled with others := bundled.others ++ entries.map (·.face)}
    | some e =>
      let rest := entries.filterMap fun f => if f.id == e.id then none else some f.face
      ⟨e.face,#[bundled.primary] ++ bundled.others ++ rest⟩
  let body := chain .body
  let caption := chain .caption
  let title := chain .title
  let headline := chain .headline
  let mono := chain .monospaced
  return {base with face := fun
    | .body => body
    | .caption => caption
    | .title => title
    | .headline => headline
    | .monospaced => mono}

end FontDirectory
end LeanGtk
