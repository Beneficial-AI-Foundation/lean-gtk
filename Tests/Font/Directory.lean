import LeanGtk.Driver.Run
import Tests.Kit.Suite

/-! # Startup font directory and native entry filtering (Plan.md §3.4, §4.11 C-0) -/

namespace Tests.Font.Directory
open LeanGtk LeanGtk.Driver

private def rejected (d : FontDirectory) : IO Bool := do
  try
    let _ ← fontCatalog d
    return false
  catch _ => return true

private def unsupported {α : Type} (op : IO α) : IO Bool := do
  try
    discard op
    return false
  catch
    | .unsupportedOperation .. => return true
    | _ => return false

private def paths : Bool := Id.run do
  for path in ["", "/", "relative", "/tmp/", "/a//b", "/a/../b", "/./b", "/a\x00b"] do
    if (FontDirectory.validate {path}).isOk then return false
  let d : FontDirectory := {path := "/tmp", maxEntries := 999, maxBytes := 2^40}
  return d.entryLimit == 256 && d.byteLimit == Limits.default.fontBytes

/-- The paths of Windows, checked on every system: a drive, both slashes, and nothing that Windows would
read in another way. -/
private def drives : Bool :=
  let native (path : String) := (FontDirectory.native { path } true).toOption
  native "C:/fonts" == some "\\\\?\\C:\\fonts" && native "z:\\My Fonts/ä." == some "\\\\?\\z:\\My Fonts\\ä." &&
  ["", "C:", "C:/", "C:fonts", "/fonts", "fonts", "1:/fonts", "é:/fonts", "C:/fonts/", "C://fonts", "C:/a/../b",
    "C:\\.\\b", "C:/a\x00b", "C:/a\nb", "C:/a:b", "C:/a*", "C:/a?", "//server/share", "\\\\server\\share",
    "\\\\?\\C:\\fonts", "C:/" ++ "".pushn 'a' 4093].all (fun p => (native p).isNone) &&
  (FontDirectory.native { path := "C:/fonts" } false).toOption == none &&
  (FontDirectory.native { path := "/fonts" } false).toOption == some "/fonts"

/-- The reader of Windows on a real folder with everything that it must pass over. A junction and a hard
link need no rights; a symbolic link does, so it is left out. -/
private def windows (bytes : ByteArray) : IO Nat := IO.FS.withTempDir fun root => do
  let root ← IO.FS.realPath root
  let dir := root / "fönts"
  IO.FS.createDir dir
  let d : FontDirectory := {
    path := dir.toString, maxEntries := 0, maxBytes := bytes.size + 3
    prefer := fun f => if f == .body then some { name := "Inter-Bold" } else none }
  let ids (d : FontDirectory) : IO (List String × List String) := do
    let cat ← fontCatalog d
    return (cat.entries.toList.map (·.id), cat.rejected.toList.map Prod.fst)
  let empty ← expect "an empty folder" ((← ids d) == ([], []))
  IO.FS.writeBinFile (dir / "chosen.ttf") bytes
  IO.FS.writeBinFile (dir / "brökén.ttf") ⟨#[1, 2, 3]⟩
  IO.FS.writeBinFile (dir / "ignore.TTF") bytes
  IO.FS.writeBinFile (dir / ".ttf") bytes
  IO.FS.writeBinFile (root / "outside") bytes
  IO.FS.createDir (dir / "sub.ttf")
  IO.FS.writeBinFile (dir / "sub.ttf" / "nested.ttf") bytes
  let link (kind : String) (new old : System.FilePath) :=
    let quote (p : System.FilePath) := "'" ++ p.toString.replace "'" "''" ++ "'"
    s!"$null = New-Item -ErrorAction Stop -ItemType {kind} -Path {quote new} -Value {quote old}; "
  let out ← IO.Process.output { cmd := "powershell", args := #["-NoProfile", "-Command",
    link "HardLink" (dir / "hard.ttf") (root / "outside") ++ link "Junction" (dir / "junction.ttf") (dir / "sub.ttf") ++
    link "Junction" (root / "alias") dir ++ link "Junction" (root / "above") root] }
  unless out.exitCode == 0 do throw (.userError s!"links: {out.stderr}")
  -- Removing a junction as a folder leaves what it leads to.
  try
    let d := { d with maxEntries := 7 }
    let found := (["chosen.ttf"], ["brökén.ttf"])
    let read ← expect "only direct regular fonts, with diagnostics" ((← ids d) == found &&
      (← ids { d with path := d.path.map fun c => if c == '\\' then '/' else c }) == found)
    let limits ← expect "both limits are exact" ((← rejected { d with maxEntries := 6 }) &&
      (← rejected { d with maxBytes := bytes.size + 2 }))
    let places ← expect "no links on the way, no file, nothing missing" (
      (← rejected { d with path := (root / "alias").toString }) &&
      (← rejected { d with path := (root / "above" / "fönts").toString }) &&
      (← rejected { d with path := (root / "outside").toString }) &&
      (← rejected { d with path := (root / "missing").toString }) && (← rejected { d with path := "/fonts" }))
    -- A file that someone writes to right now is not read halfway.
    let busy ← IO.FS.withFile (dir / "chosen.ttf") .append fun h => do
      let refused ← rejected d
      h.flush -- Lean closes a file after its last use.
      return refused
    -- More entries than one answer of Windows holds, in names of 100 letters. Longer ones pass the
    -- 260 letters that Lean can open where the name of the user is long.
    let many := root / "many"
    IO.FS.createDir many
    for i in [:200] do IO.FS.writeBinFile (many / ("".pushn 'x' 100 ++ s!"{i}.ttf")) ⟨#[i.toUInt8]⟩
    let all ← expect "a long list, whole" (
      (← ids { d with path := many.toString, maxEntries := 200, maxBytes := 200 }).2.length == 200 &&
      (← rejected { d with path := many.toString, maxEntries := 199 }))
    let base ← startupFonts none
    let configured ← startupFonts ({ fontDirectory := some d } : Config).fontDirectory
    let used ← expect "the font of the folder for one role" ((base.face .body).others.isEmpty &&
      (configured.face .body).primary.tables.names.postScriptName == some "Inter-Bold" &&
      (configured.face .caption).others.size == 1)
    return empty + read + limits + places + (← expect "a busy file" busy) + all + used
  finally
    for junction in [dir / "junction.ttf", root / "alias", root / "above"] do IO.FS.removeDir junction

/-- Check both grant budgets at and beyond the boundary. An exact aggregate
budget catches accidental reads through links and recursive directory walks. -/
def suite : Suite where
  name := "font.directory"
  run := do
   if (← expect "paths of Windows" drives) != 0 then return 1
   if System.Platform.isWindows then return (← expect "paths" paths) + (← windows FontAsset.interBold.bytes)
   IO.FS.withTempDir fun root => do
    let root ← IO.FS.realPath root
    let dir := root / "fonts"
    IO.FS.createDir dir
    let bytes := FontAsset.interBold.bytes
    IO.FS.writeBinFile (dir / "chosen.ttf") bytes
    IO.FS.writeBinFile (dir / "broken.ttf") ⟨#[1,2,3]⟩
    IO.FS.writeBinFile (dir / "ignore.TTF") bytes
    IO.FS.writeBinFile (root / "outside") bytes
    IO.FS.createDir (dir / "sub.ttf")
    IO.FS.writeBinFile (dir / "sub.ttf" / "nested.ttf") bytes
    let _ ← IO.Process.run {cmd := "ln", args := #["-s",dir.toString,(root / "alias").toString]}
    let _ ← IO.Process.run {cmd := "ln", args := #["-s",(root / "outside").toString,
      (dir / "link.ttf").toString]}
    let _ ← IO.Process.run {cmd := "ln", args := #[(root / "outside").toString,
      (dir / "hard.ttf").toString]}
    let _ ← IO.Process.run {cmd := "mkfifo", args := #[(dir / "pipe.ttf").toString]}
    let d : FontDirectory := {
      path := dir.toString, maxEntries := 7, maxBytes := bytes.size + 3,
      prefer := fun f => if f == .body then some {name := "Inter-Bold"} else none}
    -- Darwin refuses the native grant. Exercise the same bounded catalog
    -- and fallback installation there using the two eligible fixture files.
    let files := #[("chosen.ttf".toUTF8,bytes),("broken.ttf".toUTF8,⟨#[1,2,3]⟩)]
    let grant ← if System.Platform.isOSX then
        expect "Darwin explicitly rejects grants" ((← unsupported (fontCatalog d)) &&
          (← unsupported (startupFonts (some d))))
      else pure 0
    let cat ← if System.Platform.isOSX then checked (d.catalog files) else fontCatalog d
    let a ← expect "paths, caps and symlinked directory"
      (paths && (← rejected {d with path := (root / "alias").toString}))
    let b ← expect "only direct regular fonts, with diagnostics"
      (cat.entries.map (·.id) == #["chosen.ttf"] && cat.rejected.map Prod.fst == #["broken.ttf"])
    let c ← expect "count ignored entries" (← rejected {d with maxEntries := 6})
    let e ← expect "count malformed bytes" (← rejected {d with maxBytes := bytes.size + 2})
    let base ← startupFonts ({} : Config).fontDirectory
    let limits ← expect "catalog also enforces entry and byte budgets"
      (!({d with maxEntries := 1}.catalog files).isOk &&
       !({d with maxBytes := bytes.size + 2}.catalog files).isOk)
    let configured ← if System.Platform.isOSX then checked (d.install cat base)
      else startupFonts ({fontDirectory := some d} : Config).fontDirectory
    let f ← expect "bundled default and opt-in role override"
      ((base.face .body).others.isEmpty &&
       (configured.face .body).primary.tables.names.postScriptName == some "Inter-Bold" &&
       (configured.face .body).others.size == 1 && (configured.face .caption).others.size == 1)
    return a+b+c+e+f+grant+limits

end Tests.Font.Directory
