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

/-- Windows has no reader yet (task 22.13; docs/windows.md, "Tests"). The path of a grant starts
with `/`, so a path with a drive is refused as invalid, and any other one by the native side. -/
private def windows (bytes : ByteArray) : IO Nat := do
  let d : FontDirectory := { path := "/fonts", maxEntries := 7, maxBytes := bytes.size + 3 }
  let files := #[("chosen.ttf".toUTF8, bytes), ("broken.ttf".toUTF8, ⟨#[1,2,3]⟩)]
  let refused ← expect "Windows explicitly rejects grants" (paths &&
    (← unsupported (fontCatalog d)) && (← unsupported (startupFonts (some d))) &&
    !(FontDirectory.validate { path := "C:\\Windows\\Fonts" }).isOk)
  let cat ← checked (d.catalog files)
  let listed ← expect "the catalog itself works on Windows"
    (cat.entries.map (·.id) == #["chosen.ttf"] && cat.rejected.map Prod.fst == #["broken.ttf"] &&
      !({ d with maxEntries := 1 }.catalog files).isOk)
  return refused + listed

/-- Check both grant budgets at and beyond the boundary. An exact aggregate
budget catches accidental reads through links and recursive directory walks. -/
def suite : Suite where
  name := "font.directory"
  run := do
   if System.Platform.isWindows then windows FontAsset.interBold.bytes else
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
