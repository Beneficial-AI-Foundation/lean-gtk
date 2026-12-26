import Lake
open Lake DSL

package consumer

lean_lib Tests where
  globs := #[.submodules `Tests]

lean_exe tests where
  root := `Tests.Main

/-- The first module `Tests.*` that `file` imports, directly or through modules of `pkg`, with the
module that imports it. `seen` holds the modules already read. A module that no target has is
looked for in the folder of the root, because two roots could share a file there. -/
partial def testsImport (pkg : Package) (srcDir file : System.FilePath) (seen : IO.Ref Lean.NameSet) :
    IO (Option String) := do
  let header ← Lean.parseImports' (← IO.FS.readFile file) file.toString
  for i in header.imports do
    if i.module.getRoot == `Tests then return some s!"{file} imports {i.module}"
    if (← seen.get).contains i.module then continue
    seen.modify (·.insert i.module)
    let next := (pkg.findModule? i.module).elim (Lean.modToFilePath srcDir i.module "lean") (·.leanFile)
    if ← next.pathExists then
      if let some found ← testsImport pkg srcDir next seen then return some found
  return none

/-- One line for each library and executable of lean-gtk: its name, and `tests` if it has or needs
modules `Tests.*`, or else `clean`. The lines for `scripts/check-consumer.sh`. -/
script targets do
  let some pkg := (← getWorkspace).packages.find? (·.baseName == `«lean-gtk»)
    | throw <| IO.userError "lean-gtk is not a dependency"
  for lib in pkg.leanLibs do
    let word := if lib.isLocalModule `Tests.A then "tests" else "clean"
    IO.println s!"target {lib.name.toString (escape := false)} {word}"
  for exe in pkg.leanExes do
    let mut word := "clean"
    if ← exe.root.leanFile.pathExists then
      if let some found ← testsImport pkg exe.toLeanLib.rootDir exe.root.leanFile (← IO.mkRef {}) then
        word := s!"tests {found}"
    IO.println s!"target {exe.name.toString (escape := false)} {word}"
  return 0

-- scripts/check-consumer.sh adds the block of docs/tutorial.md that requires lean-gtk.
