import Lake

open Lake DSL

/-!
# lean-gtk build configuration

A GUI toolkit written in Lean 4 (see `Plan.md`). Library modules under `LeanGtk/` and test
modules under `Tests/` are found by globs, so a new module needs no line here; a new
executable or C object does. Executable roots live in `apps/` (a module is never both a
library module and an executable root). No Lake dependencies (Plan.md §10).
-/

package «lean-gtk» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

/-- The toolkit: the verified tree, `Spec`, `Proofs`, `Driver` and `Dev`. -/
@[default_target]
lean_lib LeanGtk where
  globs := #[.andSubmodules `LeanGtk]

/-- Test suites, the test kit and the scene registry. -/
lean_lib Tests where
  globs := #[.submodules `Tests]

/-- The test runner: runs every suite in `Tests/Registry.lean`. -/
lean_exe tests where
  srcDir := "apps"
  root := `TestsMain

/-- Renders a scene of `Tests/Scenes.lean` to PNG (`lgtk-snap <scene> [out.png]`). Built by
`lake build` (the capability scan of `scripts/check-hygiene.sh` needs it built). -/
@[default_target]
lean_exe «lgtk-snap» where
  srcDir := "apps"
  root := `Snap
