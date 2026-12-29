import Lake

open Lake DSL System

/-!
# lean-gtk build configuration

A GUI toolkit written in Lean 4 (see `Plan.md`). Library modules under `LeanGtk/` and test
modules under `Tests/` are found by globs, so a new module needs no line here; a new
executable or C object does. Executable roots live in `apps/` (a module is never both a
library module and an executable root). No Lake dependencies (Plan.md §10).
-/

package «lean-gtk» where
  version := v!"1.0.0-rc1"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

/-- The compiler of the C objects: `cc`, or on Windows Lean's own clang, so that a build there
needs only Lean and Python. That clang has no C library or Windows headers. -/
private def shimCc : FetchM FilePath :=
  if System.Platform.isWindows then getLeanCc else pure "cc"

/-- Machine-dependent flags, not traced: include directories, and on Windows the flags Lean
itself compiles with (its sysroot). -/
private def shimWeakArgs : FetchM (Array String) := do
  let dirs := #["-I", (← getLeanIncludeDir).toString]
  if System.Platform.isWindows then
    return dirs ++ (← getLeanInstall).ccFlags.filter (· != "-fPIC")
  return dirs

/-- Windows code is always position independent, and clang rejects the flag there. -/
private def shimArgs : Array String :=
  (if System.Platform.isWindows then #[] else #["-fPIC"]) ++ #["-O2", "-Wall", "-Wextra"]

/-- A build-local include with checked font bytes. A change to any face, the manifest
or the generator invalidates the job, and the C source is tracked separately. -/
target fontAssets pkg : FilePath := do
  let generator ← inputTextFile (pkg.dir / "scripts" / "embed-assets.py")
  let fonts ← inputDir (pkg.dir / "assets" / "fonts") false fun p =>
    p.extension == some "ttf" || p.fileName == some "SHA256SUMS"
  let out := pkg.buildDir / "c"
  let header := out / "lgtk_assets.inc"
  let generated ← buildFileAfterDep header (generator.add fonts) fun generatorPath =>
    proc { cmd := "python3", args := #["-I", generatorPath.toString, header.toString] }
  let src ← inputTextFile (pkg.dir / "c" / "lgtk_assets.c")
  buildO (out / "lgtk_assets.o") (src.add generated)
    ((← shimWeakArgs) ++ #["-I", out.toString]) shimArgs (← shimCc) getLeanTrace

/-- Local X11 transport. Only the Lean runtime and libc are required. -/
target posixSocket pkg : FilePath := do
  let dir := pkg.dir / "c"
  let platform := if System.Platform.isOSX then dir / "macos" else dir
  let src ← inputTextFile (platform / "lgtk_posix.c")
  let common ← inputTextFile (dir / "lgtk_posix_common.h")
  -- `Job.add` would drop the header from the trace.
  buildO (pkg.buildDir / "c" / "lgtk_posix.o") (src.zipWith (fun path _ => path) common)
    #["-I", (← getLeanIncludeDir).toString]
    #["-fPIC", "-O2", "-Wall", "-Wextra"] "cc" getLeanTrace

/-- The same functions as `posixSocket` and `x11Shm` on Windows: refusals, and a clock. -/
target windowsPosix pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "win" / "lgtk_posix.c")
  buildO (pkg.buildDir / "c" / "lgtk_win_posix.o") src (← shimWeakArgs) shimArgs (← shimCc)
    getLeanTrace

/-- The clang of MSYS2's CLANG64, which has the Windows headers that Lean's own lacks: below
`LGTK_CLANG64`, or else in the usual place. -/
private def clang64 : IO (Option FilePath) := do
  if !System.Platform.isWindows then return none
  let root := (← IO.getEnv "LGTK_CLANG64").getD "C:/msys64/clang64"
  let clang : FilePath := FilePath.mk root / "bin" / "clang.exe"
  return if ← clang.pathExists then some clang else none

/-- The flag that turns the refusals of `windowsLean` into calls. It is traced, so that installing
the compiler later builds the object again. -/
private def windowFlags : Array String := #["-std=c11", "-O2", "-Wall", "-Wextra", "-DLGTK_WIN_NATIVE"]

/-- The Lean side of the Win32 window. Refusals on other systems, and without that compiler. -/
target windowsLean pkg : FilePath := do
  let dir := pkg.dir / "c" / "win"
  let src ← inputTextFile (dir / "lgtk_win_lean.c")
  let header ← inputTextFile (dir / "lgtk_win.h")
  let access ← inputTextFile (dir / "lgtk_uia.h")
  let job := (src.zipWith (fun path _ => path) header).zipWith (fun path _ => path) access
  let out := pkg.buildDir / "c" / "lgtk_win_lean.o"
  match ← clang64 with
  | some cc => buildO out job #["-I", (← getLeanIncludeDir).toString] windowFlags cc
  | none => buildO out job (← shimWeakArgs) shimArgs (← shimCc) getLeanTrace

/-- The Win32 window itself. Without that compiler the object is empty. -/
target windowsWindow pkg : FilePath := do
  let dir := pkg.dir / "c" / "win"
  let src ← inputTextFile (dir / "lgtk_win.c")
  let header ← inputTextFile (dir / "lgtk_win.h")
  let access ← inputTextFile (dir / "lgtk_uia.h")
  let job := (src.zipWith (fun path _ => path) header).zipWith (fun path _ => path) access
  let out := pkg.buildDir / "c" / "lgtk_win.o"
  match ← clang64 with
  | some cc => buildO out job #[] windowFlags cc
  | none => buildO out job (← shimWeakArgs) (shimArgs ++ #["-DLGTK_WIN_NONE"]) (← shimCc) getLeanTrace

/-- What screen readers get from the window. Without that compiler the object is empty. -/
target windowsAccess pkg : FilePath := do
  let dir := pkg.dir / "c" / "win"
  let src ← inputTextFile (dir / "lgtk_uia.c")
  let header ← inputTextFile (dir / "lgtk_uia.h")
  let job := src.zipWith (fun path _ => path) header
  let out := pkg.buildDir / "c" / "lgtk_uia.o"
  match ← clang64 with
  | some cc => buildO out job #[] windowFlags cc
  | none => buildO out job (← shimWeakArgs) (shimArgs ++ #["-DLGTK_WIN_NONE"]) (← shimCc) getLeanTrace

/-- The Lean side of sound on Windows. Refusals as in `windowsLean`. -/
target windowsSoundLean pkg : FilePath := do
  let dir := pkg.dir / "c" / "win"
  let src ← inputTextFile (dir / "lgtk_wasapi_lean.c")
  let header ← inputTextFile (dir / "lgtk_wasapi.h")
  let job := src.zipWith (fun path _ => path) header
  let out := pkg.buildDir / "c" / "lgtk_wasapi_lean.o"
  match ← clang64 with
  | some cc => buildO out job #["-I", (← getLeanIncludeDir).toString] windowFlags cc
  | none => buildO out job (← shimWeakArgs) shimArgs (← shimCc) getLeanTrace

/-- Sound on Windows. Without that compiler the object is empty. -/
target windowsSound pkg : FilePath := do
  let dir := pkg.dir / "c" / "win"
  let src ← inputTextFile (dir / "lgtk_wasapi.c")
  let header ← inputTextFile (dir / "lgtk_wasapi.h")
  let job := src.zipWith (fun path _ => path) header
  let out := pkg.buildDir / "c" / "lgtk_wasapi.o"
  match ← clang64 with
  | some cc => buildO out job #[] windowFlags cc
  | none => buildO out job (← shimWeakArgs) (shimArgs ++ #["-DLGTK_WIN_NONE"]) (← shimCc) getLeanTrace

/-- The second stage of the sandbox (docs/restricted-linux.md). A refusal on every other system. -/
target sealedDisplay pkg : FilePath := do
  let dir := pkg.dir / "c"
  let src ← inputTextFile (dir / "lgtk_seal.c")
  let header ← inputTextFile (dir / "lgtk_seal.h")
  buildO (pkg.buildDir / "c" / "lgtk_seal.o") (src.zipWith (fun path _ => path) header)
    (← shimWeakArgs) shimArgs (← shimCc) getLeanTrace

/-- Memory shared with a local X server. Compiles to refusals where that is unsupported. -/
target x11Shm pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "lgtk_shm.c")
  buildO (pkg.buildDir / "c" / "lgtk_shm.o") src #["-I", (← getLeanIncludeDir).toString]
    #["-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra", "-pthread"] "cc" getLeanTrace

private def waylandObject (dir out : FilePath) (name : String) : FetchM (Job FilePath) := do
  let header ← inputTextFile (dir / "lgtk_wl.h")
  let src ← inputTextFile (dir / (name ++ ".c"))
  buildO (out / (name ++ ".o")) (src.add header)
    #["-I", (← getLeanIncludeDir).toString]
    #["-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra", "-pthread"] "cc" getLeanTrace

/-- Linux descriptor passing and shared memory. -/
target waylandTransport pkg : FilePath :=
  waylandObject (pkg.dir / "c") (pkg.buildDir / "c") "lgtk_wl"

/-- Scoped endpoint bindings for the optional Wayland driver. -/
target waylandLean pkg : FilePath :=
  waylandObject (pkg.dir / "c") (pkg.buildDir / "c") "lgtk_wl_lean"

/-- The toolkit: the verified tree, `Spec`, `Proofs`, `Driver` and `Dev`. -/
@[default_target]
lean_lib LeanGtk where
  globs := #[.andSubmodules `LeanGtk]
  moreLinkObjs := if System.Platform.isLinux then
    #[fontAssets, posixSocket, sealedDisplay, x11Shm, waylandTransport, waylandLean, windowsLean, windowsSoundLean]
    else if System.Platform.isWindows then #[fontAssets, windowsPosix, sealedDisplay, windowsLean, windowsWindow, windowsAccess, windowsSoundLean, windowsSound]
    else #[fontAssets, posixSocket, sealedDisplay, x11Shm, windowsLean, windowsSoundLean]
  moreLinkArgs := if System.Platform.isLinux then #["-pthread"]
    else if System.Platform.isWindows then #["-lgdi32", "-luser32", "-lshell32", "-lole32", "-ladvapi32"] else #[]

/-- Every program except the test runner. `lake build` builds them through this target and not as
default targets of their own: each root defines `main`, and VeriLib, which certifies the claims in
`SPEC/Challenge.lean`, loads the default targets that are libraries or programs into one environment. -/
@[default_target]
target executables pkg : Unit := do
  return Job.mixArray (← (pkg.leanExes.filter (·.name != `tests)).mapM (·.exe.fetch))

/-- Single-window greeting through the local X11 driver. -/
lean_exe «demo-hello» where
  srcDir := "apps"
  root := `DemoHello

/-- Linux X11 greeting with an explicit application capability profile. -/
@[default_target]
lean_exe «restricted-hello» where
  srcDir := "apps"
  root := `RestrictedHello

/-- The same greeting for the sandbox of docs/restricted-linux.md. It refuses to start by itself:
`scripts/restricted-hello.sh` builds the launcher and starts it. -/
@[default_target]
lean_exe «sealed-hello» where
  srcDir := "apps"
  root := `SealedHello

/-- Animated 256×240 buffer with measured client submissions per second. -/
lean_exe «demo-pixels» where
  srcDir := "apps"
  root := `DemoPixels

/-- Indexed mock console with headless and X11 pacing measurements. -/
lean_exe «demo-nes» where
  srcDir := "apps"
  root := `NesShellDemo

/-- Eight pads with sounds computed in Lean, mixed into one stream. -/
lean_exe «demo-sound» where
  srcDir := "apps"
  root := `DemoSound

/-- Mock document viewer with asynchronous page tiles. -/
lean_exe «demo-pdf» where
  srcDir := "apps"
  root := `PdfShellDemo

/-! Everything that needs our `Tests.*` modules. A package that requires lean-gtk with the option
`libraryOnly` set to `"true"` does not get these targets, so that it can have `Tests.*` modules
itself. `scripts/check-consumer.sh` fails if an executable outside this block imports `Tests.*`. -/
meta if get_config? libraryOnly != some "true" then do
  /-- Test suites, the test kit and the scene registry. -/
  lean_lib Tests where
    globs := #[.submodules `Tests]

  /-- The test runner: runs every suite in `Tests/Registry.lean`. -/
  lean_exe tests where
    srcDir := "apps"
    root := `TestsMain

  /-- The client that `scripts/test-audio.sh` runs against private sound servers. Built by
  `lake build`, because `scripts/check-hygiene.sh` needs every root built. -/
  lean_exe «tests-sound-client» where
    srcDir := "apps"
    root := `TestsSoundClient

  /-- The restricted program that `scripts/x11-clipboard.sh` runs beside the owner of the clipboard. -/
  lean_exe «tests-restricted-clipboard» where
    srcDir := "apps"
    root := `TestsRestrictedClipboard

  /-- Renders a scene of `Tests/Scenes.lean` to PNG (`lgtk-snap <scene> [out.png]`). Built by
  `lake build` (the capability scan of `scripts/check-hygiene.sh` needs it built). -/
  lean_exe «lgtk-snap» where
    srcDir := "apps"
    root := `Snap

  /-- Deterministic local parser property campaigns (Plan.md §9). -/
  lean_exe fuzz where
    srcDir := "apps"
    root := `Fuzz

  /-- Interactive version of the Counter used in the headless tests. -/
  lean_exe «demo-counter» where
    srcDir := "apps"
    root := `DemoCounter

  /-- The widget gallery, with selectable theme, text scale and reading direction. -/
  lean_exe «demo-gallery» where
    srcDir := "apps"
    root := `DemoGallery

  /-- Field Notes and its independent X11 clipboard reader. -/
  lean_exe «demo-notes» where
    srcDir := "apps"
    root := `DemoNotes

  /-- Mixed-direction print journal with editable text and live search. -/
  lean_exe «demo-editor» where
    srcDir := "apps"
    root := `DemoEditor

  /-- Deterministic performance scenarios and native Counter probe. -/
  lean_exe bench where
    srcDir := "apps"
    root := `Bench
