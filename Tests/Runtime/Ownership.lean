import LeanGtk.App.Runtime
import LeanGtk.Widgets.PixelView
import Tests.Kit.Suite

/-! # Compiled ownership probe (Plan.md §1.4 R-NES-4, §5.8, §11)

The native runtime writes sharing diagnostics directly to stderr. Run the
probe in a child so failures are checked, and require a deliberately shared
positive control so a disabled trace cannot produce a false pass.
-/

namespace Tests.Runtime.Ownership
open LeanGtk

private def lim := {Limits.default with msgsPerFrame := 2}

private structure Model where
  pixels : ByteArray
  count : Nat

@[noinline] private def advance (delta : Nat) (model : Model) : Model × List (Cmd Nat Unit) :=
  let ⟨bytes,n⟩ := dbgTraceIfShared "OWNERSHIP_SHARED_MODEL" model
  let bytes := dbgTraceIfShared "OWNERSHIP_SHARED_PIXELS" bytes
  if h : 0 < bytes.size then
    (⟨bytes.set 0 ((n+delta)%2).toUInt8 h,n+delta⟩,[])
  else (⟨bytes,n⟩,[])

private def program : Program Model Nat Unit Unit where
  init := (⟨{},0⟩,[])
  update := advance
  scene m := Window "Ownership" (PixelView (.indexed m.pixels #[.ofRgb 0 0 0,.ofRgb 255 0 0] 8 8))
  subscriptions _ := [.frames fun _ => 1,.frames fun _ => 1,.frames fun _ => 1]

@[noinline] private def exercise (cfg : LeanGtk.Runtime.Config Nat lim) (seed : Nat) : Bool := Id.run do
  let bytes := Buf.build 64 fun i => ((seed+i)%2).toUInt8
  let (s,out) := LeanGtk.Runtime.startOwned program cfg ⟨bytes,0⟩
  if !out.published || !out.errors.isEmpty then return false
  let (s,a) := LeanGtk.Runtime.step program s (.clock 20000000)
  if a.published || a.processed != [1,1] || !a.errors.isEmpty then return false
  let (s,b) := LeanGtk.Runtime.step program s .pump
  if !b.published || b.processed != [1] || !b.errors.isEmpty then return false
  let (s,c) := LeanGtk.Runtime.step program s (.clock 40000000)
  if c.published || c.processed != [1,1] || !c.errors.isEmpty then return false
  let (s,d) := LeanGtk.Runtime.step program s .pump
  let some front := s.front | return false
  return d.published && d.processed == [1] && d.errors.isEmpty && s.model.count == 6 &&
    front.surface.get 0 0 == .ofRgb 0 0 0

@[noinline] private def shared (b : ByteArray) :=
  dbgTraceIfShared "OWNERSHIP_CONTROL" b

/-- Child entry point for the compiled test runner. Check two publications,
six updates and two continuation boundaries while rendering indexed pixels. -/
def probe : IO UInt32 := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let copy := shared bytes
  let .ok face := Face.parse lim bytes | return 1
  let cfg : LeanGtk.Runtime.Config Nat lim := {
    context := {fonts := .single face, constraints := .tight ⟨8,8⟩}
    target := {w := 8,h := 8}}
  return if exercise cfg copy.size then 0 else 1

/-- Check the native trace and the final rendered pixel in the test executable. -/
def suite : Suite where
  name := "runtime.ownership"
  run := do
    let exe ← IO.appPath
    if exe.fileName != some "tests" then
      return ← expect "standalone ownership replay" ((← probe) == 0)
    let result ← IO.Process.output {
      cmd := exe.toString, args := #["--ownership-probe"] }
    let trace := result.stderr
    let ok := result.exitCode == 0 && trace.contains "OWNERSHIP_CONTROL" &&
      !trace.contains "OWNERSHIP_SHARED"
    if !ok then IO.eprintln s!"ownership child exit {result.exitCode}: {trace}"
    expect "unique model and frame bytes across six compiled updates" ok

end Tests.Runtime.Ownership
