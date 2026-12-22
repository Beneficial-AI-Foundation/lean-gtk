import Tests.AtSpi.Reader
import Tests.Apps.Gallery
import LeanGtk.Backend.AtSpi.Bridge
import LeanGtk.Driver.Run
import LeanGtk.View.Map

/-! # Private AT-SPI Gallery parity (Plan.md §4.9, §4.10, phase 12)

scripts/test-atspi-gallery.sh grants a private display and a fresh daemon.
The reference is the installed window's accessibility tree, delivered locally
by an app effect. The reader receives only an address and a bus name.
-/
namespace Tests.AtSpi.Gallery
open LeanGtk LeanGtk.Driver LeanGtk.AtSpi Apps.Gallery

private def service := "org.leangtk.Gallery"

private inductive Msg where
  | gallery (update : Update Model)
  | capture (tree : A11y.Tree)
  | poll
  | finished (done : Bool)

-- The Gallery is an App.simple. Reuse its initial model, update and single
-- scene, lifting only handler messages so the test can observe publication.
private def observed : Program Model Msg (Option A11y.Tree) Bool where
  init := ((program .light 1 .ltr).init.1,[])
  update msg m := match msg with
    | .gallery f => (((program .light 1 .ltr).update f m).1,[])
    | .capture t => (m,[.app (some t)])
    | .poll => (m,[.app none])
    | .finished false => (m,[.after 100000000 .poll])
    | .finished true => (m,[.quit])
  onEffect _ done := some (.finished done)
  scene m :=
    let scene := (program .light 1 .ltr).scene m
    Window scene.title (View.map Msg.gallery scene.content)

private def bus (address : DBus.Address) : Bus Model Msg :=
  let cfg : Bridge.Config := {address,name := "Gallery",mode := .privateBus service true}
  let base := Bridge.pump (σ := Model) (μ := Msg) cfg
  ⟨Bridge.State,{base with application := fun s app => do
    let decision ← base.application s app
    -- Observe the first installed tree once, independently of bridge output.
    if s.snapshot.any (·.objects.size > 1) then return decision
    let [owner] := app.roster.owners | return decision
    let some w := app.windows[owner]? | return decision
    let some t := w.accessibility | return decision
    return {decision with messages := decision.messages.push (.message owner (.capture t))}}⟩

private def compareTrees (expected actual : A11y.Tree) (calls : Nat) : IO Unit := do
  let n := expected.entries.length
  let edges := expected.entries.foldl (fun acc e => acc+e.children.size) 0
  let actions := expected.entries.foldl (fun acc e => acc+e.actions.length) 0
  unless n > 1 && edges+1 == n && actions > 0 do throw (.userError "empty Gallery fixture")
  unless expected == actual do
    let mismatch := (expected.entries.zip actual.entries).findIdx fun (a,b) => a != b
    throw (.userError s!"Gallery mismatch at entry {mismatch}, expected {n}, got {actual.entries.length}")
  IO.println s!"AT-SPI Gallery parity passed with {n} nodes, {edges} edges, {actions} actions and {calls} calls"

private def runGallery (display auth : String) (address : DBus.Address) : IO Unit := do
  let cfg : Config := {
    display := some display,authority := some auth,stopAfter := some 30000000000
    size := ⟨.ofPx width,.ofPx height⟩,background := Theme.light.color .canvas }
  let expected ← IO.mkRef (none : Option A11y.Tree)
  -- Rendering and registering the Gallery can take several seconds on CI.
  -- Start the independent reader only after the first publication. Its
  -- entire walk shares a deadline measured from before host startup.
  let deadline := (← IO.monoMsNow) + 30000
  let reader ← IO.mkRef (none : Option (_root_.Task (Except IO.Error (A11y.Tree × Nat))))
  let stats ← runWithBus observed (bus address) cfg fun value => do
    if let some tree := value then
      if (← reader.get).isSome then throw (.userError "duplicate Gallery capture")
      expected.set (some tree)
      reader.set (some (← IO.asTask (Reader.read address service deadline) (prio := .dedicated)))
    let some client ← reader.get | throw (.userError "poll before Gallery capture")
    return some (← IO.hasFinished client)
  if stats.busError.isSome || stats.frames == 0 || stats.code != 0 then
    throw (.userError s!"Gallery host failed {repr stats}")
  let some client ← reader.get | throw (.userError "Gallery never published")
  let (actual,count) ← match client.get with
    | .ok pair => pure pair
    | .error e => throw e
  let some reference ← expected.get | throw (.userError "missing installed tree")
  compareTrees reference actual count

private def live (display auth : String) : IO Unit := IO.FS.withTempDir fun root => do
  let daemon ← IO.Process.spawn {
    cmd := "dbus-daemon", stdout := .piped
    args := #["--session","--nofork","--nopidfile","--print-address=1",s!"--address=unix:path={root}/bus"] }
  try
    let text := (← daemon.stdout.getLine).trimAscii.toString
    let .ok address := DBus.Address.parse .default text | throw (.userError "missing private bus")
    runGallery display auth address
  finally
    if (← daemon.tryWait).isNone then
      daemon.kill
      discard daemon.wait

private def identities : Bool :=
  let exampleId : NodeId :=
    ⟨⟨[.key (.record [(":",.list [.string "é",.int (-5),.variant "a" (.bytes ⟨#[255]⟩)])]),
       .position 3]⟩,.custom "x",some "α"⟩
  Identity.decode "v18:custom:x+2:α2:kr1:1::l3:s2:éi2:-5v1:ab1:255:p3:" == some exampleId &&
  ["v24:text-0:", "v14:text-0:x","v14:text-1:p","v14:text-1:ks1:é",
   "v14:text-1:kb1:256:","v14:text-1:kl9999999999:", "v14:text-1:kx",
   "v14:text-1:ki2:01","v14:text-00:"].all (Identity.decode · |>.isNone)

/-- Always exercise private identity parsing. Opt in to the live integration
only on the Xvfb display explicitly selected by the test script. -/
def suite : Suite where
  name := "atspi.gallery"
  run := do
    let n ← expect "counted UTF-8, typed keys and malformed private IDs" identities
    unless (← IO.getEnv "LGTK_TEST_ATSPI_GALLERY") == some "1" do return n
    let some display ← IO.getEnv "DISPLAY" | throw (.userError "missing private display")
    let some auth ← IO.getEnv "XAUTHORITY" | throw (.userError "missing authority")
    unless (← IO.getEnv "LGTK_XVFB") == some (display ++ ":" ++ auth) do
      throw (.userError "expected private Xvfb")
    try
      live display auth
      return n
    catch e =>
      IO.eprintln s!"Gallery parity failed {e}"
      return n+1

end Tests.AtSpi.Gallery
