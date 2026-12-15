import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Private desktop portal integration (Plan.md §4.9–11, C-1)

Only scripts/test-portal.sh opts in. An isolated daemon hosts a peer
that drives real server key events. Its ordered method checks are independent
of the completion checks here. No service receives a host bus address.
-/

namespace Tests.Portal.Live
open LeanGtk LeanGtk.Portal.Dispatch

private inductive Msg where
  | key (token : UserActivation)
  | result (completion : Completion)

private def owner : WindowRoster.Owner := ⟨.main,1⟩

-- The peer withholds the fourth return until all three queued receipts
-- have expired. A new activation then uses the very same connection.
private def batch (t : UserActivation) : List (Cmd Msg Nat) :=
  [.notify t {id := "demo",title := "Private λ",body := "line 1\nline 2",priority := .high},
   .openURI t "https://example.invalid/one",.openURI t "https://example.invalid/two",
   .removeNotification t "demo",.notify t {id := "expired",title := "Expired"},
   .openURI t "https://example.invalid/expired",.removeNotification t "expired"]

private def advance (m : Msg) (stage : Nat) : Nat × List (Cmd Msg Nat) :=
  match stage,m with
  | 0,.key t => (1,batch t)
  | 1,.result (.notified o) | 4,.result (.notified o)
  | 2,.result (.opened o .success) | 3,.result (.opened o .cancelled)
  | 5,.result (.denied o) | 6,.result (.denied o) | 7,.result (.denied o) =>
    if o == owner then (stage+1,[.app stage]) else (99,[.app 99,.quit])
  | 8,.key t => (9,[.notify t {id := "fresh",title := "Recovered"}])
  | 9,.result (.notified o) => (10,[.app (if o == owner then 9 else 99),.quit])
  | _,_ => (99,[.app (100+stage),.quit])

private def app : Program Nat Msg Nat Unit where
  init := (0,[])
  update := advance
  scene n := Window s!"LeanGtk portal {n}" (Text (toString n))
  subscriptions _ := [.activated fun _ t => .key t]

private def stop {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  if (← child.tryWait).isNone then
    child.kill
    discard child.wait

private def drive (display auth endpoint : String) : IO Nat := do
  let .ok address := DBus.Address.parse .default endpoint | throw (.userError "private bus startup")
  let peer ← IO.Process.spawn {
    cmd := "python3",args := #["-I","scripts/portal-peer.py",endpoint],stdout := .piped }
  let result ← try
    unless (← peer.stdout.getLine).trimAscii == "ready".toSlice do
      throw (.userError "private portal failed to claim service name")
    let cfg : Driver.Config := {
      display := some display,authority := some auth,size := ⟨160,80⟩,stopAfter := some 30000000000 }
    let seen ← IO.mkRef #[]
    let stats ← Driver.runWithPortals app address (some ∘ Msg.result) cfg fun n => do
      seen.modify (·.push n)
      return none
    let stages ← seen.get
    expect s!"portal completions {stages}, {repr stats}"
      (stages == #[1,2,3,4,5,6,7,9] && stats.code == 0 && stats.busError.isNone)
  catch e =>
    stop peer
    throw e
  if result != 0 then
    stop peer
    return result
  if (← peer.wait) != 0 then return ← expect "independent portal transcript" false
  IO.println "private portal passed with two handles, three expirations and fresh activation"
  return 0

-- No system or session configuration, service directories or activation.
private def live (display auth : String) : IO Nat := IO.FS.withTempDir fun root => do
  let daemon ← IO.Process.spawn {
    cmd := "dbus-daemon",stdout := .piped
    args := #["--config-file=scripts/portal-bus.conf","--nofork","--nopidfile",
              "--print-address=1",s!"--address=unix:path={root}/bus"] }
  try
    let endpoint := (← daemon.stdout.getLine).trimAscii.toString
    unless endpoint.startsWith s!"unix:path={root}/bus,guid=" do
      throw (.userError "unexpected test bus endpoint")
    drive display auth endpoint
  finally
    stop daemon

/-- Enable only under a script-owned Xvfb server. -/
def suite : Suite where
  name := "portal.live"
  run := do
    unless (← IO.getEnv "LGTK_TEST_PORTAL") == some "1" do return 0
    let display := (← IO.getEnv "DISPLAY").getD ""
    let auth := (← IO.getEnv "XAUTHORITY").getD ""
    if display.isEmpty || auth.isEmpty || (← IO.getEnv "LGTK_XVFB") != some (display ++ ":" ++ auth) then
      throw (.userError "portal test requires scripts/with-xvfb.sh")
    live display auth

end Tests.Portal.Live
