import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Private IBus peer and XTEST key delivery (Plan.md §3.7, §4.9–11) -/
namespace Tests.IBus.Live
open LeanGtk

private def app : Program String String String Unit where
  init := ("",[.app "start"])
  update text _ := (text,if text == "zbcd" then [.app text,.quit] else [.app text])
  scene text := Window "LeanGtk IBus" (TextField "Public" ⟨text,id⟩)

private def stop {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  if (← child.tryWait).isNone then
    child.kill
    discard child.wait

-- A callback failure after opening the socket is terminal. In particular
-- the host must never catch it and restart the app in fallback mode.
private def interrupted (cfg : Driver.Config) (address : DBus.Address) : IO Nat := do
  let starts ← IO.mkRef 0
  let failed ← try
    discard <| Driver.runWithIBus app address cfg fun _ => do
      starts.modify (· + 1)
      throw (.userError "intentional effect failure")
    pure false
  catch e => pure (e.toString == "intentional effect failure")
  return ← expect "propagate an effect exception exactly once" (failed && (← starts.get) == 1)

private def drive (cfg : Driver.Config) (endpoint : String) : IO Nat := do
  let .ok address := DBus.Address.parse .default endpoint | throw (.userError "private bus startup")
  let interruptedFailures ← interrupted cfg address
  if interruptedFailures != 0 then return interruptedFailures
  let peer ← IO.Process.spawn {
    cmd := "python3",args := #["-I","scripts/ibus-peer.py",endpoint],stdout := .piped }
  let failed ← try
    unless (← peer.stdout.getLine).trimAscii == "ready".toSlice do
      throw (.userError "private IBus name claim")
    let seen ← IO.mkRef #[]
    let stats ← Driver.runWithIBus app address cfg (timeout := 500000000) fun text => do
      seen.modify (·.push text)
      return none
    let entries ← seen.get
    let failures ← expect s!"IBus edits {entries}, {repr stats}"
      (entries == #["start","z","zb","zbc","zbcd"] && stats.code == 0 && stats.busError.isSome)
    pure failures
  catch e =>
    stop peer
    throw e
  if failed != 0 then
    stop peer
    return failed
  return ← expect "independent IBus transcript and peer retirement" ((← peer.wait) == 0)

private def missing (cfg : Driver.Config) (endpoint : String) : IO Nat := do
  let .ok address := DBus.Address.parse .default endpoint | throw (.userError "test endpoint")
  let seen ← IO.mkRef #[]
  let stats ← Driver.runWithIBus app address {cfg with stopAfter := some 10000000} fun text => do
    seen.modify (·.push text)
    return none
  return ← expect s!"single display startup after connection failure, {repr stats}"
    ((← seen.get) == #["start"] && stats.code == 0 && stats.frames > 0 && stats.busError.isSome)

/-- Opt in only on the private display created by scripts/test-bus-run.sh. -/
def run (display auth : String) : IO Nat := IO.FS.withTempDir fun root => do
  unless (← IO.getEnv "LGTK_TEST_IBUS") == some "1" do return 0
  if display.isEmpty || auth.isEmpty || (← IO.getEnv "LGTK_XVFB") != some (display ++ ":" ++ auth) then
    throw (.userError "IBus test requires scripts/with-xvfb.sh")
  let cfg : Driver.Config := {
    display := some display,authority := some auth,size := ⟨200,80⟩,stopAfter := some 15000000000 }
  let failures ← missing cfg s!"unix:path={root}/missing"
  let daemon ← IO.Process.spawn {
    cmd := "dbus-daemon",stdout := .piped
    args := #["--config-file=scripts/ibus-bus.conf","--nofork","--nopidfile",
              "--print-address=1",s!"--address=unix:path={root}/bus"] }
  try
    let endpoint := (← daemon.stdout.getLine).trimAscii.toString
    unless endpoint.startsWith s!"unix:path={root}/bus,guid=" do
      throw (.userError "unexpected private endpoint")
    let result := failures + (← drive cfg endpoint)
    if result == 0 then IO.println "private IBus passed with filtered, declined and timed-out keys"
    return result
  finally
    stop daemon

end Tests.IBus.Live
