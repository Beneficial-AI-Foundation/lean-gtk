import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Live desktop appearance on a private bus and Xvfb (Plan.md §4.9–10)

The independent peer checks actual rendered pixels. Title changes synchronize
the peer with the application subscription. Retire the test daemon after the
second ReadAll so both owner loss and socket loss have to restore XSETTINGS.
-/

namespace Tests.Portal.SettingsLive
open LeanGtk

private inductive Msg where
  | appearance (a : Appearance)
  | finish

private def app : Program Nat Msg Appearance Unit where
  init := (0,[])
  update m n := match m with
    | .appearance a => (n+1,[.app a])
    | .finish => (n,[.quit])
  scene n := Window s!"LeanGtk settings {n}" (Button "Settings" .finish)
  subscriptions _ := [.appearance Msg.appearance,.activated fun _ _ => .finish]

private def expected : Array Appearance :=
  let dark : Appearance := {dark := true}
  let light : Appearance := {reduceMotion := true}
  let large := {light with textScale := 3/2}
  let fallback := {dark with textScale := 3/2}
  #[dark,light,{light with highContrast := true},light,large,{large with dark := true},
    large,fallback,large,fallback,dark,{}]

private def stop {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  if (← child.tryWait).isNone then
    child.kill
    discard child.wait

private def drive (display auth endpoint : String) (disconnect : IO Unit) : IO Nat := do
  let .ok address := DBus.Address.parse .default endpoint | throw (.userError "private settings address")
  let peer ← IO.Process.spawn {
    cmd := "python3",args := #["-I","scripts/settings-peer.py",endpoint],stdout := .piped }
  let valid ← try
    unless (← peer.stdout.getLine).trimAscii == "ready".toSlice do
      throw (.userError "settings peer did not start")
    let seen ← IO.mkRef #[]
    let cfg : Driver.Config := {
      display := some display,authority := some auth,size := ⟨160,64⟩,stopAfter := some 45000000000 }
    let stats ← Driver.runWithBus app (Driver.settings address) cfg fun a => do
      seen.modify (·.push a)
      if (← seen.get).size == 9 then disconnect
      return none
    let stages ← seen.get
    expect s!"settings stages {repr stages}, {repr stats}"
      (stats.code == 0 && stats.busError.isNone && stages == expected)
  catch e =>
    stop peer
    throw e
  if valid != 0 then
    stop peer
    return valid
  if (← peer.wait) != 0 then return ← expect "independent settings peer" false
  IO.println "private settings passed with portal override and exact XSETTINGS fallback"
  return 0

private def live (display auth : String) : IO Nat := IO.FS.withTempDir fun root => do
  let daemon ← IO.Process.spawn {
    cmd := "dbus-daemon",stdout := .piped
    args := #["--config-file=scripts/portal-bus.conf","--nofork","--nopidfile",
              "--print-address=1",s!"--address=unix:path={root}/bus"] }
  try
    let endpoint := (← daemon.stdout.getLine).trimAscii.toString
    unless endpoint.startsWith s!"unix:path={root}/bus,guid=" do
      throw (.userError "unexpected settings bus endpoint")
    drive display auth endpoint daemon.kill
  finally
    stop daemon

/-- Opt in only under the project-owned Xvfb wrapper. -/
def suite : Suite where
  name := "portal.settings-live"
  run := do
    unless (← IO.getEnv "LGTK_TEST_SETTINGS") == some "1" do return 0
    let display := (← IO.getEnv "DISPLAY").getD ""
    let auth := (← IO.getEnv "XAUTHORITY").getD ""
    if display.isEmpty || auth.isEmpty || (← IO.getEnv "LGTK_XVFB") != some (display ++ ":" ++ auth) then
      throw (.userError "settings test requires scripts/with-xvfb.sh")
    live display auth

end Tests.Portal.SettingsLive
