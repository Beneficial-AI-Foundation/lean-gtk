import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # File dialogs over a private bus and display (Plan.md §4.11 C-1 and C-3)

Only `scripts/test-portal.sh` opts in. `scripts/portal-peer.py dialogs` plays the portal and the user: it
presses real keys, checks each call and answers it. One run of the program goes through all cases; the
title of its window names the case, and the program checks each answer. No host bus address is used. -/

namespace Tests.Portal.DialogLive
open LeanGtk LeanGtk.Portal.Dispatch

private inductive Msg where
  | key (letter : Char) (token : UserActivation)
  | aux (letter : Char) (token : UserActivation)
  | result (completion : Completion)
  | none

private structure Model where
  stage : Nat := 0
  auxClosed : Bool := false

private def main : WindowRoster.Owner := ⟨.main,1⟩

-- The order of the cases in the peer.
private def case (n : Nat) : DialogRequest :=
  let mode := match n with | 1 | 2 => .directory | 3 => .saveFile | _ => .openFile
  {id := n,mode,title := s!"Case {n} λ",types := if n == 0 then ["nes","ZIP"] else []}

private def expected (n : Nat) (c : LeanGtk.Portal.FileChooser.Completion) : Bool :=
  c.dialog == case n && match n,c with
  | 0,.selected g => g.path == "/home/a/Ein Spiel λ.NES"
  | 1,.selected g => g.path == "/home/a"
  | 3,.selected g | 8,.selected g => g.path == "/home/a/new file"
  | 2,.failed _ (.unsupported _) | 5,.failed .. | 6,.failed .. | 7,.failed .. => true
  | 10,.failed _ (.notFound _) => true
  | 4,.cancelled _ => true
  | _,_ => false

private def advance (m : Msg) (s : Model) : Model × List (Cmd Msg Nat) :=
  let next := {s with stage := s.stage+1}
  let wrong := (s,[.app (1000+s.stage),.quit])
  match m with
  | .key 'n' t => (s,[.notify t {id := "beside",title := "Beside"}])
  | .key 'q' _ => (s,[.app s.stage,.quit])
  | .key _ t => if s.stage == 9 then (next,[.app 9]) else (s,[.openDialog t (case s.stage)])
  | .aux 'c' _ => ({s with auxClosed := true},[.closeWindow])
  | .aux _ t => (s,[.openDialog t (case 9)])
  | .result (.notified o) => if o == main then (s,[.app 50]) else wrong
  | .result (.dialog o c) => if o == main && expected s.stage c then (next,[.app s.stage]) else wrong
  | .result _ => wrong
  | .none => (s,[])

private def heard (f : Char → UserActivation → Msg) (e : Event) (t : UserActivation) : Msg :=
  match e.raw with
  | .key {logical := .character c,..} => f c t
  | _ => .none

private def app : Program Model Msg Nat Unit where
  init := ({},[])
  update := advance
  scene s :=
    let scene := Window s!"LeanGtk dialogs {s.stage}" (Text (toString s.stage))
    if s.stage == 9 && !s.auxClosed then scene.addWindow (.named "aux") "LeanGtk dialogs aux" (Text "aux")
    else scene
  subscriptions _ := [.inWindow .main (.activated (heard .key)),
    .inWindow (.named "aux") (.activated (heard .aux))]

private def stop {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  if (← child.tryWait).isNone then
    child.kill
    discard child.wait

private def drive (display auth endpoint : String) : IO Nat := do
  let .ok address := DBus.Address.parse .default endpoint | throw (.userError "private bus startup")
  let peer ← IO.Process.spawn {
    cmd := "python3",args := #["-I","scripts/portal-peer.py",endpoint,"dialogs"],stdout := .piped }
  let result ← try
    unless (← peer.stdout.getLine).trimAscii == "ready".toSlice do
      throw (.userError "private portal failed to claim service name")
    let cfg : Driver.Config := {
      display := some display,authority := some auth,size := ⟨200,80⟩,stopAfter := some 40000000000 }
    let seen ← IO.mkRef #[]
    let stats ← Driver.runWithPortals app address (some ∘ Msg.result) cfg fun n => do
      seen.modify (·.push n)
      return none
    let stages ← seen.get
    expect s!"dialog answers {stages}, {repr stats}"
      (stages == #[0,1,2,3,50,4,5,6,7,8,9,10,11] && stats.code == 0 && stats.busError.isNone &&
        stats.refused == 5)
  catch e =>
    stop peer
    throw e
  if result != 0 then
    stop peer
    return result
  if (← peer.wait) != 0 then return ← expect "independent portal transcript of the dialogs" false
  IO.println "private portal passed with file dialogs: chosen, cancelled, refused, closed and ended"
  return 0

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
  name := "portal.dialog-live"
  run := do
    unless (← IO.getEnv "LGTK_TEST_PORTAL") == some "1" do return 0
    let display := (← IO.getEnv "DISPLAY").getD ""
    let auth := (← IO.getEnv "XAUTHORITY").getD ""
    if display.isEmpty || auth.isEmpty || (← IO.getEnv "LGTK_XVFB") != some (display ++ ":" ++ auth) then
      throw (.userError "portal test requires scripts/with-xvfb.sh")
    live display auth

end Tests.Portal.DialogLive
