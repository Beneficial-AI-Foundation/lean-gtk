import Tests.IBus.Live
import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Optional desktop bus alongside X11 (Plan.md §3.4, §4.10–11)

Only scripts/test-bus-run.sh grants a private Xvfb display and permission
to start a private message bus. The ordinary suite tests pure transitions.
-/
namespace Tests.Driver.BusRun
open LeanGtk LeanGtk.DBus LeanGtk.Driver

private structure Model where
  owner : Option WindowRoster.Owner := none
  pending : List UInt32 := []
  round : Nat := 0

private def query := Pump.Command.send 0 (.call {
  destination := Client.bus, path := "/org/freedesktop/DBus"
  interface := some Client.bus, member := "GetId" })

-- The second round requires the application to acknowledge the first.
-- A stale action alongside the genuine one must never reach update.
private def config (address : Address) : Pump.Config Model (Loop.Snapshot Nat Nat) (Notice Nat) where
  address
  initial := {}
  startup s _ := .ok {model := s}
  issued s _ serial := {s with pending := serial :: s.pending}
  application s app := do
    let some o := app.roster.owners.head? | return {model := s}
    if s.round > 1 || s.round != app.model then return {model := s}
    return {model := {s with owner := some o,round := s.round+1},
            commands := Array.replicate 16 query}
  receive s event := do
    let .returned serial msg := event | return {model := s}
    let some o := s.owner | throw (.protocol "test" "owner missing")
    let [.atom (.string id)] := msg.body | throw (.protocol "test" "bad GetId")
    unless id.length == 32 && s.pending.contains serial do
      throw (.protocol "test" "unexpected reply")
    let model := {s with pending := s.pending.erase serial}
    if !model.pending.isEmpty then return {model}
    return {model,messages := #[.message {o with birth := o.birth+1} 99,.message o s.round]}
  disconnected s := s.owner.toArray.map fun o => .message o 3

private def program : Program Nat Nat Nat Nat where
  init := (0,[])
  update msg _ := match msg with
    | 1 => (1,[.app 1])
    | 2 => (2,[.app 2])
    | 3 => (3,[.after 2000000 4])
    | n => (n,[.app n,.quit])
  scene n := Window "Private bus" (Text (toString n))

-- Calls with every original argument in its place still work. Late answers came after them.
example : Config → (Nat → IO (Option Nat)) → Runtime.Mode Nat → IO Stats :=
  fun cfg effect mode => LeanGtk.Driver.run program cfg effect mode

private def bounded : Bool := Id.run do
  let .ok face := Face.parse .default FontAsset.interRegular.bytes | return false
  let backend : X11.Backend.Config Nat .default := {
    startup := {title := "",size := ⟨96,64⟩},fonts := .single face }
  let .ok (x,out) := X11.Multi.start program backend | return false
  let .ok address := Address.parse .default "unix:path=/tmp/example" | return false
  -- A readiness sample must cross a clock before accepting a transport
  -- result. Neither that sample nor the result may consume queued X bytes.
  let .ok (ime,packet) := X11.Multi.startWithInputMethod program backend address 42 | return false
  let input : Loop.State Unit Nat Nat Nat Nat := {
    inputOpen := true,inputReady := some (.ok (.decode 2)),buf := ⟨#[1]⟩ }
  let (ticked,.clock 8) := input.next ime packet 8 | return false
  if ticked.inputReady.isNone || ticked.buf != input.buf then return false
  let delivered := {ticked with inputReady := none,staged := some (.inputMethod (.written 1))}
  let (rest,.inputMethod (.written 1)) := delivered.next ime packet 9 | return false
  if rest.staged.isSome || rest.buf != input.buf then return false
  let .ok initial := Loop.start (ε := Nat) (Loop.snapshots (config address)) 42 0 | return false
  let s : Loop.State Model Nat Nat Nat Nat := {service := some initial}
  let .ok held := s.sent out 1 none 0 | return false
  let plan := held.plan x out false 0
  unless plan.writing && plan.busWriting && plan.timeoutMs == some 10000 do return false
  if (held.sent out 0 none 10000000000).isOk then return false
  let .ok (.write _ 0) := s.work x out (.decode 3) 1 | return false
  let some (bytes,0) := initial.pump.write? | return false
  let next := s.serviceStep (.written 1) 4
  let some b := next.service | return false
  let some (data,1) := b.pump.write? | return false
  if data != bytes || b.deadline != initial.deadline then return false
  let .ok (.read _) := next.work x out (.decode 3) 5 | return false
  if (next.work x out (.decode 3) 10000000000).isOk then return false
  let .ok done := held.sent out (out.display.size-1) none 6 | return false
  let queued := {done with buf := ⟨#[1]⟩,replies := [.quit]}
  let (one,.clock 6) := queued.next x out 6 | return false
  let (two,.display _) := one.next x out 7 | return false
  let (three,.clock 8) := {two with buf := ⟨#[2]⟩}.next x out 8 | return false
  let (_, .quit) := three.next x out 9 | return false
  let failed := next.serviceStep (.written bytes.size) 5
  return failed.service.isNone && failed.stats.busError.isSome

private def live (display auth : String) : IO Nat := IO.FS.withTempDir fun root => do
  let daemon ← IO.Process.spawn {
    cmd := "dbus-daemon", stdout := .piped
    args := #["--session","--nofork","--nopidfile","--print-address=1",s!"--address=unix:path={root}/bus"] }
  try
    let text := (← daemon.stdout.getLine).trimAscii.toString
    let .ok address := Address.parse .default text | throw (.userError "missing private bus")
    let cfg : Config := {
      display := some display,authority := some auth,size := ⟨96,64⟩,stopAfter := some 5000000000 }
    let events ← IO.mkRef #[]
    let stats ← LeanGtk.Driver.runWithBus program ⟨Model,config address⟩ cfg fun e => do
      events.modify (·.push e)
      if e == 2 then daemon.kill
      return none
    let seen ← events.get
    let result ← expect s!"GetId, stale action, disconnect, timer, quit ({seen}, {repr stats})"
      (seen == #[1,2,4] && stats.code == 0 && stats.frames > 0 && stats.busError.isNone)
    if result == 0 then IO.println "private bus run passed with 32 replies and disconnection"
    return result
  finally
    if (← daemon.tryWait).isNone then
      daemon.kill
      discard daemon.wait

/-- Short write accounting and optional concurrent display and bus traffic. -/
def suite : Suite where
  name := "driver.bus-run"
  run := do
    let a ← expect "short writes, direction fairness, deadlines, over-ack" bounded
    let some display ← IO.getEnv "LGTK_TEST_RUN_DISPLAY" | return a
    let some auth ← IO.getEnv "LGTK_TEST_RUN_AUTH" | throw (.userError "missing Xvfb authority")
    return a + (← live display auth) + (← Tests.IBus.Live.run display auth)

end Tests.Driver.BusRun
