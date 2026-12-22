import LeanGtk.Backend.DBus.Client
import Tests.Kit.Suite

/-! # Message-bus conversation and correlation (Plan.md §4.10 B-3) -/

namespace Tests.DBus.Client
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire
open LeanGtk.DBus.Client

private def lim := {Limits.default with eventQueue := 2}

private def str (k : UInt8) (x : String) := Message.field k "s" (.atom (.string x))

private def reply (sender : String) (serial : UInt32) (dest := ":1.4") : Message :=
  ⟨.little,2,1,55,[str 7 sender,str 6 dest,Message.field 5 "u" (.atom (.uint32 serial))],[]⟩

private def failure (sender : String) (serial : UInt32) : Message :=
  let r := reply sender serial
  {r with kind := 3,fields := str 4 "org.example.Failed" :: r.fields}

private def greeting : Message :=
  let r := reply bus 1
  {r with
    fields := Message.field 8 "g" (.atom (.signature "s")) :: r.fields,
    body := [.atom (.string ":1.4")]}

private def call : Call := {destination := ":1.7",path := "/",member := "Ping"}

private def deliver (s : State lim) (m : Message) : Result (State lim × Client.Event) := do
  let b ← Message.encode lim m
  let .done state event next ← s.receive b | throw (.invalidArgument "incomplete")
  if next != b.size then throw (.invalidArgument "bad cursor")
  return (state,event)

private def ready : Result (State lim) := do
  let (s,.registered ":1.4") ← deliver (← hello lim).state greeting
    | throw (.invalidArgument "bad registration")
  return s

private def registration : Bool := Id.run do
  let .ok w := hello lim | return false
  let .ok h := Message.decode lim w.bytes | return false
  let some (.atom (.string "Hello")) := Message.lookup h.fields 3 | return false
  if h.serial != 1 || w.state.outstanding != 1 || (w.state.call call).isOk then return false
  let .ok (_, .ignored) := deliver w.state (reply ":1.7" 1) | return false
  if (deliver w.state (reply bus 1)).isOk ||
      (deliver w.state {greeting with body := [.atom (.string "not.unique")]}).isOk then return false
  let .ok (closed,.failed 1 _) := deliver w.state (failure bus 1) | return false
  let .ok s := ready | return false
  return closed.phase == .closed && closed.outstanding == 0 && !(closed.call call).isOk &&
    s.phase == .live ":1.4" && s.outstanding == 0 && successor 0xffffffff == 1

private def replies : Bool := Id.run do
  let .ok s := ready | return false
  let .ok a := s.call call | return false
  let named := {call with destination := "org.example.App"}
  if (a.state.call named).isOk then return false
  let .ok b := a.state.call {named with owner := some ":1.8"} | return false
  if a.serial != 2 || b.serial != 3 || b.state.outstanding != 2 || (b.state.call call).isOk then
    return false
  let .ok oneWay := b.state.call {call with noReply := true} | return false
  if oneWay.state.outstanding != 2 || oneWay.serial != 4 then return false
  for bad in [reply ":1.7" 3,reply ":1.8" 3 ":1.5",reply bus 3,reply ":1.7" 4,
      failure ":1.8" 2,reply ":1.7" 99] do
    let .ok (still,.ignored) := deliver oneWay.state bad | return false
    if still.outstanding != 2 then return false
  let .ok (after,.returned 3 _) := deliver oneWay.state (reply ":1.8" 3) | return false
  let .ok (_, .ignored) := deliver after (reply ":1.8" 3) | return false
  let .ok (done,.failed 2 _) := deliver after (failure bus 2) | return false
  let .ok timed := after.cancel 2 | return false
  let .ok (_, .ignored) := deliver timed (reply ":1.7" 2) | return false
  return after.outstanding == 1 && done.outstanding == 0 && timed.outstanding == 0

private def signals : Bool := Id.run do
  let .ok s := ready | return false
  let fields := [Message.field 1 "o" (.atom (.objectPath "/")),str 2 "org.example.Peer",str 3 "Changed"]
  let m : Message := ⟨.big,4,0,9,fields,[]⟩
  if (deliver s m).isOk || (deliver s {m with fields := str 7 "org.example.Bad" :: fields}).isOk then
    return false
  let signal := {m with fields := str 7 ":1.7" :: fields}
  let .ok b := Message.encode lim signal | return false
  let .ok (.need 16) := s.receive (b.extract 0 12) | return false
  let .ok (.done next (.signal ":1.7" _) pos) := s.receive (b ++ b) b.size | return false
  let .ok (_, .method ":1.7" _) :=
    deliver s {signal with kind := 1,fields := str 6 ":1.4" :: signal.fields} | return false
  let .ok emitted := next.emit m | return false
  return pos == b.size*2 && emitted.serial == 2 && !(next.emit signal).isOk

/-- Registration, bounded tracking, correlation and stream dispatch. -/
def suite : Suite where
  name := "dbus.client"
  run := do
    let a ← expect "Hello, invalid greetings, rejection and serial wrap" registration
    let b ← expect "out-of-order replies, sender pinning, cancellation and queue limit" replies
    let c ← expect "streaming signals, method delivery and shared serials" signals
    return a+b+c

end Tests.DBus.Client
