import LeanGtk.Backend.DBus.Pump
import Tests.Kit.Suite

/-! # Interleaved transport and application turns (Plan.md §3.4, §4.9–10) -/

namespace Tests.DBus.Pump
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := {Limits.default with displayReply := 1024,eventQueue := 3}
private def auth := "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8
private abbrev S := Pump.State UInt32 Bool String lim

private def str (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))

private def reply (serial : UInt32) (failed : Bool := false) : Result ByteArray := do
  let fields := [Message.field 5 "u" (.atom (.uint32 serial)),str 7 Client.bus,str 6 ":1.4"]
  if failed then return ← Message.encode lim ⟨.little,3,1,5,str 4 "org.example.Error" :: fields,[]⟩
  if serial == 1 then
    return ← Message.encode lim
      ⟨.little,2,1,5,Export.withSignature "s" fields,[.atom (.string ":1.4")]⟩
  Message.encode lim ⟨.little,2,1,6,fields,[]⟩

private def method : Export.Method := {
  path := "/app",interface := "org.example.Peer",member := "Ping"
  handle := fun _ _ => .returned [] (some 17) }

private def ping : Result ByteArray :=
  Message.encode lim ⟨.little,1,0,97,[
    Message.field 1 "o" (.atom (.objectPath "/app")),str 2 method.interface,
    str 3 method.member,str 7 ":1.7",str 6 ":1.4"],[]⟩

private def cfg : Pump.Config UInt32 Bool String where
  address := ⟨.path "/tmp/bus".toUTF8,none⟩
  initial := 0
  startup s name := .ok {model := s,messages := #[name],commands := #[.expose [method]]}
  issued _ tag serial := tag + serial
  receive s event := do
    match event with
    | .action 17 sender _ => return {model := s,messages := #[sender]}
    | .returned serial _ => return {model := s,messages := #[toString serial]}
    | _ => throw (.protocol "test" "unexpected service callback")
  application s request := do
    if request then
      return {model := s,commands := #[.send 10 (.call {
        destination := Client.bus,path := "/org/freedesktop/DBus",member := "Ping"})]}
    return {model := s,messages := #["1","2","3","4"]}
  disconnected _ := #["closed"]

private def flush (s : S) : Result S := do
  let some (b,i) := s.write? | throw (.notFound "test write")
  return (← Pump.step s (.written (b.size-i))).state

private def handshake : Result S := do
  let s ← Pump.start lim cfg 1000
  let s ← flush s
  let s := (← Pump.step s (.read auth)).state
  flush s

private def pressure : Bool := Id.run do
  let .ok s := Pump.start lim cfg 1000 | return false
  let some (initial,0) := s.write? | return false
  if initial != ByteArray.empty.push 0 ++ "AUTH EXTERNAL 31303030\r\n".toUTF8 ||
      s.canSubmit || (Pump.step s (.application true)).isOk then return false
  let .ok a := Pump.step s (.written 3) | return false
  let .ok b := Pump.step a.state (.written 0) | return false
  if b.state.write? != some (initial,3) || b.state.more ||
      (Pump.step b.state (.written initial.size)).isOk then return false
  let .ok hello := reply 1 | return false
  let .ok call := ping | return false
  let .ok c := Pump.step b.state (.read auth) | return false
  let .ok d := Pump.step c.state (.read (hello ++ call)) | return false
  if d.state.buffered != auth.size + hello.size + call.size || d.state.more then return false
  let .ok s := flush d.state | return false
  if !s.more || s.readLimit != 0 || (Pump.step s (.read auth)).isOk then return false
  let .ok step := Pump.step s .pump | return false
  let some (bytes,0) := step.state.write? | return false
  if bytes.extract 0 7 != "BEGIN\r\n".toUTF8 || step.state.more then return false
  let .ok s := flush step.state | return false
  let .ok reg := Pump.step s .pump | return false
  if reg.messages != #[":1.4"] || !reg.state.more || reg.state.canSubmit then return false
  let .ok eof := Pump.step reg.state .eof | return false
  let .ok action := Pump.step eof.state .pump | return false
  let some (out,0) := action.state.write? | return false
  let .ok m := Message.decode lim out | return false
  if action.messages != #[":1.7"] || m.kind != 2 || Export.text m 6 != some ":1.7" ||
      action.state.more || action.state.readLimit != 0 then return false
  let .ok s := flush action.state | return false
  let .ok endStep := Pump.step s .pump | return false
  return endStep.state.closed && endStep.messages == #["closed"] && !endStep.state.more &&
    endStep.state.uniqueName.isNone && !(Pump.step endStep.state .pump).isOk

private def application : Bool := Id.run do
  let .ok s := handshake | return false
  let .ok hello := reply 1 | return false
  let .ok live := Pump.step s (.read hello) | return false
  if !live.state.canSubmit || (Pump.step live.state (.application false)).isOk then return false
  let .ok call := Pump.step live.state (.application true) | return false
  let some (bytes,0) := call.state.write? | return false
  let .ok m := Message.decode lim bytes | return false
  if m.serial != 2 || call.state.model != 12 || call.state.canSubmit then return false
  let .ok s := flush call.state | return false
  let .ok eof := Pump.step s .eof | return false
  if (Pump.step eof.state .pump).isOk then return false
  let .ok b := reply 2 | return false
  let .ok first := Pump.step s (.read (b.extract 0 15)) | return false
  if first.state.more || first.state.readLimit != 1009 then return false
  let .ok last := Pump.step first.state (.read (b.extract 15 b.size)) | return false
  return last.messages == #["2"] && last.state.canSubmit && last.state.buffered == 0

private def rejected : Bool := Id.run do
  let .ok s := Pump.start lim cfg 0 | return false
  if (Pump.step s (.read ⟨Array.replicate 1025 0⟩)).isOk || (Pump.step s (.read .empty)).isOk then
    return false
  let .ok s := flush s | return false
  let .ok part := Pump.step s (.read (auth.extract 0 23)) | return false
  if part.state.readLimit != 1001 || part.state.more then return false
  let .ok ending := Pump.step part.state .eof | return false
  if (Pump.step ending.state .pump).isOk then return false
  let .ok s := handshake | return false
  let .ok fail := reply 1 true | return false
  return !(Pump.step s (.read fail)).isOk && !(Pump.step s (.written 0)).isOk

/-- Exercise staging, short writes, service calls, EOF and frame bounds. -/
def suite : Suite where
  name := "dbus.pump"
  run := do
    let a ← expect "D-Bus short writes, readable peer, coalesced Hello and reply before EOF" pressure
    let b ← expect "D-Bus service callbacks, serial tracking and unanswered calls" application
    let c ← expect "D-Bus invalid reads, partial authentication and failed Hello" rejected
    return a+b+c

end Tests.DBus.Pump
