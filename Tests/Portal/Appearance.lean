import LeanGtk.Backend.Portal.Appearance
import Tests.Kit.Suite

/-! # Live settings through authenticated D-Bus frames (Plan.md §4.9, §4.10) -/

namespace Tests.Portal.Appearance
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := {Limits.default with displayReply := 2048,eventQueue := 3}
private def cfg := LeanGtk.Portal.Appearance.config lim ⟨.path "/tmp/bus".toUTF8,none⟩
  {dark := some true,textScale := some (5/4)}
private abbrev S := Pump.State LeanGtk.Portal.Appearance.State X11.XSettings.Preferences Appearance lim
private def str (k : UInt8) (v : String) := Message.field k "s" (.atom (.string v))
private def subject := "org.freedesktop.portal.Desktop"

private def reply (n : UInt32) (sender := Client.bus) (sig := "") (body : List Wire.Value := []) :
    Result ByteArray := do
  let fields := [Message.field 5 "u" (.atom (.uint32 n)),str 7 sender,str 6 ":1.4"]
  Message.encode lim ⟨.little,2,1,n+10,Export.withSignature sig fields,body⟩

private def signal (sender path iface member sig : String) (body : List Wire.Value) : Result ByteArray :=
  let fields := [Message.field 1 "o" (.atom (.objectPath path)),str 2 iface,str 3 member,str 7 sender]
  Message.encode lim ⟨.big,4,1,30,Export.withSignature sig fields,body⟩

private def change (old newName : String) (sender := Client.bus) :=
  signal sender "/org/freedesktop/DBus" Client.bus "NameOwnerChanged" "sss"
    [.atom (.string subject),.atom (.string old),.atom (.string newName)]

private def setting (owner : String) (n : UInt32) :=
  signal owner "/org/freedesktop/portal/desktop" "org.freedesktop.portal.Settings"
    "SettingChanged" "ssv" [.atom (.string "org.freedesktop.appearance"),
      .atom (.string "color-scheme"),.variant "u" (.atom (.uint32 n))]

private def snapshot (n : UInt32) (owner : String) :=
  reply n owner "a{sa{sv}}" [.dict [(.string "org.freedesktop.appearance",.dict [
    (.string "color-scheme",.variant "u" (.atom (.uint32 1))),
    (.string "contrast",.variant "u" (.atom (.uint32 1)))])]]

private def bad := Error.invalidArgument "unexpected settings transcript"

private def flush (s : S) (member := "") (peer := Client.bus) : Result S := do
  let some (bytes,0) := s.write? | throw bad
  if !member.isEmpty then
    let m ← Message.decode lim bytes
    if Export.text m 3 != some member || Export.text m 6 != some peer then throw bad
  return (← Pump.step s (.written bytes.size)).state

private def feed (s : S) (bytes : Result ByteArray) (expected : Array Appearance := #[]) :
    Result S := do
  let out ← Pump.step s (.read (← bytes))
  if out.messages != expected then throw bad
  return out.state

private def ready : Result S := do
  let s ← flush (← Pump.start lim cfg 1000)
  let s ← flush (← feed s (.ok "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8))
  let s ← flush (← feed s (reply 1 Client.bus "s" [.atom (.string ":1.4")])) "AddMatch"
  let s ← flush (← feed s (reply 2)) "GetNameOwner"
  let s ← feed s (change ":1.6" ":1.7")
  let s ← flush (← feed s (reply 3 Client.bus "s" [.atom (.string ":1.6")])) "AddMatch"
  flush (← feed s (reply 4)) "ReadAll" ":1.7"

private def live : Result Bool := do
  let s ← ready
  let s ← feed s (setting ":1.7" 2)
  let light : Appearance := {highContrast := true,textScale := 5/4}
  let s ← feed s (snapshot 5 ":1.7") #[light]
  let s ← feed s (change ":1.7" ":1.8" ":1.9")
  let s ← feed s (setting ":1.8" 1)
  let s ← feed s (setting ":1.7" 2)
  let s ← feed s (setting ":1.7" 1) #[{light with dark := true}]
  let out ← Pump.step s (.application {textScale := some 2})
  if out.messages != #[{light with dark := true,textScale := 2}] then return false
  let closed ← Pump.step (← Pump.step out.state .eof).state .pump
  return closed.state.closed && closed.messages == #[{textScale := 2}]

private def replacement : Result Bool := do
  let s ← ready
  let s ← flush (← feed s (change ":1.7" ":1.8")) "RemoveMatch"
  let s ← feed s (snapshot 5 ":1.7")
  let s ← feed s (change ":1.8" ":1.9")
  let s ← flush (← feed s (reply 6)) "AddMatch"
  let s ← flush (← feed s (reply 7)) "ReadAll" ":1.9"
  let s ← feed s (snapshot 8 ":1.9") #[{dark := true,highContrast := true,textScale := 5/4}]
  let s ← flush (← feed s (change ":1.9" "") #[cfg.initial.current]) "RemoveMatch"
  let s ← feed s (reply 9)
  return s.canSubmit && s.model.current == cfg.initial.current

/-- Exercise owner discovery, races, updates and per-source fallback. -/
def suite : Suite where
  name := "portal.appearance"
  run := do
    let a ← expect "watch before ReadAll, live changes, disconnect" (live.toOption == some true)
    let b ← expect "replace pending owner, ignore stale replies and fall back" (replacement.toOption == some true)
    return a+b

end Tests.Portal.Appearance
