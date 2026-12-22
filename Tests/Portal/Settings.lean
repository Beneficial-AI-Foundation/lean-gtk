import LeanGtk.Backend.Portal.Settings
import Tests.Kit.Suite

/-! # Desktop settings on the D-Bus wire (Plan.md §4.9, §4.10) -/

namespace Tests.Portal.Settings
open LeanGtk LeanGtk.Portal.Settings LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := Limits.default
private def owner := ":1.7"
private def path := "/org/freedesktop/portal/desktop"
private def appearance := "org.freedesktop.appearance"
private def desktop := "org.gnome.desktop.interface"
private def str (k : UInt8) (v : String) := Message.field k "s" (.atom (.string v))
private def u (n : UInt32) : Value := .variant "u" (.atom (.uint32 n))
private def d (n : UInt64) : Value := .variant "d" (.atom (.double n))
private def b (x : Bool) : Value := .variant "b" (.atom (.boolean x))

private def request : Bool := Id.run do
  let .ok hello := Client.hello lim | return false
  let fields := [Message.field 5 "u" (.atom (.uint32 1)),str 6 ":1.4",str 7 Client.bus]
  let .ok bytes := Message.encode lim ⟨.little,2,1,8,Export.withSignature "s" fields,
    [.atom (.string ":1.4")]⟩ | return false
  let .ok (.done client _ _) := hello.state.receive bytes | return false
  let .ok call := readAll owner | return false
  let .ok sent := client.call call | return false
  let .ok m := Message.decode lim sent.bytes | return false
  let [.array names] := m.body | return false
  return Export.text m 8 == some "as" && Export.text m 1 == some path &&
    Export.text m 2 == some "org.freedesktop.portal.Settings" &&
    Export.text m 3 == some "ReadAll" && Export.text m 6 == some owner &&
    names.length == 3 && !(readAll "org.freedesktop.portal.Desktop").isOk

private def reply : Result Session.Event := do
  let fields := [Message.field 5 "u" (.atom (.uint32 2)),str 6 ":1.4",str 7 owner]
  let groups : Value := .dict [
    (.string appearance,.dict [(.string "color-scheme",u 2),(.string "reduced-motion",u 1),
      (.string "contrast",u 1),(.string "extension",.variant "as" (.array []))]),
    (.string desktop,.dict [(.string "enable-animations",b true),
      (.string "color-scheme",.variant "s" (.atom (.string "prefer-dark"))),
      (.string "text-scaling-factor",d 0x3ff4000000000000)]),
    (.string "org.gnome.desktop.a11y.interface",.dict [(.string "high-contrast",b false)])]
  let bytes ← Message.encode lim ⟨.big,2,1,19,Export.withSignature "a{sa{sv}}" fields,[groups]⟩
  return .returned 2 (← Message.decode lim bytes)

private def change (group key : String) (v : Value) (sender := owner) (p := path) :
    Result Session.Event := do
  let fields := [Message.field 1 "o" (.atom (.objectPath p)),str 7 sender,
    str 2 "org.freedesktop.portal.Settings",str 3 "SettingChanged"]
  let bytes ← Message.encode lim ⟨.little,4,1,20,Export.withSignature "ssv" fields,
    [.atom (.string group),.atom (.string key),v]⟩
  return .signal sender (← Message.decode lim bytes)

private def updates : Bool := Id.run do
  let .ok event := reply | return false
  let .ok s := ofReply owner 2 event | return false
  if s.preferences != ⟨some false,some true,some true,some (5/4)⟩ ||
      (ofReply ":1.8" 2 event).isOk || (ofReply owner 1 event).isOk then return false
  let .ok s := (change appearance "color-scheme" (u 99)).bind s.update | return false
  let .ok s := (change appearance "contrast" (u 0)).bind s.update | return false
  let .ok s := (change appearance "reduced-motion" (u 0)).bind s.update | return false
  let .ok s := (change "other" "contrast" (u 1)).bind s.update | return false
  if s.preferences != ⟨some true,some false,some false,some (5/4)⟩ then return false
  for bits in [0,0xbff0000000000000,0x7ff8000000000000,0x7ff0000000000000,0x4008000000000001] do
    let .ok event := change desktop "text-scaling-factor" (d bits) | return false
    if (s.update event).isOk then return false
  for invalid in [change appearance "contrast" (b true),
      change appearance "contrast" (u 1) ":1.8",change appearance "contrast" (u 1) owner "/bad"] do
    let .ok event := invalid | return false
    if (s.update event).isOk then return false
  return true

/-- Checked calls, decoded snapshots and correlated updates. -/
def suite : Suite where
  name := "portal.settings"
  run := do
    let a ← expect "pinned ReadAll call" request
    let b ← expect "wire reply, updates, fallback and malformed values" updates
    return a+b

end Tests.Portal.Settings
