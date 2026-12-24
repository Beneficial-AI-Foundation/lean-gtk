import LeanGtk.Backend.Portal.OpenUri
import LeanGtk.Backend.Portal.Notify
import Tests.Kit.Suite

/-! # Portal calls and completion events on the wire (Plan.md §4.9, §4.10) -/

namespace Tests.Portal.Requests
open LeanGtk LeanGtk.Portal LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := Limits.default
private def owner := ":1.7"
private def caller := ":1.4"
private def path := "/org/freedesktop/portal/desktop"
private def handle := path ++ "/request/1_4/token_2"
private def uri := "https://example.org:443/a%20b?q=1#section"
private def str (k : UInt8) (v : String) := Message.field k "s" (.atom (.string v))

private def fields (serial : UInt32) (sender : String) :=
  [Message.field 5 "u" (.atom (.uint32 serial)),str 6 caller,str 7 sender]

private def wire (call : Client.Call) : Result Message := do
  let hello ← Client.hello lim
  let bytes ← Message.encode lim ⟨.little,2,1,8,Export.withSignature "s" (fields 1 Client.bus),
    [.atom (.string caller)]⟩
  let .done client _ _ ← hello.state.receive bytes | throw (.invalidArgument "Hello")
  Message.decode lim (← client.call call).bytes

private def reply (tag : String) (body : List Value) (sender := owner) : Result Session.Event := do
  let bytes ← Message.encode lim ⟨.big,2,1,12,Export.withSignature tag (fields 2 sender),body⟩
  return .returned 2 (← Message.decode lim bytes)

private def signal (code : UInt32) (p := handle) (sender := owner) : Result Session.Event := do
  let headers := [Message.field 1 "o" (.atom (.objectPath p)),str 7 sender,str 6 caller,
    str 2 "org.freedesktop.portal.Request",str 3 "Response"]
  let bytes ← Message.encode lim ⟨.little,4,1,20,Export.withSignature "ua{sv}" headers,
    [.atom (.uint32 code),.dict [(.string "extra",.variant "b" (.atom (.boolean true)))]]⟩
  return .signal sender (← Message.decode lim bytes)

private def matchesCall (m : Message) (iface member sig : String) : Bool :=
  m.kind == 1 && m.serial == 2 && Export.text m 1 == some path &&
    Export.text m 2 == some ("org.freedesktop.portal." ++ iface) &&
    Export.text m 3 == some member && Export.text m 6 == some owner && Export.text m 8 == some sig

private def links : Bool := Id.run do
  for u in [uri,"http://127.0.0.1","http://a:00080/","http://a:65535","HTTPS://[::1]:80","https://[2001:db8::a]/"] do
    if !(OpenUri.prepare lim owner caller "abc" u).isOk then return false
  for bad in ["","file:///tmp/x","javascript:alert(1)","https:///","https://a@b",
      "https://a/%zz","http://a/%0a","https://a/\n","https://a:65536","https://[:::1]",
      "https://[1:2:3]","http://999.0.0.1","http://1.2.3.256","https://a:8_0/","https://a:0","https://a:","https://[::1]:8_0","https://a b","http://a/#a#b"] do
    if OpenUri.validUri bad then return false
  return !(OpenUri.prepare lim owner caller "a/b" uri).isOk &&
    !(OpenUri.prepare lim owner caller "token" uri "x11:0").isOk &&
    !(OpenUri.prepare lim "org.example.Service" caller "token" uri).isOk &&
    !(OpenUri.prepare {lim with displayReply := 4} owner caller "token" uri).isOk

private def openRequest : Bool := Id.run do
  let .ok r := OpenUri.prepare lim owner caller "token_2" uri "x11:af" | return false
  let .ok m := wire r.call | return false
  if !matchesCall m "OpenURI" "OpenURI" "ssa{sv}" || r.handle != handle then return false
  let [.atom (.string "x11:af"),.atom (.string u),
    .dict [(.string "handle_token",.variant "s" (.atom (.string "token_2")))]] := m.body
    | return false
  if u != uri then return false
  let .ok event := reply "o" [.atom (.objectPath handle)] | return false
  let .ok other := reply "o" [.atom (.objectPath "/other")] | return false
  let .ok forged := reply "o" [.atom (.objectPath handle)] ":1.8" | return false
  if (r.confirm 1 event).isOk || (r.confirm 2 other).isOk || (r.confirm 2 forged).isOk then return false
  let .ok pending := r.confirm 2 event | return false
  for (code,outcome) in [(0,OpenUri.Outcome.success),(1,.cancelled),(2,.other)] do
    let .ok e := signal code | return false
    let .ok actual := pending.response e | return false
    if actual != outcome then return false
  for malformed in [signal 3,signal 0 "/other",signal 0 handle ":1.8"] do
    let .ok e := malformed | return false
    if (pending.response e).isOk then return false
  return true

private def notifications : Bool := Id.run do
  let .ok added := (Notify.add lim owner "id" "Ready" "A\nB" .high).bind wire | return false
  let .ok removed := (Notify.remove lim owner "id").bind wire | return false
  if !matchesCall added "Notification" "AddNotification" "sa{sv}" ||
      !matchesCall removed "Notification" "RemoveNotification" "s" then return false
  let [.atom (.string "id")] := removed.body | return false
  let [.atom (.string "id"),.dict [
    (.string "title",.variant "s" (.atom (.string "Ready"))),
    (.string "body",.variant "s" (.atom (.string "A\nB"))),
    (.string "priority",.variant "s" (.atom (.string "high")))]] := added.body | return false
  let .ok ack := reply "" [] | return false
  let .ok extra := reply "s" [.atom (.string "extra")] | return false
  return (Notify.acknowledge owner 2 ack).isOk && !(Notify.acknowledge owner 1 ack).isOk &&
    !(Notify.acknowledge ":1.8" 2 ack).isOk && !(Notify.acknowledge owner 2 extra).isOk &&
    !(Notify.add lim owner "id" "bad\nheader").isOk && !(Notify.remove lim owner "").isOk &&
    !(Notify.add {lim with paragraphBytes := 3} owner "id" "test").isOk

/-- Validate both method payloads and event correlation without performing IO. -/
def suite : Suite where
  name := "portal.requests"
  run := do
    let a ← expect "web URI subset, parent and token" links
    let b ← expect "OpenURI handle and Request.Response" openRequest
    let c ← expect "notification methods and acknowledgements" notifications
    return a+b+c

end Tests.Portal.Requests
