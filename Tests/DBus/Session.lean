import LeanGtk.Backend.DBus.Session
import Tests.Kit.Suite

/-! # D-Bus authenticated wire conversations (Plan.md §4.9, §4.10) -/

namespace Tests.DBus.Session
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire

private def lim := {Limits.default with displayReply := 2048, eventQueue := 2}
private def addr := Address.mk (.path "/tmp/bus".toUTF8) none
private def okLine := "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8

-- Hello return, serial 9, REPLY_SERIAL 1, from the bus to :1.4.
private def helloReply : ByteArray :=
  ⟨#[108,2,1,1,9,0,0,0,9,0,0,0,63,0,0,0,
     5,1,117,0,1,0,0,0,7,1,115,0,20,0,0,0,
     111,114,103,46,102,114,101,101,100,101,115,107,116,111,112,46,68,66,117,115,0,0,0,0,
     6,1,115,0,4,0,0,0,58,49,46,52,0,0,0,0,
     8,1,103,0,1,115,0,0,4,0,0,0,58,49,46,52,0]⟩

private def ready : Result (Session.State lim) := do
  let (s,_) ← Session.start lim addr 1000
  let step ← s.feed (okLine ++ helloReply)
  let step ← step.state.feed ByteArray.empty
  let .registered ":1.4" := step.event | throw (.invalidArgument "bad Hello")
  return step.state

private def handshake : Bool := Id.run do
  let .ok (s,auth) := Session.start lim addr 1000 | return false
  if auth != ByteArray.empty.push 0 ++ "AUTH EXTERNAL 31303030\r\n".toUTF8 ||
      (s.resolve "org.example.Peer").isOk || s.eof.isOk then return false
  let .ok first := s.feed (okLine.extract 0 36) | return false
  let .need := first.event | return false
  let .ok second := first.state.feed (ByteArray.mk #[10] ++ helloReply.extract 0 15) | return false
  let .authenticated _ := second.event | return false
  if second.send.extract 0 7 != "BEGIN\r\n".toUTF8 || second.state.buffered != 15 then return false
  let .ok hello := Message.decode lim (second.send.extract 7 second.send.size) | return false
  if hello.serial != 1 || Export.text hello 3 != some "Hello" then return false
  let .ok more := second.state.feed ByteArray.empty | return false
  let .need := more.event | return false
  if more.state.eof.isOk || more.state.capacity != 2033 then return false
  let .ok last := more.state.feed (helloReply.extract 15 helloReply.size) | return false
  return last.state.uniqueName == some ":1.4" && last.state.eof.isOk &&
    !(last.state.feed ⟨Array.replicate 2049 0⟩).isOk

private def str (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))

private def response (serial : UInt32) (sender := Client.bus) (owner : Option String := none)
    (fail := false) : Result ByteArray := do
  let fields := [Message.field 5 "u" (.atom (.uint32 serial)),str 7 sender,str 6 ":1.4"]
  if fail then return ← Message.encode lim ⟨.big,3,1,77,str 4 "org.example.Failed" :: fields,[]⟩
  if let some name := owner then
    return ← Message.encode lim ⟨.big,2,1,77,Export.withSignature "s" fields,[.atom (.string name)]⟩
  Message.encode lim ⟨.big,2,1,77,fields,[]⟩

private def peerFields (sender : String) : List Wire.Value :=
  [Message.field 1 "o" (.atom (.objectPath "/app")),str 2 "org.example.Peer",str 3 "Ping",
    str 7 sender,str 6 ":1.4"]

private def rule : Session.Rule :=
  ⟨":1.7","org.example.Peer","Ping",some "/app",""⟩

private def subscriptions : Bool := Id.run do
  let .ok s := ready | return false
  let .ok resolve := s.resolve "org.example.App" | return false
  let .ok getOwner := Message.decode lim resolve.bytes | return false
  if Export.text getOwner 3 != some "GetNameOwner" then return false
  let .ok b := response resolve.serial Client.bus (some ":1.7") | return false
  let .ok owner := resolve.state.feed b | return false
  let .owner 2 "org.example.App" ":1.7" := owner.event | return false
  if (s.subscribe {rule with sender := "org.example.App"}).isOk ||
      (s.subscribe {rule with path := some "/a',sender='b"}).isOk then return false
  let .ok w := owner.state.subscribe rule | return false
  let .ok m := Message.decode lim w.bytes | return false
  let [.atom (.string filter)] := m.body | return false
  if filter != "type='signal',sender=':1.7',interface='org.example.Peer',member='Ping',path='/app'" ||
      Export.text m 3 != some "AddMatch" || (w.state.cancel w.serial).isOk ||
      (w.state.subscribe rule).isOk then return false
  let .ok ack := response w.serial | return false
  let .ok spoof := response w.serial ":1.7" | return false
  let .ok signal := Message.encode lim ⟨.little,4,1,13,peerFields ":1.7",[]⟩ | return false
  let .ok bad := Message.encode lim ⟨.little,4,1,13,peerFields ":1.8",[]⟩ | return false
  let .ok first := w.state.feed (spoof ++ signal ++ ack ++ bad ++ signal) | return false
  let .ignored := first.event | return false
  let .ok second := first.state.feed ByteArray.empty | return false
  let .ignored := second.event | return false
  let .ok third := second.state.feed ByteArray.empty | return false
  let .changed 3 _ true := third.event | return false
  let .ok fourth := third.state.feed ByteArray.empty | return false
  let .ignored := fourth.event | return false
  let .ok fifth := fourth.state.feed ByteArray.empty | return false
  let .signal ":1.7" _ := fifth.event | return false
  let .ok remove := fifth.state.unsubscribe rule | return false
  let .ok fail := response remove.serial Client.bus none true | return false
  let .ok err := remove.state.feed fail | return false
  let .failed 4 _ := err.event | return false
  let .ok retry := err.state.unsubscribe rule | return false
  let .ok ok := response retry.serial | return false
  let .ok removed := retry.state.feed ok | return false
  let .changed 5 _ false := removed.event | return false
  let .ok blocked := removed.state.feed signal | return false
  let .ignored := blocked.event | return false
  return !(blocked.state.unsubscribe rule).isOk

private def method : Export.Method := {
  path := "/app",interface := "org.example.Peer",member := "Ping",output := "s"
  handle := fun sender _ => .returned [.atom (.string sender)] (some 17) }

private def routing : Bool := Id.run do
  let .ok s := ready | return false
  if (s.expose [method,method]).isOk || (s.expose [{method with input := "("}]).isOk then
    return false
  let .ok t := s.expose [method] | return false
  let call : Message := ⟨.big,1,0,66,peerFields ":1.7",[]⟩
  let .ok bytes := Message.encode lim call | return false
  let .ok step := t.feed bytes | return false
  let .action 17 ":1.7" _ := step.event | return false
  let .ok reply := Message.decode lim step.send | return false
  let some (.atom (.uint32 66)) := Message.lookup reply.fields 5 | return false
  let [.atom (.string ":1.7")] := reply.body | return false
  if reply.kind != 2 || reply.serial != 2 || Export.text reply 6 != some ":1.7" then return false
  let .ok oneWay := Message.encode lim {call with flags := 1} | return false
  let .ok quiet := step.state.feed oneWay | return false
  let .action 17 _ _ := quiet.event | return false
  let .ok quietError := s.feed oneWay | return false
  if quiet.send.size != 0 || quietError.send.size != 0 then return false
  let .ok missing := s.feed bytes | return false
  let .ok err := Message.decode lim missing.send | return false
  if err.kind != 3 || Export.text err 4 != some "org.freedesktop.DBus.Error.UnknownObject" then
    return false
  let .ok wrong := Message.encode lim {call with
    fields := Export.withSignature "u" call.fields,body := [.atom (.uint32 42)]} | return false
  let .ok invalid := t.feed wrong | return false
  let .ok argErr := Message.decode lim invalid.send | return false
  if Export.text argErr 4 != some "org.freedesktop.DBus.Error.InvalidArgs" then return false
  let .ok sent := quiet.state.emit "/app" "org.example.Peer" "Changed" | return false
  let .ok signal := Message.decode lim sent.bytes | return false
  return sent.serial == 3 && signal.kind == 4 && (Export.text signal 7).isNone &&
    !(t.emit "/bad/" "org.example.Peer" "Changed").isOk

/-- Ask for so many rules with paths of `long` bytes. The bus confirms each at once. Then the open requests, the
rules and the bytes of their paths. The limits are 2 rules and 2048 bytes. -/
private def ruled (rules long : Nat) : Result (Nat × Nat × Nat) := do
  let mut s ← ready
  for i in [:rules] do
    let path := "/" ++ "".pushn 'a' (long-2) ++ toString i
    let w ← s.subscribe {rule with path := some path}
    s := (← w.state.feed (← response w.serial)).state
  return s.counts

/-- Session transitions use the actual binary decoder and checked encoder. -/
def suite : Suite where
  name := "dbus.session"
  run := do
    let a ← expect "fragmented EXTERNAL, exact Hello bytes, coalescing and limits" handshake
    let b ← expect "GetNameOwner, acknowledged filters, spoofing and failed removal" subscriptions
    let c ← expect "handlers, local actions, returns, errors, suppressed replies and signals" routing
    -- Without the check of the count or of the bytes in `change` one of the refusals would pass.
    let d ← expect "as many rules and bytes of paths as allowed, and one more"
      (ruled 2 20 matches .ok (0,2,40) && ruled 3 20 matches .error (.limitExceeded .eventQueue 3 2) &&
        ruled 2 1024 matches .ok (0,2,2048) && ruled 2 1025 matches .error (.limitExceeded .displayReply 2050 2048))
    return a+b+c+d

end Tests.DBus.Session
