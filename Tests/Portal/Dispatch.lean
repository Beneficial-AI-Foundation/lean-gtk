import LeanGtk.Backend.Portal.Dispatch
import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Portal dispatch with real runtime receipts and pump bytes (Plan.md §4.11 C-1) -/

namespace Tests.Portal.Dispatch
open LeanGtk LeanGtk.DBus LeanGtk.DBus.Wire LeanGtk.Headless.Multi
open LeanGtk.Portal.Dispatch (Completion)

private def lim := {Limits.default with activationWindow := 5}
private def service := "org.freedesktop.portal.Desktop"
private def peer := ":1.8"
private def caller := ":1.4"
private def handle := "/org/freedesktop/portal/desktop/request/1_4/test_7"
private def uri := "https://example.org/demo"
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨.named "second",1⟩
private abbrev R := Round Unit UserActivation Empty Unit lim
private abbrev Source := WindowRoster.Owner × LeanGtk.Commands.Receipt UserActivation Empty
private abbrev Model := LeanGtk.Portal.Dispatch.State UserActivation Empty lim
private abbrev In := LeanGtk.Portal.Dispatch.Input Unit UserActivation Empty lim
private abbrev S := Pump.State Model In Completion lim

private def app : Program Unit UserActivation Empty Unit where
  init := ((),[])
  update t _ := ((),[.openURI t uri,.notify t {id := "n",title := "Hello"},.removeNotification t "n"])
  scene _ := (Window "A" (Text "A")).addWindow other.key "B" (Text "B")
  subscriptions _ := [.activated (fun _ t => t)]

private def auth := "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8
private def str (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))

private def reply (serial : UInt32) (sig := "") (body : List Wire.Value := [])
    (sender := Client.bus) : Option ByteArray :=
  let fields := [Message.field 5 "u" (.atom (.uint32 serial)),str 7 sender,str 6 caller]
  (Message.encode lim ⟨.little,2,1,91,Export.withSignature sig fields,body⟩).toOption

private def signal (sender : String) (path iface member sig : String) (body : List Wire.Value) :=
  let fields := [Message.field 1 "o" (.atom (.objectPath path)),str 2 iface,str 3 member,str 7 sender]
  (Message.encode lim ⟨.little,4,1,92,Export.withSignature sig fields,body⟩).toOption

private def early (sender : String) :=
  signal sender handle "org.freedesktop.portal.Request" "Response" "ua{sv}" [.atom (.uint32 0),.dict []]

private def step (s : S) (input : Pump.Input In) : Option S := do
  let o ← (Pump.step s input).toOption
  guard o.messages.isEmpty
  return o.state

private def write (s : S) (serial : UInt32) (member : String) (dst := Client.bus) : Option S := do
  let (bytes,0) ← s.write? | none
  let m ← (Message.decode lim bytes).toOption
  guard (m.serial == serial && Export.text m 3 == some member && Export.text m 6 == some dst)
  step s (.written bytes.size)

private def flush (s : S) : Option S := do
  let (b,0) ← s.write? | none
  step s (.written b.size)

private def connected : Option S := do
  let cfg := LeanGtk.Portal.Dispatch.config Unit UserActivation Empty lim
    ⟨.path "/tmp/test-bus".toUTF8,none⟩
  let s ← flush (← (Pump.start lim cfg 1000).toOption)
  let s ← flush (← step s (.read auth))
  let s ← step s (.read (← reply 1 "s" [.atom (.string caller)]))
  let s ← write s 2 "AddMatch"
  guard (!s.model.canStart)
  let s ← step s (.read (← reply 2))
  guard s.model.canStart
  return s

private def resolved (r : R) (src : Source) : Option S := do
  let input : In := .submit r.machine.state 0 src "test_7" "x11:ab"
  let s ← step (← connected) (.application input)
  let s ← write s 3 "GetNameOwner"
  guard (!s.model.canStart && !(Pump.step s (.application input)).isOk)
  let s ← step s (.read (← reply 3 "s" [.atom (.string peer)] ":1.99"))
  guard (!s.model.needsCheck)
  let s ← step s (.read (← reply 3 "s" [.atom (.string peer)]))
  guard (s.model.needsCheck && s.write?.isNone)
  return s

private def matching (r : R) (src : Source) : Option S := do
  let s ← resolved r src
  let s ← step s (.application (.check r.machine.state 1))
  let s ← write s 4 "AddMatch"
  let s ← step s (.read (← reply 4 "" [] ":1.99"))
  guard (!s.model.needsCheck && s.model.active.isNone)
  let s ← step s (.application (.check r.machine.state 2))
  guard s.write?.isNone
  return s

private def link (r : R) (src : Source) : Option Unit := do
  let s ← step (← matching r src) (.read (← reply 4))
  guard (s.model.active.isSome && s.model.needsCheck && s.write?.isNone)
  let s ← step s (.application (.check r.machine.state 5))
  let retry ← step s (.written 0)
  guard (retry.model.firstByte r.machine.state 5 && !retry.model.firstByte r.machine.state 6)
  let s ← write s 5 "OpenURI" peer
  let s ← step s (.read (← early ":1.99"))
  let s ← step s (.read (← early peer))
  let o ← (Pump.step s (.read (← reply 5 "o" [.atom (.objectPath handle)] peer))).toOption
  let #[.opened who .success] := o.messages | none
  guard (who == owner && o.state.model.job.isNone && !o.state.model.canStart)
  let s ← write o.state 6 "RemoveMatch"
  let s ← step s (.read (← reply 6))
  guard s.model.canStart

private def delayed (r : R) (src : Source) : Option Unit := do
  let pending ← matching r src
  let aborted ← (Pump.step pending (.application (.check r.machine.state 6))).toOption
  guard (aborted.state.model.job.isNone && !aborted.state.model.canStart)
  let late ← step aborted.state (.read (← reply 4))
  let _ ← write late 5 "RemoveMatch"
  let ready ← step pending (.read (← reply 4))
  let closed ← (send app r (.native owner (.window .closed))).toOption
  let reopened ← (send app closed (.reopen .main)).toOption
  guard (!reopened.machine.state.roster.live owner)
  for (state,time) in [(r.machine.state,6),(reopened.machine.state,3)] do
    let o ← (Pump.step ready (.application (.check state time))).toOption
    let #[.denied who] := o.messages | none
    guard (who == owner && o.state.model.job.isNone)
    let _ ← write o.state 5 "RemoveMatch"
  let changed ← signal Client.bus "/org/freedesktop/DBus" Client.bus "NameOwnerChanged" "sss"
    [.atom (.string service),.atom (.string peer),.atom (.string ":1.9")]
  let o ← (Pump.step ready (.read changed)).toOption
  guard (o.state.model.job.isNone && o.messages.size == 1)
  let _ ← write o.state 5 "RemoveMatch"
  return ()

-- Authorization is checked on every zero-offset retry. Once the method
-- starts, preserve the exact frame and drain its suffix before admitting
-- another application turn. Delaying its reply does not renew the grant.
private def partialLink (r : R) (src : Source) : Option Unit := do
  let ready ← step (← matching r src) (.read (← reply 4))
  let pending ← step ready (.application (.check r.machine.state 5))
  let (bytes,0) ← pending.write? | none
  let method ← (Message.decode lim bytes).toOption
  guard (method.serial == 5 && Export.text method 3 == some "OpenURI" &&
    Export.text method 6 == some peer && bytes.size > 2)
  let retry ← step (← step pending (.written 0)) (.written 0)
  let expired ← (send app r (.clock 6)).toOption
  let rolled ← (send app expired (.clock 1)).toOption
  guard (retry.write? == some (bytes,0) && retry.model.firstByte r.machine.state 5 &&
    !retry.model.firstByte rolled.machine.state 1)
  let closed ← (send app r (.native owner (.window .closed))).toOption
  let reopened ← (send app closed (.reopen .main)).toOption
  let #[.denied lost] := retry.model.disconnected | none
  guard (lost == owner && !retry.model.firstByte reopened.machine.state 1)
  -- Take the branch that started in time. Even a zero acknowledgement
  -- after byte one must leave the remaining cursor exactly where it was.
  let part ← step (← step retry (.written 1)) (.written 0)
  guard (part.write? == some (bytes,1) && !part.model.firstByte rolled.machine.state 1 &&
    !(Pump.step part (.written bytes.size)).isOk &&
    !(Pump.step part (.application (.check rolled.machine.state 1))).isOk)
  let last ← step part (.written (bytes.size - 2))
  guard (last.write? == some (bytes,bytes.size - 1))
  let sent ← step last (.written 1)
  guard (sent.write?.isNone && !(Pump.step sent (.written 0)).isOk)
  let waiting ← step sent (.application (.check rolled.machine.state 1))
  guard (waiting.write?.isNone && !waiting.model.canStart)
  let waiting ← step waiting (.read (← reply 5 "o" [.atom (.objectPath handle)] peer))
  let waiting ← step waiting (.read (← early ":1.99"))
  let done ← (Pump.step waiting (.read (← early peer))).toOption
  let #[.opened who .success] := done.messages | none
  guard (who == owner && done.state.model.job.isNone)
  let idle ← step (← write done.state 6 "RemoveMatch") (.read (← reply 6))
  let idle ← step idle (.read (← early peer))
  guard idle.model.canStart
  -- The old receipt still fails on a fresh connection, even after rollback
  -- or reuse of the same window key. A fresh gesture remains usable.
  for state in [rolled.machine.state,reopened.machine.state] do
    let refused ← (Pump.step (← connected) (.application (.submit state 1 src "test_7" "x11:ab"))).toOption
    let #[.denied denied] := refused.messages | none
    guard (denied == owner && refused.state.write?.isNone && refused.state.model.job.isNone)
  let fresh ← (send app rolled (.native owner (.key {physical := 2,logical := .tab,down := true}))).toOption
  let #[u,_,_] := fresh.steps.flatMap (·.output.records) | none
  let started ← step idle (.application (.submit fresh.machine.state 6 u "test_8" "x11:ab"))
  let _ ← write started 7 "GetNameOwner"
  let restored ← connected
  guard (restored.write?.isNone && restored.model.disconnected.isEmpty)
  let restart ← step restored (.application (.submit fresh.machine.state 6 u "test_9" "x11:ab"))
  let _ ← write restart 3 "GetNameOwner"

private def notification (r : R) (src : Source) (member : String) : Option Unit := do
  let s ← resolved r src
  let denied ← (Pump.step s (.application (.check r.machine.state 6))).toOption
  guard (denied.state.write?.isNone && denied.state.model.canStart && denied.messages.size == 1)
  let s ← step s (.application (.check r.machine.state 4))
  guard (s.model.firstByte r.machine.state 5 && !s.model.firstByte r.machine.state 6)
  let s ← write s 4 member peer
  let s ← step s (.read (← reply 4 "" [] ":1.99"))
  guard s.model.callPending
  let o ← (Pump.step s (.read (← reply 4 "" [] peer))).toOption
  let #[.notified who] := o.messages | none
  guard (who == owner && o.state.model.canStart && o.state.model.job.isNone)

private def forged (r : R) (src : Source) : Option Unit := do
  let .privileged t _ := src.2.request | none
  let (_,some unknown) := (Activation.State.initial.reserve 100).observe
    ⟨.pointer ⟨.down 1,⟨1,1⟩,{},none⟩,false⟩ | none
  let attempts : List Source := [(other,src.2),(owner,{src.2 with request := .privileged t (.openURI "https://other.org")}),
    (owner,⟨.openURI unknown uri,.privileged unknown (.openURI uri)⟩)]
  let s ← connected
  for attempt in attempts do
    let o ← (Pump.step s (.application (.submit r.machine.state 0 attempt "t"))).toOption
    let #[.denied _] := o.messages | none
    guard (o.state.model.job.isNone && o.state.write?.isNone)

/-- Drive a genuine keyboard activation through the multi-window runtime
and the D-Bus pump before inspecting desktop calls and cleanup. -/
def suite : Suite where
  name := "portal.dispatch"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "portal font" false
    let cfg : Runtime.Config UserActivation lim := {
      context := {fonts := .single face,constraints := .tight ⟨64,32⟩},target := {w := 64,h := 32}}
    let .ok boot := start app cfg | return ← expect "portal boot" false
    let raw := RawEvent.key {physical := 1,logical := .tab,down := true}
    let .ok r := send app boot (.native owner raw) | return ← expect "portal press" false
    let #[u,n,d] := r.steps.flatMap (·.output.records) | return ← expect "portal receipts" false
    let a ← expect "acknowledged URI match, first byte, early response" (link r u).isSome
    let b ← expect "expiry, window replacement and service loss" (delayed r u).isSome
    let c ← expect "checked notification addition" (notification r n "AddNotification").isSome
    let e ← expect "checked notification removal" (notification r d "RemoveNotification").isSome
    let f ← expect "forged owner, operation or serial" (forged r u).isSome
    let g ← expect "zero retries, partial suffix and late response after expiry" (partialLink r u).isSome
    return a+b+c+e+f+g

end Tests.Portal.Dispatch
