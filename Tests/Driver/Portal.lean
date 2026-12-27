import LeanGtk.Driver.App
import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Optional desktop dispatch in the X11 loop (Plan.md §4.9–11, C-1) -/
namespace Tests.Driver.Portal
open LeanGtk LeanGtk.Driver LeanGtk.DBus LeanGtk.DBus.Wire LeanGtk.Headless.Multi

private abbrev Msg := Sum UserActivation Nat
private abbrev Model := LeanGtk.Portal.Dispatch.State Msg Empty .default
private abbrev S := Loop.State Model Unit Msg Empty Unit
private abbrev X := X11.Multi.State Unit Msg Empty Unit .default
private def owner : WindowRoster.Owner := ⟨.main,1⟩
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 90000000000
@[noinline] private def timeoutNs : Nat := 60000000000
private def app : Program Unit Msg Empty Unit where
  init := ((),[])
  update m _ := match m with
    | .inl t => ((),[.notify t {id := "n",title := "Hello"},.openURI t "https://example.org",
                        .removeNotification t "n"])
    | .inr _ => ((),[])
  scene _ := (Window "A" (Text "A")).addWindow (.named "b") "B" (Text "B")
  subscriptions _ := [.activated (fun _ t => .inl t)]

private def grant := Loop.portals Unit Msg Empty ⟨.path "/tmp/test-bus".toUTF8,none⟩ fun
  | .notified _ => some (.inr 1)
  | .denied _ => some (.inr 2)
  | .opened _ _ => some (.inr 3)
  | .dialog _ _ => some (.inr 4)

private def reply (i : UInt32) (value := "") (sender := Client.bus) : Option ByteArray :=
  let fields := [Message.field 5 "u" (.atom (.uint32 i)),Message.field 7 "s" (.atom (.string sender)),
                 Message.field 6 "s" (.atom (.string ":1.4"))]
  let sig := if value.isEmpty then "" else "s"
  let body := if value.isEmpty then [] else [Wire.Value.atom (.string value)]
  (Message.encode .default ⟨.little,2,1,91,Export.withSignature sig fields,body⟩).toOption

private def flush (s : S) (member := "") : Option S := do
  let (b,0) ← (← s.service).pump.write? | none
  unless member.isEmpty do
    let m ← (Message.decode .default b).toOption
    guard (Export.text m 3 == some member)
  return s.serviceStep (.written b.size) epoch

private def connected : Option S := do
  let b ← (Loop.start grant.config 1000 epoch grant.hooks).toOption
  let s ← flush {service := some b}
  let s ← flush (s.serviceStep (.read "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8) epoch)
  let s ← flush (s.serviceStep (.read (← reply 1 ":1.4")) epoch) "AddMatch"
  let s := s.serviceStep (.read (← reply 2)) epoch
  guard (← s.service).pump.model.canStart
  return s

private def check (s : S) (x : X) (entropy : ByteArray := .empty) : Option S := do
  guard ((s.plan x {} false epoch).timeoutMs == some 0)
  let .step (.application u) ← (s.work x {} (.decode 0) epoch).toOption | none
  guard (u.now == 0 && u.needsToken == !entropy.isEmpty)
  return s.serviceStep (.application {u with entropy}) epoch

private def first (x : X) (out : X11.Multi.Output Msg Empty) : Option S := do
  let held ← (← connected).sent out 1 none epoch |>.toOption
  guard (← held.service).queue.isEmpty
  let sent ← (held.sent out 1 none epoch).toOption
  guard ((← sent.service).queue.size == 3)
  let s ← flush (← check sent x) "GetNameOwner"
  guard ((← s.service).queue.size == 2 && !(s.work x {} (.decode 0) (epoch+timeoutNs)).isOk)
  let s := s.serviceStep (.read (← reply 3 ":1.8")) epoch
  let s ← check s x
  let .write _ 0 ← (s.work x {} (.decode 2) epoch).toOption | none
  return s

private def retry (s : S) (x replaced : X) : Option Unit := do
  let last := epoch + Limits.default.activationWindow
  guard (s.permit x {} last)
  let s := s.serviceStep (.written 0) last
  let .write _ 0 ← (s.work x {} (.decode 2) (last+1)).toOption | none
  guard (!s.permit x {} (last+1) && !s.permit replaced {} last)
  let .idle ← (s.work x {more := true} (.decode 2) last).toOption | none
  let lost := s.serviceStep .eof last
  guard (lost.service.isNone && lost.stats.busError.isSome && lost.notices.length == 3)
  for n in lost.notices do
    let .message o (.inr 2) := n | none
    guard (o == owner)
  let partialWrite := s.serviceStep (.written 1) last
  let .write _ 1 ← (partialWrite.work x {} (.decode 2) (last+1)).toOption | none
  return ()

private def uri (s : S) (x : X) (seed : UInt8) : Option String := do
  let s ← check s x ⟨Array.replicate 16 seed⟩
  let s ← flush s "GetNameOwner"
  let s ← check (s.serviceStep (.read (← reply 5 ":1.8")) epoch) x
  let s ← flush s "AddMatch"
  let s ← check (s.serviceStep (.read (← reply 6)) epoch) x
  guard (s.permit x {} epoch)
  let _ ← flush s "OpenURI"
  return (← (← s.service).pump.model.job).peer.handleToken

private def route (s : S) (x : X) : Option Unit := do
  let s ← flush s "AddNotification"
  let s := s.serviceStep (.read (← reply 4 "" ":1.8")) epoch
  let (s,.clock _) := s.next x {} epoch | none
  let (s,.service o (.inr 1)) := s.next x {} epoch | none
  guard (o == owner)
  let bad ← check s x ⟨Array.replicate 15 9⟩
  guard (bad.service.isNone && bad.stats.busError.isSome && bad.notices.length == 2)
  guard ((← uri s x 0) != (← uri s x 255))

private def scenario (face : Face .default) : Option Unit := do
  let cfg : Runtime.Config Msg .default := {
    context := {fonts := .single face,constraints := .tight ⟨64,32⟩},target := {w := 64,h := 32}}
  let boot ← (start app cfg).toOption
  let raw := RawEvent.key {physical := 1,logical := .tab,down := true}
  let r ← (send app boot (.native owner raw)).toOption
  let closed ← (send app r (.native owner (.window .closed))).toOption
  let replaced ← (send app closed (.reopen .main)).toOption
  let (x,_) ← (X11.Multi.start app {startup := {title := "",size := ⟨64,32⟩},fonts := .single face}).toOption
  let x := {x with epoch,runtime := some r.machine}
  let s ← first x {display := ⟨#[1,2]⟩,outputs := r.steps.map (·.output)}
  retry s x {x with runtime := some replaced.machine}
  route s x

/-- Run the scheduler across a real activation with a nonzero host epoch. -/
def suite : Suite where
  name := "driver.portal"
  run := do
    let .ok face := Face.parse .default FontAsset.interRegular.bytes | return ← expect "portal font" false
    expect "ordered capture, retry, replacement, loss, delivery and handle entropy" (scenario face).isSome

end Tests.Driver.Portal
