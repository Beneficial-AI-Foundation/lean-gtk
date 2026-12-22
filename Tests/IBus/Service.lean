import LeanGtk.Backend.IBus.Service
import Tests.Kit.Suite

/-! # IBus focus and ordered filtering (Plan.md §4.6 H-10, §4.9 X-6, §4.10) -/
namespace Tests.IBus.Service
open LeanGtk LeanGtk.DBus LeanGtk.IBus.Service

private def lim := {Limits.default with eventQueue := 7}
private def editor := TextInput.start (TextBuffer.empty lim)
private def owner : WindowRoster.Owner := ⟨.main,7⟩
private def node := Retained.ofNode ({kind := .textField,handlers.onChange := some id} :
  Node String) .root .unit #[]
private def target := Target.ofEditor owner node editor
private def peer := ":1.2"
private def path (i : Nat) := s!"/org/freedesktop/IBus/InputContext_{i}"
private def key : LeanGtk.IBus.Wire.Key := ⟨65,38,1⟩
private def str (s : String) := Wire.Value.atom (.string s)
private def member (d : Decision lim) : Option String := do
  let .send _ (.call c) ← d.commands.back? | none
  return c.member

private def ready : Option (State lim) := do
  let mut d ← (start lim "test").toOption
  -- Owner watch, GetNameOwner, six context signal subscriptions.
  for n in [1:9] do
    let #[.send tag request] := d.commands | none
    let i := n.toUInt32
    let event ← match request with
      | .subscribe rule => some (Session.Event.changed i rule true)
      | .resolve name => some (.owner i name peer)
      | _ => none
    d ← ((d.model.issued tag i).receive event).toOption
  guard (d.commands.isEmpty && !d.model.disabled)
  return d.model

private def answer (d : Decision lim) (i : UInt32) (sig := "") (args : List Wire.Value := []) :
    Option (Decision lim) := do
  let .send tag (.call call) ← d.commands.back? | none
  guard (call.destination == peer && !call.noReply)
  let fields := [Wire.Message.field 5 "u" (.atom (.uint32 i)),Wire.Message.field 7 "s" (str peer)]
  let m : Wire.Message := ⟨.little,2,1,70,Export.withSignature sig fields,args⟩
  let bytes ← (m.encode lim).toOption
  let msg ← (Wire.Message.decode lim bytes).toOption
  ((d.model.issued tag i).receive (.returned i msg)).toOption

private def opened (d : Decision lim) (n : Nat) : Option (Decision lim) := do
  guard (member d == some "CreateInputContext")
  let caps ← answer d 10 "o" [.atom (.objectPath (path n))]
  guard (member caps == some "SetCapabilities")
  let focus ← answer caps 11
  guard (member focus == some "FocusIn")
  answer focus 12

private def active : Option (State lim) := do
  let create ← ((← ready).application (.focus 1 target)).toOption
  return (← opened create 1).model

private def signal (s : State lim) (e : LeanGtk.IBus.Wire.Signal) (n := 1) (sender := peer) :
    Option (Decision lim) := do
  let (name,sig,args) ← (e.encode lim).toOption
  let fields := [Wire.Message.field 1 "o" (.atom (.objectPath (path n))),
    Wire.Message.field 2 "s" (str "org.freedesktop.IBus.InputContext"),Wire.Message.field 3 "s" (str name),
    Wire.Message.field 7 "s" (str sender)]
  let m : Wire.Message := ⟨.big,4,0,71,Export.withSignature sig fields,args⟩
  let msg ← (Wire.Message.decode lim (← (m.encode lim).toOption)).toOption
  (s.receive (.signal sender msg)).toOption

private def ordering : Bool := Id.run do
  let some s := active | return false
  let some t := s.focus | return false
  let .ok first := s.application (.key t 1 key) | return false
  let #[.send tag (.call a)] := first.commands | return false
  if a.member != "ProcessKeyEvent" || a.path != path 1 then return false
  let .ok second := (first.model.issued tag 13).application (.key t 2 {key with symbol := 66})
    | return false
  if !second.commands.isEmpty || second.model.held != 2 then return false
  let .ok late := second.model.receive (.returned 12 ⟨.little,2,0,44,[],[]⟩) | return false
  if !late.messages.isEmpty || late.model.outstanding != some 13 then return false
  let some next := answer {first with model := late.model} 13 "b" [.atom (.boolean false)]
    | return false
  if next.messages != #[.key t 1 .fallback] || member next != some "ProcessKeyEvent" then return false
  let some endState := answer next 14 "b" [.atom (.boolean true)] | return false
  let .ok dupe := endState.model.application (.key t 2 key) | return false
  return endState.messages == #[.key t 2 .handled] && endState.model.held == 0 &&
    dupe.commands.isEmpty && dupe.messages.isEmpty

private def composing : Bool := Id.run do
  let some s := active | return false
  let some t := s.focus | return false
  let some pre := signal s (.update ⟨⟨"é",[]⟩,2,true,none⟩) | return false
  let some hide := signal pre.model .hidePreedit | return false
  let some shown := signal hide.model .showPreedit | return false
  let some one := signal shown.model (.commit ⟨"é",[]⟩) | return false
  let some two := signal one.model (.commit ⟨"é",[]⟩) | return false
  let some other := signal two.model (.commit ⟨"ignored",[]⟩) 1 ":1.99" | return false
  let mut field := editor
  for d in [pre,hide,shown,one,two] do
    let #[.text f event] := d.messages | return false
    if f != t then return false
    let .ok next := field.step event | return false
    field := next
  return pre.messages == #[.text t (.preedit "é" 2)] && hide.messages == #[.text t .cancel] &&
    shown.messages == pre.messages && field.buffer.text == "éé" && field.composition.isNone &&
    field.history.length == 2 && other.messages.isEmpty

private def barriers : Bool := Id.run do
  let some s := active | return false
  let some t := s.focus | return false
  let .ok first := s.application (.key t 1 key) | return false
  let #[.send tag _] := first.commands | return false
  let .ok lost := (first.model.issued tag 15).application (.focus 2 none) | return false
  let #[.cancel 15,.send _ (.call out),.send _ (.call destroy)] := lost.commands | return false
  if out.member != "FocusOut" || !out.noReply || destroy.member != "Destroy" ||
      lost.messages != #[.key t 1 .discarded] then return false
  let .ok create := lost.model.application (.focus 3 target) | return false
  let some back := opened create 2 | return false
  let some current := back.model.focus | return false
  let some stale := signal back.model (.commit ⟨"wrong",[]⟩) 1 | return false
  let some fresh := signal back.model (.commit ⟨"right",[]⟩) 2 | return false
  let .ok oldKey := back.model.application (.key t 2 key) | return false
  let .ok oldReply := back.model.receive (.returned 15 ⟨.little,2,0,55,[],[]⟩) | return false
  return stale.messages.isEmpty && fresh.messages == #[.text current (.commit "right")] &&
    (Output.forFocus (some current) (.text t (.commit "wrong"))).isNone &&
    oldKey.commands.isEmpty && oldKey.messages == #[.key t 2 .discarded] &&
    oldReply.messages.isEmpty && current.generation == 3 && current.target == t.target

private def privacy : Bool := Id.run do
  let secret := {node with handlers.secretInput := some fun _ => "secret"}
  let role := {node with props.accessibilityRole := some .secureField}
  if (Target.ofEditor owner secret editor).isSome || (Target.ofEditor owner role editor).isSome ||
      (Target.ofEditor owner node {editor with secret := true}).isSome then return false
  let some s := ready | return false
  let .ok creating := s.application (.focus 1 target) | return false
  let #[.send tag _] := creating.commands | return false
  let .ok blocked := (creating.model.issued tag 10).application (.focus 2 none) | return false
  let some late := answer {creating with model := blocked.model} 10 "o" [.atom (.objectPath (path 1))]
    | return false
  let #[.send _ (.call c)] := late.commands | return false
  return c.member == "Destroy" && c.noReply && late.model.focus.isNone && late.messages.isEmpty

private def fallback : Bool := Id.run do
  let some s := active | return false
  let some t := s.focus | return false
  let .ok d := s.application (.key t 1 key) | return false
  let #[.send tag _] := d.commands | return false
  let waiting := d.model.issued tag 13
  let .ok q := waiting.application (.key t 2 key) | return false
  let .ok timeout := q.model.application (.timeout t 1) | return false
  let .ok failed := q.model.receive (.failed 13 ⟨.little,3,0,56,[],[]⟩) | return false
  let expected := #[Output.key t 1 .fallback,.key t 2 .fallback]
  if q.model.disconnected != expected || timeout.messages != expected || failed.messages != expected ||
      !timeout.model.disabled || !failed.model.disabled then return false
  let some forwarded := signal waiting (.forward key) | return false
  let some done := answer {d with model := forwarded.model} 13 "b" [.atom (.boolean false)]
    | return false
  let some sent := signal waiting (.commit ⟨"a",[]⟩) | return false
  let mut queued := q
  for i in [3:7] do
    let .ok next := queued.model.application (.key t i key) | return false
    queued := next
  return forwarded.messages == #[.forward t key] && done.messages == #[.key t 1 .handled] &&
    sent.model.disconnected == #[.key t 1 .handled] && queued.model.disabled &&
    queued.messages == (Array.range 6).map (fun i => Output.key t (i+1) .fallback)

private def ownerChange : Bool := Id.run do
  let some s := active | return false
  let some t := s.focus | return false
  let .ok d := s.application (.key t 1 key) | return false
  let #[.send tag _] := d.commands | return false
  let fields := [Wire.Message.field 1 "o" (.atom (.objectPath "/org/freedesktop/DBus")),
    Wire.Message.field 2 "s" (str Client.bus),Wire.Message.field 3 "s" (str "NameOwnerChanged"),
    Wire.Message.field 7 "s" (str Client.bus)]
  let m : Wire.Message := ⟨.little,4,0,1,Export.withSignature "sss" fields,
    [str "org.freedesktop.IBus",str peer,str ":1.99"]⟩
  let .ok gone := (d.model.issued tag 13).receive (.signal Client.bus m) | return false
  let .ok localKey := gone.model.application (.key t 2 key) | return false
  return gone.model.disabled && gone.messages == #[.key t 1 .fallback] &&
    localKey.commands.isEmpty && localKey.messages == #[.key t 2 .fallback]

/-- Drive pump decisions, issued serials and D-Bus signal bytes. -/
def suite : Suite where
  name := "ibus.service"
  run := do
    let a ← expect "one outstanding key and ordered replies" ordering
    let b ← expect "preedit, hide, show and repeated commit through TextInput" composing
    let c ← expect "late focus replies and context isolation" barriers
    let d ← expect "three secret markers and abandoned context" privacy
    let e ← expect "timeout, failure, EOF, forwarding and overflow" fallback
    let f ← expect "owner replacement forces local filtering" ownerChange
    return a+b+c+d+e+f

end Tests.IBus.Service
