import LeanGtk.Backend.X11.InputMethod
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # Physical X11 keys through an authenticated IBus pump (Plan.md §4.6 H-10, §4.9 X-6, §4.10) -/
namespace Tests.X11.InputMethod
open LeanGtk LeanGtk.X11 LeanGtk.X11.InputMethod
open LeanGtk.DBus.Wire (Message)
open WindowRoster (Owner)

private abbrev S := InputMethod.State .default
private abbrev Msg := Sum String String
private abbrev Machine := Windows.Machine (String × String) Msg Empty Unit .default
private abbrev Event := Windows.Input Msg Unit
private def app : Program (String × String) Msg Empty Unit where
  init := (("",""),[])
  update msg m := match msg with
    | .inl value => ((value,m.2),[])
    | .inr value => ((m.1,value),[])
  scene m := Window "two fields" (VStack do
    TextField "Public" ⟨m.1,.inl⟩
    SecureField "Private" ⟨m.2,.inr⟩)

private def dispatch (m : Machine) (e : Event) : Option Machine := do
  let (m,out) ← (Windows.step app m e).toOption
  guard (!m.busy && out.errors.isEmpty)
  return m

private def path := "/org/freedesktop/IBus/InputContext_1"
private def peer := ":1.2"
private def str (s : String) := DBus.Wire.Value.atom (.string s)

private def flush (s : S) : Option S := do
  let (bytes,offset) ← s.write?
  let n := bytes.size-offset
  let mid := s.step 1 (.written (n/2))
  guard (mid.write? == some (bytes,offset+n/2))
  let done := mid.step 1 (.written (n-n/2))
  guard (!done.retired && done.write?.isNone)
  return done

private def reply (s : S) (sender : String) (serial : UInt32)
    (sig := "") (args : List DBus.Wire.Value := []) : Option S := do
  let fields := [Message.field 5 "u" (.atom (.uint32 serial)),Message.field 7 "s" (str sender),
    Message.field 6 "s" (str ":1.4")]
  let bytes ← (Message.encode .default ⟨.little,2,1,serial+30,
    DBus.Export.withSignature sig fields,args⟩).toOption
  let next := s.step 1 (.read bytes)
  guard (!next.retired)
  return next

private def request (s : S) (member : String) : Option Message := do
  let (b,0) ← s.write? | none
  let m ← (Message.decode .default b).toOption
  guard (DBus.Export.text m 3 == some member)
  return m

private def answer (s : S) (member : String) (sig := "") (args : List DBus.Wire.Value := []) :
    Option S := do
  let m ← request s member
  let sender ← DBus.Export.text m 6
  reply (← flush s) sender m.serial sig args

private def signal (s : S) (event : IBus.Wire.Signal) : Option S := do
  let (name,sig,body) ← (event.encode .default).toOption
  let fields := [Message.field 1 "o" (.atom (.objectPath path)),
    Message.field 2 "s" (str IBus.Wire.inputContext),Message.field 3 "s" (str name),
    Message.field 7 "s" (str peer),Message.field 6 "s" (str ":1.4")]
  let bytes ← (Message.encode .default ⟨.little,4,0,98,DBus.Export.withSignature sig fields,body⟩).toOption
  let next := s.step 2 (.read bytes)
  guard (!next.retired)
  return next

private def init : Option S :=
  (start .default ⟨.path "/tmp/ibus".toUTF8,none⟩ "tests" 1000 0 10).toOption

private def ready (m : Machine) (o : Owner) : Option S := do
  let auth ← flush (← init)
  let hello ← flush (auth.step 1 (.read "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8))
  let watch ← reply hello DBus.Client.bus 1 "s" [str ":1.4"]
  let resolve ← answer watch "AddMatch"
  let mut next ← answer resolve "GetNameOwner" "s" [str peer]
  for _ in [:6] do next ← answer next "AddMatch"
  next := (next.observe o (.window (.focus true))).sync m.state
  guard (next.immediate 1)
  let caps ← answer (next.step 1 .pump) "CreateInputContext" "o" [.atom (.objectPath path)]
  let focus ← answer caps "SetCapabilities"
  answer focus "FocusIn"

-- Actual 32-byte KeyPress/KeyRelease events. The test map has only
-- one group, a shifted A, Tab and a local Multi_key starter.
private def packet (o : Owner) (code : UInt8 := 38) (down := true) (sent := false) :
    Option InputMethod.Key := do
  let typ : UInt8 := (if down then 2 else 3) + (if sent then 128 else 0)
  let state : UInt8 := if code == 38 then 1 else 0
  let bytes : ByteArray := ⟨#[typ,code,3,0,10,0,0,0,1,0,0,0,22,0,0,0] ++
    Array.replicate 12 0 ++ #[state,0,1,0]⟩
  let e ← (Wire.ServerEvent.decode .default bytes).toOption
  let k ← Keymap.create 38 40 2 #[97,65,0xff09,0,0xff20,0] 0 {}
  let h : Ids.Handle := ⟨22,.window,2⟩
  capture .default o {window := h,keymap := some k} (.window h 3 e) fun _ c flags =>
    if c == 38 then some (if flags &&& 1 == 1 then 65 else 97)
    else some (if c == 39 then 0xff09 else 0xff20)

private def offer (s : S) (m : Machine) (o : Owner) (code : UInt8 := 38) (down := true) :
    Option S := do
  let (s,.held) := s.filter m.state 2 (packet o code down) | none
  let call ← request s "ProcessKeyEvent"
  let [.atom (.uint32 symbol),.atom (.uint32 physical),.atom (.uint32 flags)] := call.body | none
  guard (DBus.Export.text call 6 == some peer && DBus.Export.text call 1 == some path)
  guard (physical == code.toUInt32-8 && symbol == (if code == 38 then 65 else 0xff09))
  guard (flags == (if code == 38 then 1 else 0) + (if down then 0 else 0x40000000))
  return s

private def drain (s : S) (m : Machine) : S × Option Event := s.drain m.state

private def localPair (s : S) (m : Machine) (o : Owner) : Option Unit := do
  let (s,some (.native owner (.key key))) := drain s m | none
  guard (o == owner && key.down && key.physical == 38 && key.logical == .character 'A')
  let mid ← dispatch m (.native owner (.key key))
  let (last,some (.native target (.text (.commit "A")))) := drain s mid | none
  let done ← dispatch mid (.native target (.text (.commit "A")))
  guard (done.state.model == ("A","") && target == o && !last.blocked && (drain last done).2.isNone)

private def fallback (s : S) (m : Machine) (o : Owner) : Option Unit := do
  guard ((packet o 38 true true).isNone && (packet o 40).isNone)
  let key ← offer s m o
  guard (key.blocked && key.wakeAt == some 12 && !key.immediate 11 && key.immediate 12)
  localPair (key.step 12 .pump) m o
  localPair (key.step 13 (.written 1)) m o
  let refocused := (s.observe o (.window (.focus false))).observe o (.window (.focus true))
  let (paused,.retry) := refocused.filter m.state 2 (packet o) | none
  let (later,.retry) := paused.filter m.state 7 (packet o) | none
  guard (later.wakeAt == some 12 && (later.step 12 .pump).retired)
  let waiting ← flush key
  localPair (waiting.step 12 .pump) m o
  localPair ((waiting.step 3 .eof).step 3 .pump) m o
  localPair (key.step 3 (.written 9999999)) m o
  let refused ← answer key "ProcessKeyEvent" "b" [.atom (.boolean false)]
  localPair refused m o
  let (released,_) := drain refused m
  let blurred := (released.observe o (.window (.focus false))).observe o (.window (.focus true))
  guard ((drain blurred m).2.isNone && !blurred.blocked)
  let other := {o with birth := o.birth+1}
  guard ((s.filter m.state 2 (packet other)).2 == .bypass)
  let stale := (key.observe other (.window (.focus true))).sync m.state
  guard (!stale.blocked && (drain (stale.step 12 .pump) m).2.isNone)

private def secret (s : S) (m : Machine) (o : Owner) : Option Unit := do
  let tab ← offer s m o 39
  guard ((tab.filter m.state 3 (packet o)).2 == .retry)
  let unhandled ← answer tab "ProcessKeyEvent" "b" [.atom (.boolean false)]
  let (next,some event) := drain unhandled m | none
  let secret ← dispatch m event
  let w ← secret.state.windows[o]?
  guard ((← w.host.route.editor).input.secret)
  let (localOnly,.bypass) := next.filter secret.state 4 (packet o) | none
  guard (localOnly.write?.isNone && !localOnly.blocked && localOnly.immediate 4)
  let ignored ← signal localOnly (.commit ⟨"bad",[]⟩)
  guard ((drain ignored secret).2.isNone && (localOnly.filter secret.state 5 (packet o 38 false)).2 == .bypass)

private def edits (s : S) (m : Machine) (o : Owner) : Option Unit := do
  let key ← offer s m o
  let waiting ← flush key
  let pre ← signal waiting (.update ⟨⟨"a",[]⟩,1,true,none⟩)
  let (s,some e) := drain pre m | none
  let shown ← dispatch m e
  let overlay ← shown.state.windows[o]?
  guard (shown.state.model == ("","") && (← overlay.host.route.editor).input.composition.isSome)
  let commit ← signal s (.commit ⟨"á",[]⟩)
  let (s,some event) := drain commit shown | none
  let done ← dispatch shown event
  let before ← m.state.windows[o]?
  let after ← done.state.windows[o]?
  guard (done.state.model == ("á","") && after.host.route.activation.issued == before.host.route.activation.issued)
  let (timed,noKey) := drain (s.step 12 .pump) done
  guard (noKey.isNone && !timed.blocked)
  let call ← request key "ProcessKeyEvent"
  let handled ← reply s peer call.serial "b" [.atom (.boolean true)]
  let (next,none) := drain handled done | none
  let release ← offer next done o 38 false
  let accepted ← answer release "ProcessKeyEvent" "b" [.atom (.boolean true)]
  guard ((drain accepted done).2.isNone)
  let forward ← signal waiting (.forward ⟨65,30,1⟩)
  let (s,some (.native owner (.text (.commit "A")))) := drain forward m | none
  let completed ← reply s peer call.serial "b" [.atom (.boolean false)]
  let (last,none) := drain completed m | none
  guard (o == owner && !last.blocked)
  let control ← signal waiting (.forward ⟨0xff0d,28,0⟩)
  guard ((drain control m).2.isNone)

/-- Real final wire frames, the shared-model runtime and a two-field tab boundary. -/
def suite : Suite where
  name := "x11.input-method"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "IBus font" false
    let cfg : Runtime.Config Msg .default := {
      context := {fonts := .single face,constraints := .tight ⟨160,96⟩}
      target := {w := 160,h := 96}}
    let .ok (m,_) := Windows.start app cfg | return ← expect "IBus startup" false
    let some o := m.state.roster.owners.head? | return ← expect "IBus window" false
    let some tab := packet o 39 | return ← expect "X11 packet" false
    let some m := dispatch m (.native o (.key tab.native.key)) | return ← expect "Tab" false
    let some s := ready m o | return ← expect "IBus handshake and focus" false
    let a ← expect "deadlines, EOF, failures, exactly-once fallback" (fallback s m o).isSome
    let b ← expect "Tab before a secret field, no speculative filtering" (secret s m o).isSome
    let c ← expect "preedit, commit, release and synthetic forwarding" (edits s m o).isSome
    return a+b+c

end Tests.X11.InputMethod
