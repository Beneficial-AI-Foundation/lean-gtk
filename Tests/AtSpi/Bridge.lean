import LeanGtk.Backend.AtSpi.Bridge
import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # AT-SPI registration, publication and action delivery (Plan.md §4.9, §4.10) -/
namespace Tests.AtSpi.Bridge
open LeanGtk LeanGtk.AtSpi LeanGtk.AtSpi.Bridge LeanGtk.DBus

private def lim := Limits.default
private def client := ":1.4"
private def daemon := ":1.8"
private def caller := ":1.6"
private def cfg : Config := {
  name := "Test",address := ⟨.path "/tmp/unused".toUTF8,none⟩
  options.authorizeAction := fun who _ => who == caller }
private abbrev P := Pump.State Bridge.State (Windows.State Nat Nat lim) (Driver.Notice Nat) lim
private def str (s : String) := Wire.Value.atom (.string s)
private def hdr (k : UInt8) (s : String) := Wire.Message.field k "s" (str s)
private def dest (sender : String) := [hdr 7 sender,hdr 6 client]
private def fields (sender path iface member : String) :=
  [Wire.Message.field 1 "o" (.atom (.objectPath path)),hdr 2 iface,hdr 3 member] ++ dest sender

private def reply (serial : UInt32) (sig : String) (body : List Wire.Value)
    (peer := Client.bus) : Wire.Message :=
  let fs := Wire.Message.field 5 "u" (.atom (.uint32 serial)) :: dest peer
  ⟨.little,2,1,45,Export.withSignature sig fs,body⟩

private def call (who path iface name tag : String) (body : List Wire.Value) : Wire.Message :=
  ⟨.big,1,0,43,Export.withSignature tag (fields who path iface name),body⟩

private def setId (who : String) :=
  call who root properties "Set" "ssv" [str application,str "Id",.variant "i" (.atom (.int32 23))]

private def get (p iface name : String) :=
  call caller p properties "Get" "ss" [str iface,str name]

private def flush (s : P) : Option P := do
  let (b,i) ← s.write?
  return (← (Pump.step s (.written (b.size-i))).toOption).state

private def wire (s : P) (m : Wire.Message) : Option P := do
  let bytes ← (m.encode lim).toOption
  return (← (Pump.step s (.read bytes)).toOption).state

private def sent (s : P) : Option Wire.Message := do
  let some (b,0) := s.write? | none
  (Wire.Message.decode lim b).toOption

private def registering : Option (P × UInt32) := do
  let start ← (Pump.start lim (pump cfg) 1000).toOption
  let auth := "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8
  let hello ← (Pump.step (← flush start) (.read auth)).toOption
  let subscribed ← wire (← flush hello.state) (reply 1 "s" [str client])
  let add ← sent subscribed
  guard (Export.text add 3 == some "AddMatch")
  let resolving ← wire (← flush subscribed) (reply add.serial "" [])
  let lookup ← sent resolving
  guard (Export.text lookup 3 == some "GetNameOwner")
  let embedding ← wire (← flush resolving) (reply lookup.serial "s" [str daemon])
  let embed ← sent embedding
  guard (Export.text embed 6 == some daemon && Export.text embed 3 == some "Embed" &&
    Export.text embed 2 == some "org.a11y.atspi.Socket" &&
    Wire.Value.sameList embed.body [reference client root])
  return (← flush embedding,embed.serial)

private def change (new : String) : Wire.Message :=
  let fs := fields Client.bus "/org/freedesktop/DBus" Client.bus "NameOwnerChanged"
  ⟨.little,4,0,12,Export.withSignature "sss" fs,[str registry,str daemon,str new]⟩

private def handshake : Bool := Id.run do
  let some (s,serial) := registering | return false
  let some forged := wire s (setId caller) | return false
  if forged.model.appId != -1 || (sent forged).map (·.kind) != some 3 then return false
  let some s := flush forged | return false
  let some assigned := wire s (setId daemon) | return false
  if assigned.model.appId != 23 || (sent assigned).map (·.kind) != some 2 then return false
  let some s := flush assigned | return false
  let some live := wire s (reply serial "(so)" [reference daemon root] daemon) | return false
  let some event := sent live | return false
  if Export.text event 2 != some objectEvents || Export.text event 3 != some "PropertyChange" ||
      Export.text event 8 != some "siiva{sv}" then return false
  let some s := flush live | return false
  let some queried := wire s (get root accessible "Parent") | return false
  let some response := sent queried | return false
  if !Wire.Value.sameList response.body [.variant "(so)" (reference daemon root)] then return false
  let some s := flush queried | return false
  let some lost := wire s (change "") | return false
  return lost.model.appId == -1 && lost.model.peer.isNone && lost.model.desktop.isNone

private def replacement : Bool := Id.run do
  let some (s,serial) := registering | return false
  let some swap := wire s (change ":1.9") | return false
  let some new := sent swap | return false
  if new.serial == serial || Export.text new 6 != some ":1.9" then return false
  let some s := flush swap | return false
  let some late := wire s (reply serial "(so)" [reference daemon root] daemon) | return false
  if late.model.desktop.isSome || late.write?.isSome then return false
  let some rejected := wire late (setId daemon) | return false
  return rejected.model.appId == -1 && (sent rejected).map (·.kind) == some 3

private abbrev Cfg := Runtime.Config Nat lim
private def program : Program Nat Nat Empty Unit where
  init := (0,[])
  update n _ := (n,[])
  scene n := Window "Test" (if n == 1 then Text "Other" else Button "Press" 1)

private def secretProgram : Program Nat Nat Empty Unit where
  init := (0,[])
  update n _ := (n,[])
  scene n := Window "Password" (SecureField "Key" ⟨if n == 0 then "secret" else "hunter",String.length⟩)

private def published (config : Config) (state : Windows.State Nat Nat lim) :
    Result (Decision Nat) := do
  let d ← start (μ := Nat) lim config client
  d.model.publish config state

private def dispatch (s : Bridge.State) (path iface name sig : String) (args : List Wire.Value)
    (who := caller) : Option (WindowRoster.Owner × Windows.Assist) := do
  let table ← (Export.build lim (← (s.methods lim cfg).toOption)).toOption
  let m := call who path iface name sig args
  let raw ← (m.encode lim).toOption
  let msg ← (Wire.Message.decode lim raw).toOption
  let code ← (table.route who msg).action
  let d ← (s.receive (μ := Nat) lim cfg (.action code who msg)).toOption
  let #[.assist owner request] := d.messages | none
  return (owner,request)

private def actions (config : Cfg) : Bool := Id.run do
  let .ok boot := Headless.Multi.start program config | return false
  let .ok d := published cfg boot.machine.state | return false
  let some snap := d.model.snapshot | return false
  let some obj := snap.objects.find? (·.target.any fun (_,e) => e.role == .button) | return false
  let args := [Wire.Value.atom (.int32 0)]
  if (dispatch d.model obj.path action "DoAction" "i" args ":1.99").isSome then return false
  let some (o,r) := dispatch d.model obj.path action "DoAction" "i" args | return false
  let some (_,f) := dispatch d.model obj.path component "GrabFocus" "" [] | return false
  let .ok focused := Headless.Multi.send program boot (.assist o f) | return false
  let some w := focused.machine.state.windows[o]? | return false
  if w.host.route.focus != some f.expected.id then return false
  let .ok switched := Headless.Multi.send program boot (.assist o r) | return false
  if switched.machine.state.model != 1 then return false
  let .ok restored := Headless.Multi.send program switched (.service o 2) | return false
  -- Omit the middle publication. Same window, same node ID, same props,
  -- new lifetime: neither the old queued action nor its path can be reused.
  let .ok again := d.model.publish cfg restored.machine.state | return false
  let some current := again.model.snapshot | return false
  let some fresh := current.path? o r.expected.id | return false
  if fresh == obj.path then return false
  let .ok stayed := Headless.Multi.send program restored (.assist o r) | return false
  let some (_,newRequest) := dispatch again.model fresh action "DoAction" "i" args | return false
  let .ok done := Headless.Multi.send program stayed (.assist o newRequest) | return false
  return stayed.machine.state.model == 2 && done.machine.state.model == 1 &&
    w.host.route.activation.issued == 0

private def masking (config : Cfg) : Bool := Id.run do
  let .ok boot := Headless.Multi.start secretProgram config | return false
  let .ok d := published cfg boot.machine.state | return false
  let some snap := d.model.snapshot | return false
  let some obj := snap.objects.find? (·.target.any fun (_,e) => e.role == .secureField) | return false
  let some (o,e) := obj.target | return false
  if obj.accessibleId != obj.path || e.value != some "••••••" then return false
  -- EDITABLE for its user, although no request can set the value.
  if (AtSpi.states e).1 &&& 128 != 128 || e.actions.contains .setValue then return false
  let .ok methods := d.model.methods lim cfg | return false
  let .ok table := Export.build lim methods | return false
  let req := call caller obj.path AtSpi.text "GetText" "ii" [.atom (.int32 0),.atom (.int32 (-1))]
  let some response := (table.route caller req).reply | return false
  if !Wire.Value.sameList response.body [str "••••••"] then return false
  let .ok changed := Headless.Multi.send secretProgram boot (.service o 1) | return false
  let .ok next := d.model.publish cfg changed.machine.state | return false
  let #[.expose _] := next.commands | return false
  return true

private def privateMode (config : Cfg) : Bool := Id.run do
  let .ok boot := Headless.Multi.start program config | return false
  let privateCfg := {cfg with mode := .privateBus "org.leangtk.Gallery" true}
  let .ok d := published privateCfg boot.machine.state | return false
  let some snap := d.model.snapshot | return false
  let some obj := snap.objects[1]? | return false
  let some (_,e) := obj.target | return false
  let some (.send _ (.call claim)) := d.commands.back? | return false
  let some (Pump.Command.send _ (.signal p iface member sig args _)) := d.commands[1]? | return false
  let fs := fields client p iface member
  let msg : Wire.Message := ⟨.little,4,0,23,Export.withSignature sig fs,args⟩
  let .ok bytes := msg.encode lim | return false
  let .ok decoded := Wire.Message.decode lim bytes | return false
  return claim.member == "RequestName" && claim.destination == Client.bus &&
    obj.accessibleId == parityId e.id && sig == "siiva{sv}" && p == root &&
    Export.text decoded 3 == some "ChildrenChanged" &&
    Wire.Value.sameList decoded.body [str "add",.atom (.int32 0),.atom (.int32 0),
      .variant "(so)" (reference client obj.path),.dict []]

private def eventDelta : Bool := Id.run do
  let o : WindowRoster.Owner := ⟨.main,1⟩
  let e : A11y.Entry := {
    id := ⟨.root,.textField,none⟩,name := "before",value := some "α",role := .textField
    bounds := ⟨0,0,100,10⟩,visibleBounds := ⟨0,0,100,10⟩,actions := [.focus],children := #[]
    checked := none,expanded := none,hidden := false,disabled := false,focused := false }
  let n := {e with
    name := "after",value := some "µ😀",bounds.x0 := -1,focused := true}
  let .ok a := build lim client "Test" [(o,⟨e.id,[e]⟩)] | return false
  let .ok b := build lim client "Test" [(o,⟨e.id,[n]⟩)] (some a) | return false
  let .ok changes := events lim {} a b | return false
  if (events {lim with eventQueue := 4} {} a b).isOk then return false
  let mut seen := #[]
  for cmd in changes do
    let .send _ (.signal p iface member sig args _) := cmd | return false
    let fs := fields client p iface member
    let msg : Wire.Message := ⟨.little,4,0,10,Export.withSignature sig fs,args⟩
    let .ok bytes := msg.encode lim | return false
    let .ok out := Wire.Message.decode lim bytes | return false
    let [.atom (.string detail),.atom (.int32 x),.atom (.int32 y),.variant tag _,.dict []] := out.body
      | return false
    if a.path? o e.id != some p || sig != "siiva{sv}" then return false
    seen := seen.push (member,detail,x,y,tag)
  return seen == #[("PropertyChange","accessible-name",0,0,"s"),
    ("BoundsChanged","",0,0,"(iiii)"),("StateChanged","focused",1,0,"i"),
    ("TextChanged","delete",0,1,"s"),("TextChanged","insert",0,2,"s")]

/-- Registration bytes, headless publications and actions taken through
the same Windows API as the multi-window X11 driver. -/
def suite : Suite where
  name := "atspi.bridge"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "bridge font" false
    let config : Cfg := {
      context := {fonts := .single face,constraints := .tight ⟨160,64⟩},target := {w := 160,h := 64} }
    let a ← expect "registry watch, Embed, Set Id, parent and loss" handshake
    let b ← expect "registry replacement and stale callback" replacement
    let c ← expect "assistive activation, focus and coalesced node lifetime" (actions config)
    let d ← expect "ordinary bus exports mask secrets and suppress equal-length changes" (masking config)
    let e ← expect "private parity and event bytes" (privateMode config)
    let f ← expect "name, bounds, focus, scalar text changes and overflow" eventDelta
    return a+b+c+d+e+f

end Tests.AtSpi.Bridge
