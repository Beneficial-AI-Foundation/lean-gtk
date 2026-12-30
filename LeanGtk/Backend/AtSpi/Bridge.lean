import LeanGtk.Backend.AtSpi.Interfaces
import LeanGtk.Backend.X11.Loop

/-! # Live AT-SPI application bridge (Plan.md §3.4, §4.9, §4.10)

The caller supplies an already selected Unix bus, never an ambient address.
See [Application](https://github.com/GNOME/at-spi2-core/blob/main/xml/Application.xml),
[Socket](https://github.com/GNOME/at-spi2-core/blob/main/xml/Socket.xml) and
[Event](https://github.com/GNOME/at-spi2-core/blob/main/xml/Event.xml).
The registry removes a disconnected application automatically. On registry
replacement invalidate the desktop parent, assigned Id and pending Embed
before registering with the new peer. Private tests instead request a name
on an isolated message bus. Neither mode offers a peer-to-peer socket.

Object signals describe consecutive *published* snapshots. They carry no
new authority. A skipped intermediate frame may still retire a node: its
runtime birth frame participates in path continuity and action delivery.
-/
namespace LeanGtk.AtSpi.Bridge
open DBus WindowRoster

/-- Registry mode watches the standard service on the granted accessibility
bus. Private mode is only for isolated test daemons. Enabling parity IDs
there reveals raw retained keys to readers of AccessibleId. -/
inductive Mode where
  | registry
  | privateBus (name : String) (parityIds : Bool := false)
  deriving DecidableEq, Repr

/-- Choose a trusted local endpoint. Its readers can inspect all public
presentation data. Write operations require a separate authorization policy. -/
structure Config where
  address : Address
  name : String
  mode : Mode := .registry
  options : AtSpi.Options := {}

/-- Registry's standard bus name. -/
def registry := "org.a11y.atspi.Registry"
/-- Interface implemented only on the synthetic application object. -/
def application := "org.a11y.atspi.Application"
/-- Events are emitted on the object path that changed. -/
def objectEvents := "org.a11y.atspi.Event.Object"

private def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩
private def idAction : UInt32 := 0x41550001
private def str (s : String) := Wire.Value.atom (.string s)
private def int (i : Int32) := Wire.Value.atom (.int32 i)
private def word (u : UInt32) := Wire.Value.atom (.uint32 u)
private def bad (s : String) := Error.protocol "AT-SPI" s

private inductive Pending where
  | watch | resolve | embed | claim

/-- The service never retains closures over historical window presentations.
All current routes refer to the last successfully installed snapshot. -/
structure State where
  private mk ::
  snapshot : Option Snapshot := none
  peer : Option String := none
  desktop : Option (String × String) := none
  appId : Int32 := -1
  private pending : Option Pending := none
  private serial : UInt32 := 0

private def applicationAPI (s : State) : Interface :=
  let write := fun caller v => Id.run do
    if s.peer != some caller then
      return Export.Answer.failed "org.freedesktop.DBus.Error.AccessDenied" "Expected registry"
    let .atom (.int32 _) := v
      | return Export.Answer.failed "org.freedesktop.DBus.Error.InvalidArgs" "Expected integer"
    return Export.Answer.returned [] (some idAction)
  {name := application
   props := [⟨"ToolkitName","s",str "LeanGtk",none⟩,
             ⟨"Version","s",str versionString,none⟩,
             ⟨"ToolkitVersion","s",str versionString,none⟩,
             ⟨"AtspiVersion","s",str "2.1",none⟩,
             ⟨"InterfaceVersion","u",word 1,none⟩,
             ⟨"Id","i",int s.appId,some write⟩]
   methods := [
     ⟨root,application,"GetLocale","u","s",fun _ _ => .returned [str "C"]⟩,
     ⟨root,application,"GetApplicationBusAddress","","s",fun _ _ => .returned [str ""]⟩]}

/-- Build the complete route set from one immutable state. -/
def State.methods (s : State) (lim : Limits) (cfg : Config) : Result (List Export.Method) := do
  let some snap := s.snapshot | throw (bad "missing snapshot")
  let extra := snap.interfaces lim cfg.options
  snap.methodsWithParent s.desktop lim fun o =>
    if o.path == root then [applicationAPI s] else extra o

private def emit (path member detail : String) (a b : Int32) (tag : String)
    (v : Wire.Value) : Pump.Command :=
  .send 0 (.signal path objectEvents member "siiva{sv}"
    [str detail,int a,int b,.variant tag v,.dict []])

private def changed (path state : String) (on : Bool) :=
  emit path "StateChanged" state (if on then 1 else 0) 0 "i" (int 0)

private def property (path name tag : String) (v : Wire.Value) :=
  emit path "PropertyChange" name 0 0 tag v

private def changes (opt : AtSpi.Options) (path : String) (owner : Owner)
    (a b : A11y.Entry) : Result (Array Pump.Command) := do
  let mut out := #[]
  if a.name != b.name then out := out.push (property path "accessible-name" "s" (str b.name))
  if a.role != b.role then out := out.push (property path "accessible-role" "u" (word (role b.role).1))
  if a.bounds != b.bounds then
    let some rect := windowExtents b.bounds | throw (bad "bounds exceed signed coordinates")
    out := out.push (emit path "BoundsChanged" "" 0 0 "(iiii)" rect)
  if a.visibleBounds != b.visibleBounds || a.actions != b.actions then
    out := out.push (emit path "VisibleDataChanged" "" 0 0 "i" (int 0))
  let (x,y) := states a
  let (u,v) := states b
  for (bit,name) in [(4,"checked"),(5,"collapsed"),(7,"editable"),(8,"enabled"),
      (9,"expandable"),(10,"expanded"),(11,"focusable"),(12,"focused"),
      (24,"sensitive"),(25,"showing"),(30,"visible"),(41,"checkable")] do
    let flag := (1 : UInt32) <<< (bit%32).toUInt32
    let (before,after) := if bit < 32 then (x,u) else (y,v)
    if (before &&& flag) != (after &&& flag) then
      out := out.push (changed path name (after &&& flag != 0))
  if a.value != b.value then
    if let some bits := currentValueBits opt owner b then
      out := out.push (property path "accessible-value" "d" (.atom (.double bits)))
    else if [A11y.Role.textField,.staticText,.heading,.secureField].contains b.role then
      for (detail,old) in [("delete",a.value),("insert",b.value)] do
        let s := old.getD ""
        if s.length > 0x7fffffff then throw (bad "text length exceeds signed offsets")
        unless s.isEmpty do out := out.push (emit path "TextChanged" detail 0 s.length.toInt32 "s" (str s))
    else out := out.push (emit path "VisibleDataChanged" "" 0 0 "i" (int 0))
  return out

private def byPath (s : Snapshot) : Std.TreeMap String Object :=
  s.objects.foldl (fun map obj => map.insert obj.path obj) ∅

/-- Child removals descend by old index and additions ascend by new index,
so a client can update the same array in place even after a reorder.
New subtrees are discoverable through GetChildren on their added root. -/
def events (lim : Limits) (opt : AtSpi.Options) (old next : Snapshot) :
    Result (Array Pump.Command) := do
  if old.bus != next.bus then throw (bad "cross-connection delta")
  let previous := byPath old
  let current := byPath next
  let mut out := #[]
  for o in old.objects do
    if !current.contains o.path then
      lim.check .eventQueue (out.size+1)
      out := out.push (changed o.path "defunct" true)
  for o in next.objects do
    let some prev := previous[o.path]? | continue
    for j in [:prev.children.size] do
      let i := prev.children.size-j-1
      if let some child := prev.children[i]? then
        if o.children[i]? != some child then
          lim.check .eventQueue (out.size+1)
          out := out.push (emit o.path "ChildrenChanged" "remove" i.toInt32 0 "(so)" (reference old.bus child))
    for child in o.children, i in [:o.children.size] do
      if prev.children[i]? != some child then
        lim.check .eventQueue (out.size+1)
        out := out.push (emit o.path "ChildrenChanged" "add" i.toInt32 0 "(so)" (reference next.bus child))
    if let (some (_,a),some (owner,b)) := (prev.target,o.target) then
      let batch ← changes opt o.path owner a b
      lim.check .eventQueue (out.size+batch.size)
      out := out ++ batch
  return out

/-- Only pure application state crosses this service boundary. -/
abbrev Decision (μ : Type) := Pump.Decision State (Driver.Notice μ)

variable {σ μ : Type}

private def install (lim : Limits) (cfg : Config) (s : State)
    (before : Array Pump.Command := #[]) (after : Array Pump.Command := #[]) :
    Result (Decision μ) := do
  lim.check .eventQueue (before.size+after.size+1)
  let methods ← s.methods lim cfg
  return {model := s,commands := before.push (.expose methods) ++ after}

private def privateIds : Mode → Bool
  | .registry => false
  | .privateBus _ parity => parity

/-- Export the application root before the registry can call back. Private
name acquisition waits for the first window snapshot to be installed. -/
def start (lim : Limits) (cfg : Config) (unique : String) : Result (Decision μ) := do
  let snapshot ← build lim unique cfg.name []
  let s : State := {snapshot := some snapshot}
  match cfg.mode with
  | .registry => install lim cfg {s with pending := some .watch} #[] #[.send 1 (.subscribe watch)]
  | .privateBus name _ =>
    if !DBus.Wire.validWellKnownName name || name == registry || name == Client.bus then
      throw (bad "invalid private application name")
    install lim cfg s

/-- Publish only installed trees and their matching lifecycle stamps.
The pump commits the table and its bounded event batch together. -/
def State.publish (s : State) (cfg : Config) {lim : Limits} (app : Windows.State σ μ lim) :
    Result (Decision μ) := do
  let some old := s.snapshot | throw (bad "publish before registration")
  let mut trees := #[]
  for owner in app.roster.owners do
    let some w := app.windows[owner]? | throw (bad "missing live window")
    if let some tree := w.accessibility then trees := trees.push (owner,tree)
  let birth := fun owner node => (app.windows[owner]?.map fun w =>
    Lifecycle.birth w.host.route.session node).getD 0
  let next ← buildWithBirth birth lim old.bus cfg.name trees.toList (some old) (privateIds cfg.mode)
  let mut commands ← events lim cfg.options old next
  let mut model := {s with snapshot := some next}
  if let .privateBus name _ := cfg.mode then
    if old.objects.size == 1 && next.objects.size > 1 && s.pending.isNone then
      let claim : Client.Call := {
        destination := Client.bus,path := "/org/freedesktop/DBus",interface := some Client.bus
        member := "RequestName",signature := "su",body := [str name,word 4] }
      commands := commands.push (.send 1 (.call claim))
      model := {model with pending := some .claim}
  install lim cfg model #[] commands

/-- Pump assigns serials to control requests. Event signals use tag zero. -/
def State.issued (s : State) (tag serial : UInt32) : State :=
  if tag == 1 && s.pending.isSome && s.serial == 0 then {s with serial} else s

private def State.done (s : State) : State := {s with pending := none,serial := 0}

private def State.replace (s : State) (lim : Limits) (cfg : Config)
    (peer : Option String) : Result (Decision μ) := do
  let some snap := s.snapshot | throw (bad "missing application")
  let mut before := #[]
  if s.pending matches some .embed then
    if s.serial != 0 then before := before.push (.cancel s.serial)
  let mut model := {s.done with peer,appId := -1,desktop := none}
  let mut after := #[]
  if s.desktop.isSome then
    after := after.push (property root "accessible-parent" "(so)" (reference "" "/org/a11y/atspi/null"))
  if let some name := peer then
    unless Wire.validUniqueName name && name != snap.bus do throw (bad "invalid registry owner")
    let embed : Client.Call := {
      destination := name,path := root,interface := some "org.a11y.atspi.Socket"
      member := "Embed",signature := "(so)",body := [reference snap.bus root] }
    after := after.push (.send 1 (.call embed))
    model := {model with pending := some .embed}
  install lim cfg model before after

private def State.action (s : State) (lim : Limits) (cfg : Config)
    (code : UInt32) (sender : String) (m : Wire.Message) : Result (Decision μ) := do
  let some snapshot := s.snapshot | throw (bad "action before registration")
  let ignore : Decision μ := {model := s}
  if code == idAction then
    unless s.peer == some sender && m.kind == 1 && Export.text m 7 == some sender &&
        Export.text m 1 == some root && (Export.text m 2).all (· == properties) &&
        Export.text m 3 == some "Set" && Export.text m 8 == some "ssv" do return ignore
    let [.atom (.string "org.a11y.atspi.Application"),.atom (.string "Id"),
      .variant "i" (.atom (.int32 id))] := m.body | return ignore
    return ← install lim cfg {s with appId := id}
  let some r := snapshot.intent lim cfg.options code sender m | return ignore
  let some birth := snapshot.birth? r.owner r.id | return ignore
  let some obj := snapshot.objects.find? (·.path == r.path) | return ignore
  let some (_,e) := obj.target | return ignore
  return {model := s,messages := #[.assist r.owner ⟨birth,e,r.request⟩]}

/-- Handle authenticated, correlated events. Registry loss revokes Id
writes before an Embed on the replacement peer. If the registry is absent
keep the owner watch and wait for it to appear. -/
def State.receive (s : State) (lim : Limits) (cfg : Config) (event : Session.Event) :
    Result (Decision μ) := do
  let idle : Decision μ := {model := s}
  match event with
  | .action code sender m => s.action lim cfg code sender m
  | .signal sender m =>
    unless cfg.mode == .registry && watch.accepts sender m do return idle
    let [.atom (.string name),.atom (.string prior),.atom (.string fresh)] := m.body | return idle
    if name != registry || s.peer.any (· != prior) || prior == fresh then return idle
    if s.pending matches some .resolve then return idle
    if s.pending matches some .watch then return idle
    s.replace lim cfg (if fresh.isEmpty then none else some fresh)
  | .changed serial rule true =>
    if !(s.pending matches some .watch) || serial != s.serial || rule != watch then return idle
    return {model := {s.done with pending := some .resolve},commands := #[.send 1 (.resolve registry)]}
  | .owner serial name unique =>
    if !(s.pending matches some .resolve) || serial != s.serial || name != registry then return idle
    s.done.replace lim cfg (some unique)
  | .returned serial m =>
    if serial != s.serial || serial == 0 then return idle
    match s.pending with
    | some .embed =>
      let [.record [.atom (.string name),.atom (.objectPath path)]] := m.body
        | throw (bad "bad Embed return")
      unless s.peer == some name && path == root && Export.text m 7 == some name &&
          Export.text m 8 == some "(so)" do throw (bad "unexpected desktop reference")
      install lim cfg {s.done with desktop := some (name,path)} #[]
        #[property root "accessible-parent" "(so)" (reference name path)]
    | some .claim =>
      let [.atom (.uint32 status)] := m.body | throw (bad "bad RequestName return")
      unless status == 1 || status == 4 do throw (bad "private bus name already owned")
      return {model := s.done}
    | _ => return idle
  | .failed serial m =>
    if serial != s.serial || serial == 0 then return idle
    match s.pending with
    | some .resolve =>
      if Export.text m 4 == some "org.freedesktop.DBus.Error.NameHasNoOwner" then
        return {model := s.done}
      throw (bad "registry resolution failed")
    | some .embed => s.done.replace lim cfg none
    | _ => throw (bad "registration failed")
  | _ => return idle

/-- S-6. The service keeps the table of the last presentation and no other. -/
def State.Small (lim : Limits) (s : State) : Prop := ∀ table, s.snapshot = some table → table.Small lim

private theorem install_small {lim : Limits} {cfg : Config} {s : State} {before after : Array Pump.Command}
    {d : Decision μ} (h : s.Small lim) (ok : install lim cfg s before after = .ok d) : d.model.Small lim := by
  simp only [install,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact h

/-- The table of a program without windows. -/
theorem start_small {lim : Limits} {cfg : Config} {unique : String} {d : Decision μ}
    (ok : start lim cfg unique = .ok d) : d.model.Small lim := by
  simp only [start,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i built
  have first : State.Small lim {snapshot := some _} := fun _ same => by
    cases same; exact buildWithBirth_small built
  repeat' first | contradiction | split at ok
  all_goals exact install_small (by exact first) ok

/-- The new table takes the place of the old one. -/
theorem State.publish_small {s : State} {cfg : Config} {lim : Limits} {app : Windows.State σ μ lim} {d : Decision μ}
    (ok : s.publish cfg app = .ok d) : d.model.Small lim := by
  simp only [publish,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i built
  split at ok <;> try contradiction
  have next : State.Small lim {s with snapshot := some _} := fun _ same => by
    cases same; exact buildWithBirth_small built
  repeat' first | contradiction | split at ok
  all_goals exact install_small (by exact next) ok

private theorem replace_small {s : State} {lim : Limits} {cfg : Config} {peer : Option String} {d : Decision μ}
    (h : s.Small lim) (ok : s.replace lim cfg peer = .ok d) : d.model.Small lim := by
  simp only [State.replace,bind,Except.bind] at ok
  repeat' first | contradiction | split at ok
  all_goals exact install_small (by exact h) ok

/-- An event of the bus changes no table. -/
theorem State.receive_small {s : State} {lim : Limits} {cfg : Config} {event : Session.Event} {d : Decision μ}
    (h : s.Small lim) (ok : s.receive lim cfg event = .ok d) : d.model.Small lim := by
  simp only [receive,State.action,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | (cases ok; exact h)
    | exact install_small (by exact h) ok
    | exact replace_small (by exact h) ok

/-- Neither does a serial number. -/
theorem State.issued_small {s : State} {lim : Limits} {tag serial : UInt32} (h : s.Small lim) :
    (s.issued tag serial).Small lim := by
  unfold issued
  split
  · exact h
  · exact h

/-- The default driver uses the same limits for display and bus. -/
def pump (cfg : Config) : Pump.Config State (Windows.State σ μ .default) (Driver.Notice μ) where
  address := cfg.address
  initial := {}
  startup _ := start .default cfg
  application s := s.publish cfg
  issued := State.issued
  receive s := s.receive .default cfg

/-- Pass this explicit grant to Driver.runWithBus. -/
def bus (cfg : Config) : Driver.Bus σ μ := ⟨State,pump cfg⟩

end LeanGtk.AtSpi.Bridge
