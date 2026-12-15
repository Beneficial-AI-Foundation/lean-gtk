import LeanGtk.Driver.Posix
import LeanGtk.Backend.DBus.Session
import Tests.AtSpi.Identity
import LeanGtk.A11y.Tree

/-! # Independent Gallery reader (Plan.md §3.7, §4.9, §4.10)

Use a separate authenticated connection. Resolve once, check every reference
against that owner and walk in preorder. No Gallery or exporter imports.
Role and state numbers follow GNOME at-spi2-core's atspi-constants.h.
The GetAttributes extensions preserve optional strings and half-open edges
in 1/64 px. Also check Component geometry and advertised Text content.
-/
namespace Tests.AtSpi.Reader
open LeanGtk LeanGtk.DBus LeanGtk.Driver.Posix LeanGtk.A11y

private abbrev V := Wire.Value
private def root := "/org/a11y/atspi/accessible/root"
private def accessible := "org.a11y.atspi.Accessible"
private def str (s : String) : V := .atom (.string s)

private def checked {α : Type} : Result α → IO α
  | .ok v => pure v
  | .error e => throw (.userError e.toMessage)

private def send (socket : Socket) (b : ByteArray) : IO Unit := do
  let mut pos := 0
  for _ in [:b.size+8] do
    if pos == b.size then return
    let n ← socket.write b pos
    pos := pos+n
    if n == 0 && !(← socket.poll true (some 5000)).writable then
      throw (.userError "D-Bus write timeout")
  throw (.userError "stalled D-Bus write")

private structure Link where
  socket : Socket
  session : IO.Ref (Session.State .default)
  calls : IO.Ref Nat
  deadline : Nat

private def Link.next (c : Link) : IO Session.Event := do
  let mut chunk := ByteArray.empty
  for _ in [:1024] do
    let step ← checked ((← c.session.get).feed chunk)
    c.session.set step.state
    send c.socket step.send
    chunk := ByteArray.empty
    match step.event with
    | .need =>
      let remaining := c.deadline - (← IO.monoMsNow)
      if remaining == 0 then throw (.userError s!"Gallery deadline after {← c.calls.get} calls")
      let ready ← c.socket.poll false (some remaining)
      if ready.interrupted then continue
      unless ready.readable do throw (.userError s!"D-Bus read timeout or disconnect after {← c.calls.get} calls")
      let some bytes ← c.socket.read step.state.capacity | continue
      if bytes.isEmpty then throw (.userError "D-Bus EOF")
      chunk := bytes
    | .ignored | .authenticated _ => continue
    | event => return event
  throw (.userError "D-Bus read budget exceeded")

private def Link.request (c : Link) (w : Session.Write .default) : IO Session.Event := do
  c.session.set w.state
  send c.socket w.bytes
  c.next

private def Link.resolve (c : Link) (name : String) : IO String := do
  let .registered _ ← c.next | throw (.userError "D-Bus Hello failed")
  for _ in [:250] do
    let w ← checked ((← c.session.get).resolve name)
    match ← c.request w with
    | .owner serial service owner =>
      if serial == w.serial && service == name then return owner
    | .failed _ msg =>
      if Export.text msg 4 == some "org.freedesktop.DBus.Error.NameHasNoOwner" then
        IO.sleep 20
        continue
    | _ => pure ()
    throw (.userError "bad GetNameOwner reply")
  throw (.userError "Gallery did not register")

private structure Peer extends Link where
  owner : String

private def Peer.call (c : Peer) (path interface member output : String)
    (signature := "") (body : List V := []) : IO V := do
  let w ← checked ((← c.session.get).call {
    destination := c.owner,path,interface := some interface,member,signature,body })
  c.calls.modify (·+1)
  match ← c.request w with
  | .returned serial m =>
    if let [v] := m.body then
      if serial == w.serial && Export.text m 8 == some output then return v
  | .failed _ m => throw (.userError s!"{path} {member} failed {Export.text m 4}")
  | _ => pure ()
  throw (.userError s!"bad reply at {path} {member}")

private def role : UInt32 → Option Role
  | 99 => some .group | 116 => some .staticText | 27 => some .image | 43 => some .button
  | 88 => some .link | 79 => some .textField | 40 => some .secureField | 7 => some .checkBox
  | 44 => some .radioButton | 130 => some .switch | 51 => some .slider | 42 => some .progressBar
  | 50 => some .separator | 49 => some .scrollView | 31 => some .list | 32 => some .listItem
  | 62 => some .disclosure | 37 => some .tab | 38 => some .tabGroup | 33 => some .menu
  | 35 => some .menuItem | 11 => some .comboBox | 52 => some .spinButton | 63 => some .toolbar
  | 83 => some .heading | 69 => some .window | _ => none

private def action (row : V) : Option ActionKind := do
  let .record [.atom (.string name),_,_] := row | none
  match name with
  | "activate" => some .activate | "setValue" => some .setValue | "focus" => some .focus
  | "increment" => some .increment | "decrement" => some .decrement
  | "minimum" => some .minimum | "maximum" => some .maximum
  | "pageUp" => some .pageUp | "pageDown" => some .pageDown
  | "point" => some .point | "wheel" => some .wheel | _ => none

private def rect (s : String) : Option Rect := do
  guard (s.utf8ByteSize ≤ 128)
  let [a,b,c,d] := s.splitOn "," | none
  return ⟨⟨← a.toInt?⟩,⟨← b.toInt?⟩,⟨← c.toInt?⟩,⟨← d.toInt?⟩⟩

private def extents (r : Rect) (v : V) : Bool := Id.run do
  let .record [.atom (.int32 x),.atom (.int32 y),.atom (.int32 w),.atom (.int32 h)] := v
    | return false
  let span := fun (a b : Len) => if a < b then -( (-b.units)/64 ) - a.units/64 else 0
  return x.toInt == r.x0.units/64 && y.toInt == r.y0.units/64 &&
    w.toInt == span r.x0 r.x1 && h.toInt == span r.y0 r.y1

private def Peer.children (c : Peer) (path : String) : IO (List String) := do
  let .array refs ← c.call path accessible "GetChildren" "a(so)"
    | throw (.userError "bad GetChildren")
  refs.mapM fun v => do
    let .record [.atom (.string name),.atom (.objectPath p)] := v
      | throw (.userError "bad child reference")
    unless name == c.owner do throw (.userError "foreign reference")
    return p

private def Peer.props (c : Peer) (path iface : String) : IO (List (Wire.Atom × V)) := do
  let .dict pairs ← c.call path "org.freedesktop.DBus.Properties" "GetAll" "a{sv}" "s" [str iface]
    | throw (.userError "bad properties")
  return pairs

private def Peer.readEntry (c : Peer) (p parent : String) (i n : Nat) : IO Entry := do
  let err := fun (msg : String) => IO.userError s!"{p} {msg}"
  let props ← c.props p accessible
  let some (.variant "s" (.atom (.string name))) := props.lookup (.string "Name") | throw (err "Name")
  let some (.variant "s" (.atom (.string aid))) := props.lookup (.string "AccessibleId")
    | throw (err "AccessibleId")
  let some id := Identity.decode aid | throw (err "invalid private ID")
  let some (.variant "(so)" (.record [.atom (.string owner),.atom (.objectPath path)])) :=
    props.lookup (.string "Parent") | throw (err "Parent")
  let some (.variant "i" (.atom (.int32 count))) := props.lookup (.string "ChildCount")
    | throw (err "ChildCount")
  let .atom (.int32 index) ← c.call p accessible "GetIndexInParent" "i" | throw (err "index")
  unless owner == c.owner && path == parent && index.toInt == i && count.toInt == n do
    throw (err "inconsistent topology")
  let .atom (.uint32 code) ← c.call p accessible "GetRole" "u" | throw (err "role")
  let some role := role code | throw (err s!"unknown role {code}")
  let .array [.atom (.uint32 lo),.atom (.uint32 hi)] ← c.call p accessible "GetState" "au"
    | throw (err "state")
  let bit := fun (j : UInt32) => (lo >>> j) &&& 1 == 1
  let .dict attrs ← c.call p accessible "GetAttributes" "a{ss}" | throw (err "attributes")
  let attr := fun key => (attrs.lookup (.string key)).bind fun v => match v with
    | .atom (.string s) => some s
    | _ => none
  let some bounds := (attr "leangtk-bounds-64").bind rect | throw (err "bounds")
  let some visibleBounds := (attr "leangtk-visible-bounds-64").bind rect | throw (err "clip")
  let value := attr "leangtk-value"
  let .array interfaces ← c.call p accessible "GetInterfaces" "as" | throw (err "interfaces")
  let has := fun iface => interfaces.any (·.same (str iface))
  unless has accessible && has "org.a11y.atspi.Component" do throw (err "missing interface")
  let box ← c.call p "org.a11y.atspi.Component" "GetExtents" "(iiii)" "u" [.atom (.uint32 1)]
  unless extents bounds box do throw (err "Component extents")
  if has "org.a11y.atspi.Text" then
    let .atom (.string text) ← c.call p "org.a11y.atspi.Text" "GetText" "s" "ii"
      [.atom (.int32 0),.atom (.int32 (-1))] | throw (err "GetText")
    unless value == some text do throw (err "Text mismatch")
  let mut actions := []
  if has "org.a11y.atspi.Action" then
    let .array rows ← c.call p "org.a11y.atspi.Action" "GetActions" "a(sss)" | throw (err "GetActions")
    let some kinds := rows.mapM action | throw (err "unknown action")
    actions := kinds
  return {
    id,children := #[],role,name,value,bounds,visibleBounds,actions,
    hidden := !bit 30,disabled := !bit 8,focused := bit 12,
    checked := if hi &&& 512 != 0 then some (bit 4) else none,
    expanded := if bit 9 then some (bit 10) else none}

private def Peer.walk (c : Peer) : IO A11y.Tree := do
  let .atom (.uint32 75) ← c.call root accessible "GetRole" "u"
    | throw (.userError "expected application")
  let app ← c.props root "org.a11y.atspi.Application"
  let some (.variant "s" (.atom (.string "LeanGtk"))) := app.lookup (.string "ToolkitName")
    | throw (.userError "wrong toolkit")
  let [first] ← c.children root | throw (.userError "expected one Gallery window")
  let mut pending := [(first,root,0,1)]
  let mut rows := #[]
  let mut paths : Std.TreeMap String NodeId := ∅
  for _ in [:4096] do
    let (path,parent,index,depth) :: rest := pending | break
    if depth > 256 || path == root || paths.contains path then
      throw (.userError "cyclic, shared or too deep")
    let children ← c.children path
    if rows.size + rest.length + children.length ≥ 4096 then throw (.userError "oversized tree")
    let entry ← c.readEntry path parent index children.length
    if rows.any (fun (e,_) => e.id == entry.id) then throw (.userError "duplicate identity")
    rows := rows.push (entry,children)
    paths := paths.insert path entry.id
    pending := children.zipIdx.foldr (fun (child,i) xs => (child,path,i,depth+1)::xs) rest
  let some id := paths[first]? | throw (.userError "missing root")
  let entries ← rows.toList.mapM fun (e,refs) => do
    let children ← refs.mapM fun path => do
      let some child := paths[path]? | throw (.userError "dangling reference")
      return child
    return {e with children := children.toArray}
  return ⟨id,entries⟩

/-- Return only remotely reconstructed data and the number of method calls. -/
def read (address : Address) (service : String) (deadline : Nat) : IO (A11y.Tree × Nat) :=
  withBus address fun socket uid => do
    let (session,bytes) ← checked (Session.start .default address uid)
    let link : Link := ⟨socket,← IO.mkRef session,← IO.mkRef 0,deadline⟩
    send socket bytes
    let peer : Peer := ⟨link,← link.resolve service⟩
    return (← peer.walk,← peer.calls.get)

end Tests.AtSpi.Reader
