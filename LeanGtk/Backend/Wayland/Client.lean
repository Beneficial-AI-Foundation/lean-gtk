import LeanGtk.Backend.Wayland.Registry

/-! # Wayland connection and xdg-shell toplevels (Plan.md §3.4, §4.10 B-4 through B-6)

Core wayland.xml and stable/xdg-shell/xdg-shell.xml. Commit each successor
with its ordered packets. Keep the same registry across seat, buffer and
frame-callback handlers. The compositor binding caps wl_surface at v4 for
damage_buffer. xdg-shell v1 covers the role, ping and configure protocol.
-/

namespace LeanGtk.Wayland.Client
open Wire
open Registry (Handle)

variable {lim : Limits}

/-- Zero dimensions give the choice to the client. States are the four v1
flags, retained without allocating a list for each configuration. -/
structure Geometry where
  width : Nat := 0
  height : Nat := 0
  maximized : Bool := false
  fullscreen : Bool := false
  resizing : Bool := false
  activated : Bool := false
  deriving DecidableEq, Repr

/-- A role and its underlying objects have the same lifetime. Only a
surface configure installs the latest role-specific pending state. -/
structure Window where
  surface : Handle "wl_surface"
  shell : Handle "xdg_surface"
  role : Handle "xdg_toplevel"
  current : Geometry := {}
  serial : Option UInt32 := none
  private pending : Option Geometry := none

/-- The initial registry sync precedes global selection. -/
inductive Phase where
  | discovering (callback : Handle "wl_callback")
  | active (compositor : Handle "wl_compositor") (wm : Handle "xdg_wm_base")
  | closed

/-- One connection, sharing the object namespace with other protocol handlers. -/
structure State (lim : Limits) where
  registry : Registry.State lim
  phase : Phase
  private windows : List Window := []

/-- Packets contain no descriptor slots. Dispatch foreign live objects to
their interface-specific handlers using the original frame. -/
inductive Notice where
  | core (event : Registry.Event)
  | ready
  | ping (serial : UInt32)
  | configured (window : Window)
  | close (surface : Handle "wl_surface")
  | output (surface : Handle "wl_surface") (enter : Bool) (outputId : UInt32)
  | external (entry : Registry.Entry)
  | none

/-- Ordered output of one received frame. -/
structure Output (lim : Limits) where
  state : State lim
  notice : Notice := .none
  requests : Array ByteArray := #[]

private def bad := Error.protocol "Wayland"

private def checked (lim : Limits) (requests : Array ByteArray) : Result (Array ByteArray) := do
  lim.check .eventQueue requests.size
  lim.check .displayReply (requests.foldl (fun total b => total + b.size) 0)
  return requests

/-- Request a global list followed by a one-shot completion fence. -/
def start (lim : Limits) (endian : Endian) : Result (State lim × Array ByteArray) := do
  let (r,getRegistry) ← Registry.start lim endian
  let (r,done) ← r.child Registry.display "wl_callback" 1
  let sync ← Arguments.encode lim endian ⟨1,0,[.newId]⟩ [.newId done.id]
  return (⟨r,.discovering done,[]⟩,← checked lim #[getRegistry,sync])

private def bindShell (s : State lim) (callback : Handle "wl_callback") : Result (Output lim) := do
  let r ← s.registry.retire callback
  let some c := r.find? "wl_compositor" | throw (.unsupported "missing wl_compositor")
  let some w := r.find? "xdg_wm_base" | throw (.unsupported "missing xdg_wm_base")
  let (r,comp,a) ← r.bindGlobal c "wl_compositor" 1 4
  let (r,wm,b) ← r.bindGlobal w "xdg_wm_base" 1 1
  return ⟨{s with registry := r,phase := .active comp wm},.ready,← checked lim #[a,b]⟩

/-- Open one initially unconfigured toplevel. The first commit has no
attached buffer. All IDs and messages succeed or fail as one transaction. -/
def State.openWindow (s : State lim) (title appId : String) :
    Result (State lim × Window × Array ByteArray) := do
  let .active comp wm := s.phase | throw (bad "shell is not ready")
  lim.check .eventQueue (s.windows.length+1)
  let (r,surface) ← s.registry.child comp "wl_surface" 4
  let (r,shell) ← r.child wm "xdg_surface" 1
  let (r,role) ← r.child shell "xdg_toplevel" 1
  let send := Arguments.encode lim r.endian
  let create ← send ⟨comp.id,0,[.newId]⟩ [.newId surface.id]
  let assign ← send ⟨wm.id,2,[.newId,.object false]⟩ [.newId shell.id,.object surface.id]
  let top ← send ⟨shell.id,1,[.newId]⟩ [.newId role.id]
  let name ← send ⟨role.id,2,[.string false]⟩ [.string (some title)]
  let app ← send ⟨role.id,3,[.string false]⟩ [.string (some appId)]
  let commit ← send ⟨surface.id,6,[]⟩ []
  let w : Window := {surface,shell,role}
  return ({s with registry := r,windows := w :: s.windows},w,
    ← checked lim #[create,assign,top,name,app,commit])

/-- Lookup by full generation. A newly created surface cannot present
until its first configure acknowledgement enters the write queue. -/
def State.presentable (s : State lim) (h : Handle "wl_surface") : Option Window := do
  let .active .. := s.phase | none
  let w ← s.windows.find? (·.surface == h)
  guard (w.serial.isSome && (s.registry.resolve h).isSome &&
    (s.registry.resolve w.shell).isSome && (s.registry.resolve w.role).isSome)
  return w

/-- Requests supported by stable xdg_toplevel v1. Minimize has no
inverse or corresponding compositor state flag. -/
inductive Control where
  | maximize | restore | minimize

/-- Address the live role by the full surface generation. A request never
changes confirmed geometry, even if another configure is pending. -/
def State.control (s : State lim) (h : Handle "wl_surface") (action : Control) :
    Result ByteArray := do
  let some w := s.presentable h | throw (bad "control without configured window")
  let opcode : UInt16 := match action with
    | .maximize => 9
    | .restore => 10
    | .minimize => 13
  Arguments.encode lim s.registry.endian ⟨w.role.id,opcode,[]⟩ []

/-- Every presentable surface has completed its configure handshake and
still owns all three live interface generations. -/
theorem State.presentable_ok {s : State lim} {h : Handle "wl_surface"} {w : Window}
    (ok : s.presentable h = some w) :
    w.serial.isSome ∧ (s.registry.resolve h).isSome ∧
    (s.registry.resolve w.shell).isSome ∧ (s.registry.resolve w.role).isSome := by
  simp only [presentable,bind,Option.bind,pure,guard] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  split at valid <;> try contradiction
  rename_i live
  simpa [and_assoc] using live

/-- Destroy the role before xdg_surface, then the underlying wl_surface.
Tombstones stay reserved until wl_display.delete_id. -/
def State.closeWindow (s : State lim) (surface : Handle "wl_surface") :
    Result (State lim × Array ByteArray) := do
  let some w := s.windows.find? (·.surface == surface) | throw (bad "unknown window")
  let r ← s.registry.retire w.role
  let r ← r.retire w.shell
  let r ← r.retire surface
  let destroy := fun id => Arguments.encode lim r.endian ⟨id,0,[]⟩ []
  let packets ← checked lim #[← destroy w.role.id,← destroy w.shell.id,← destroy surface.id]
  return ({s with registry := r,windows := s.windows.filter (·.surface != surface)},packets)

/-- Release the shell after the last role. The v1 registry and compositor
have no wire destructor. Drop those bindings on transport disconnect. -/
def State.finish (s : State lim) : Result (State lim × ByteArray) := do
  let .active _ wm := s.phase | throw (bad "shell is not active")
  if !s.windows.isEmpty then throw (bad "live shell surfaces")
  let r ← s.registry.retire wm
  return ({s with registry := r,phase := .closed},← Arguments.encode lim r.endian ⟨wm.id,0,[]⟩ [])

private def geometry (lim : Limits) (e : Endian) (x y : Int32) (flags : ByteArray) :
    Result Geometry := do
  if x < 0 || y < 0 || flags.size % 4 != 0 then throw (bad "invalid toplevel configure")
  lim.check .side x.toInt.toNat
  lim.check .side y.toInt.toNat
  lim.check .children (flags.size/4)
  let mut g : Geometry := {width := x.toInt.toNat,height := y.toInt.toNat}
  let mut r := Bytes.Reader.ofBytes flags "xdg_toplevel states"
  for _ in [:flags.size/4] do
    let (code,next) ← e.read32 r
    r := next
    g := match code with
      | 1 => {g with maximized := true}
      | 2 => {g with fullscreen := true}
      | 3 => {g with resizing := true}
      | 4 => {g with activated := true}
      | _ => g
  return g

private def State.replace (s : State lim) (w : Window) : State lim :=
  {s with windows := s.windows.map fun t => if t.surface == w.surface then w else t}

private def acknowledge (s : State lim) (w : Window) (serial : UInt32) : Result (Output lim) := do
  if w.serial == some serial then throw (bad "duplicate configure")
  let ack ← Arguments.encode lim s.registry.endian ⟨w.shell.id,4,[.uint]⟩ [.uint serial]
  let installed := {w with current := w.pending.getD w.current,pending := none,serial := some serial}
  return ⟨s.replace installed,.configured installed,← checked lim #[ack]⟩

/-- A successful configure transaction returns exactly the matching serial
to the same xdg_surface and publishes the accumulated role hints. -/
private theorem acknowledge_ok (s : State lim) (w : Window) (serial : UInt32) (out : Output lim)
    (ok : acknowledge s w serial = .ok out) :
    ∃ bytes installed, out.requests = #[bytes] ∧ out.notice = .configured installed ∧
      installed.serial = some serial ∧ installed.current = w.pending.getD w.current ∧
      Arguments.decode lim s.registry.endian ⟨w.shell.id,4,[.uint]⟩ bytes = .ok [.uint serial] := by
  simp only [acknowledge,checked,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bytes encoded
  split at ok <;> try contradiction
  rename_i packets valid
  split at valid <;> try contradiction
  split at valid <;> try contradiction
  cases valid
  cases ok
  exact ⟨bytes,_,rfl,rfl,rfl,rfl,(Arguments.encoded encoded).2.2⟩

-- An event of a window, or of an object that belongs to another handler.
private def State.windowEvent (s : State lim) (f : Frame) (entry : Registry.Entry) :
    Result (Output lim) := do
  let r := s.registry
  let args := fun types => Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,types⟩ f
  let some w := s.windows.find? fun w =>
      f.objectId == w.role.id || f.objectId == w.shell.id || f.objectId == w.surface.id
    | return {state := s,notice := .external entry}
  if f.objectId == w.role.id then
    match f.opcode with
    | 0 =>
      let [.int width,.int height,.array states] ← args [.int,.int,.array]
        | throw (bad "invalid toplevel configure")
      let hint ← geometry lim r.endian width height states
      return {state := s.replace {w with pending := some hint}}
    | 1 =>
      let [] ← args [] | throw (bad "invalid close event")
      return {state := s,notice := .close w.surface}
    | _ => throw (bad "unknown toplevel event")
  if f.objectId == w.shell.id then
    let [.uint serial] ← Arguments.unpack lim r.endian ⟨w.shell.id,0,[.uint]⟩ f
      | throw (bad "invalid surface configure")
    return ← acknowledge s w serial
  if f.opcode > 1 then throw (bad "unknown surface event")
  let [.object id] ← args [.object false] | throw (bad "invalid output event")
  let some output := r.lookup id | throw (bad "unknown output")
  if output.iface != "wl_output" then throw (bad "wrong output interface")
  if output.retired then return {state := s}
  return {state := s,notice := .output w.surface (f.opcode == 0) id}

/-- Handle one framed event. Core errors terminate the connection. Late
events on retired IDs are consumed without a second acknowledgement. -/
def State.receive (s : State lim) (f : Frame) : Result (Output lim) := do
  let r := s.registry
  let some entry := r.lookup f.objectId | throw (bad "unknown event sender")
  if f.objectId == 1 || f.objectId == 2 then
    let (next,event) ← r.receive f
    return {state := {s with registry := next},notice := .core event}
  f.header.check lim 0
  if entry.retired then return {state := s}
  if let .discovering callback := s.phase then
    if f.objectId == callback.id then
      let [.uint _] ← Arguments.unpack lim r.endian ⟨callback.id,0,[.uint]⟩ f
        | throw (bad "invalid sync callback")
      return ← bindShell s callback
  if let .active _ wm := s.phase then
    if f.objectId == wm.id then
      let [.uint serial] ← Arguments.unpack lim r.endian ⟨wm.id,0,[.uint]⟩ f
        | throw (bad "invalid shell ping")
      let pong ← Arguments.encode lim r.endian ⟨wm.id,3,[.uint]⟩ [.uint serial]
      return ⟨s,.ping serial,← checked lim #[pong]⟩
  s.windowEvent f entry

private theorem windowEvent_external {s : State lim} {f : Frame} {o : Output lim}
    {x e : Registry.Entry} (ok : s.windowEvent f x = .ok o) (other : o.notice = .external e) :
    o.state = s := by
  simp only [State.windowEvent,acknowledge,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; first | contradiction | rfl)

private theorem bindShell_external {s : State lim} {c : Handle "wl_callback"} {o : Output lim}
    {e : Registry.Entry} (ok : bindShell s c = .ok o) : o.notice ≠ .external e := by
  simp only [bindShell,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp)

/-- An event for another handler changes nothing here. -/
theorem State.receive_external {s : State lim} {f : Frame} {o : Output lim} {e : Registry.Entry}
    (ok : s.receive f = .ok o) (other : o.notice = .external e) : o.state = s := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; first | contradiction | rfl)
    | exact absurd other (bindShell_external ok)
    | exact windowEvent_external ok other

end LeanGtk.Wayland.Client
