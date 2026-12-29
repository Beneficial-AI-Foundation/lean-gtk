import LeanGtk.Backend.Wayland.Registry

/-! # Wayland connection and xdg-shell toplevels (Plan.md §3.4, §4.10 B-4 through B-6)

Core wayland.xml and stable/xdg-shell/xdg-shell.xml. Commit each successor
with its ordered packets. Keep the same registry across seat, buffer and
frame-callback handlers. The compositor binding caps wl_surface at v4 for
damage_buffer. xdg-shell v1 covers the role, ping and configure protocol.

`Registry.State.Spares` says that a step leaves the objects of some interfaces alone. The clipboard
objects share the table with everything here (docs/wayland-clipboard-plan.md §5.6).
-/

namespace LeanGtk.Wayland.Registry

variable {lim : Limits} {names : List String}

/-- Any number of steps of the table that make and destroy no object of the interfaces `names`. -/
inductive State.Spares (names : List String) : State lim → State lim → Prop where
  | refl (r : State lim) : Spares names r r
  | allocate {r t u : State lim} {name : String} {version : UInt32} {origin : Option Global}
      {h : Handle name} (run : Spares names r t)
      (ok : t.allocate name version origin = .ok (u,h)) (other : name ∉ names) : Spares names r u
  | retire {r t u : State lim} {name : String} {h : Handle name} (run : Spares names r t)
      (ok : t.retire h = .ok u) (other : name ∉ names) : Spares names r u
  | delete {r t u : State lim} {id : UInt32} (run : Spares names r t) (ok : t.deleteId id = .ok u) :
      Spares names r u
  | announce {r t u : State lim} {name : UInt32} {iface : String} {version : UInt32} {g : Global}
      (run : Spares names r t) (ok : t.announce name iface version = .ok (u,g)) : Spares names r u
  | withdraw {r t u : State lim} {name : UInt32} {g : Global} (run : Spares names r t)
      (ok : t.withdraw name = .ok (u,g)) : Spares names r u

/-- Such steps follow each other. -/
theorem State.Spares.trans {r t u : State lim} (a : Spares names r t) (b : Spares names t u) :
    Spares names r u := by
  induction b with
  | refl => exact a
  | allocate _ ok other ih => exact ih.allocate ok other
  | retire _ ok other ih => exact ih.retire ok other
  | delete _ ok ih => exact ih.delete ok
  | announce _ ok ih => exact ih.announce ok
  | withdraw _ ok ih => exact ih.withdraw ok

/-- A child of another interface is such a step. -/
theorem State.Spares.child {r t u : State lim} {iface name : String} {parent : Handle iface}
    {h : Handle name} {version : UInt32} (run : Spares names r t)
    (ok : t.child parent name version = .ok (u,h)) (other : name ∉ names) : Spares names r u := by
  unfold State.child at ok
  split at ok <;> try contradiction
  exact run.allocate ok other

/-- So is a global of another interface. -/
theorem State.Spares.bind {r t u : State lim} {g : Global} {name : String} {h : Handle name}
    {lo hi : UInt32} {b : ByteArray} (run : Spares names r t)
    (ok : t.bindGlobal g name lo hi = .ok (u,h,b)) (other : name ∉ names) : Spares names r u := by
  simp only [State.bindGlobal,Bind.bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i made _ _ _
  cases ok
  exact run.allocate made other

/-- The core events make no object, and `delete_id` frees the number of one that is dead already. -/
theorem State.receive_spares {r t : State lim} {f : Wire.Frame} {e : Event}
    (ok : r.receive f = .ok (t,e)) : Spares names r t := by
  simp only [State.receive,Bind.bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact (Spares.refl _).delete ‹_›
         | exact (Spares.refl _).announce ‹_›
         | exact (Spares.refl _).withdraw ‹_›)

end LeanGtk.Wayland.Registry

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
  /-- There are never more windows than the limit. -/
  private few : windows.length ≤ lim.eventQueue := by exact Nat.zero_le _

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
  return ({registry := r,phase := .discovering done},← checked lim #[getRegistry,sync])

private def bindShell (s : State lim) (callback : Handle "wl_callback") : Result (Output lim) := do
  let r ← s.registry.retire callback
  let some c := r.find? "wl_compositor" | throw (.unsupported "missing wl_compositor")
  let some w := r.find? "xdg_wm_base" | throw (.unsupported "missing xdg_wm_base")
  let (r,comp,a) ← r.bindGlobal c "wl_compositor" 1 4
  let (r,wm,b) ← r.bindGlobal w "xdg_wm_base" 1 1
  return ⟨{s with registry := r,phase := .active comp wm},.ready,← checked lim #[a,b]⟩

-- `Limits.check` for the queue, with the proof.
private def fits (lim : Limits) (n : Nat) : Result (PLift (n ≤ lim.eventQueue)) :=
  if h : n ≤ lim.eventQueue then .ok ⟨h⟩ else .error (.limitExceeded .eventQueue n lim.eventQueue)

/-- Open one initially unconfigured toplevel. The first commit has no
attached buffer. All IDs and messages succeed or fail as one transaction. -/
def State.openWindow (s : State lim) (title appId : String) :
    Result (State lim × Window × Array ByteArray) := do
  let .active comp wm := s.phase | throw (bad "shell is not ready")
  let room ← fits lim (s.windows.length+1)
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
  return ({s with registry := r,windows := w :: s.windows,few := room.down},w,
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
  return ({s with
    registry := r,windows := s.windows.filter (·.surface != surface)
    few := Nat.le_trans (List.length_filter_le ..) s.few},packets)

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
  {s with
    windows := s.windows.map fun t => if t.surface == w.surface then w else t
    few := by rw [List.length_map]; exact s.few}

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

/-- The event for another handler comes from this object, which is in the table and not destroyed. -/
theorem State.receive_sender {s : State lim} {f : Frame} {o : Output lim} {e : Registry.Entry}
    (ok : s.receive f = .ok o) (other : o.notice = .external e) :
    s.registry.lookup f.objectId = some e ∧ e.retired = false := by
  have inner {x : Registry.Entry} {o : Output lim} (ok : s.windowEvent f x = .ok o)
      (other : o.notice = .external e) : x = e := by
    simp only [State.windowEvent,acknowledge,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; first | contradiction | (cases other; rfl))
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; first | contradiction | (cases other; done))
    | exact absurd other (bindShell_external ok)
    | (cases inner ok other; simp_all)

/-- Core events come from the display and the registry only. -/
theorem State.receive_core {s : State lim} {f : Frame} {o : Output lim} {e : Registry.Event}
    (ok : s.receive f = .ok o) (core : o.notice = .core e) : f.objectId = 1 ∨ f.objectId = 2 := by
  have inner {x : Registry.Entry} {o : Output lim} (ok : s.windowEvent f x = .ok o) :
      o.notice ≠ .core e := by
    simp only [State.windowEvent,acknowledge,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; simp)
  have shell {c : Handle "wl_callback"} {o : Output lim} (ok : bindShell s c = .ok o) :
      o.notice ≠ .core e := by
    simp only [bindShell,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; simp)
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; first | contradiction | (simp_all; done))
    | exact absurd core (shell ok)
    | exact absurd core (inner ok)

/-! ## Interfaces of other handlers -/

/-- The interfaces of the objects that this handler makes and destroys. -/
def interfaces : List String :=
  ["wl_callback","wl_compositor","xdg_wm_base","wl_surface","xdg_surface","xdg_toplevel"]

/-- `names` has none of the interfaces of this handler. -/
abbrev Foreign (names : List String) : Prop := ∀ n ∈ interfaces, n ∉ names

variable {names : List String}

open Registry.State (Spares)

/-- A new connection has asked for the first answer and for nothing else. -/
theorem start_spares (foreign : Foreign names) {e : Endian} {out : State lim × Array ByteArray}
    (ok : start lim e = .ok out) :
    ∃ r b, Registry.start lim e = .ok (r,b) ∧ Spares names r out.1.registry := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact ⟨_,_,‹_›,(Spares.refl _).child ‹_› (foreign _ (by decide))⟩

/-- A frame touches no object of another handler. -/
theorem State.receive_spares (foreign : Foreign names) {s : State lim} {f : Frame} {o : Output lim}
    (ok : s.receive f = .ok o) : Spares names s.registry o.state.registry := by
  have shell {c : Handle "wl_callback"} {o : Output lim} (ok : bindShell s c = .ok o) :
      Spares names s.registry o.state.registry := by
    simp only [bindShell,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    exact (((Spares.refl _).retire ‹_› (foreign _ (by decide))).bind ‹_› (foreign _ (by decide))).bind
      ‹_› (foreign _ (by decide))
  have window {x : Registry.Entry} {o : Output lim} (ok : s.windowEvent f x = .ok o) :
      o.state.registry = s.registry := by
    simp only [State.windowEvent,acknowledge,State.replace,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; exact Registry.State.receive_spares ‹_›)
    | exact shell ok
    | (rw [window ok]; exact .refl _)

/-- Neither does a new window. -/
theorem State.openWindow_spares (foreign : Foreign names) {s : State lim} {title app : String}
    {out : State lim × Window × Array ByteArray} (ok : s.openWindow title app = .ok out) :
    Spares names s.registry out.1.registry := by
  simp only [openWindow,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact (((Spares.refl _).child ‹_› (foreign _ (by decide))).child ‹_› (foreign _ (by decide))).child
    ‹_› (foreign _ (by decide))

/-- Neither does the end of one. -/
theorem State.closeWindow_spares (foreign : Foreign names) {s : State lim} {h : Handle "wl_surface"}
    {out : State lim × Array ByteArray} (ok : s.closeWindow h = .ok out) :
    Spares names s.registry out.1.registry := by
  simp only [closeWindow,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact (((Spares.refl _).retire ‹_› (foreign _ (by decide))).retire ‹_› (foreign _ (by decide))).retire
    ‹_› (foreign _ (by decide))

/-- Neither does the end of the shell. -/
theorem State.finish_spares (foreign : Foreign names) {s : State lim} {out : State lim × ByteArray}
    (ok : s.finish = .ok out) : Spares names s.registry out.1.registry := by
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact (Spares.refl _).retire ‹_› (foreign _ (by decide))

/-- How many windows there are. -/
def State.opened (s : State lim) : Nat := s.windows.length

/-- Not more than the limit. -/
theorem State.opened_le (s : State lim) : s.opened ≤ lim.eventQueue := s.few

/-! ## Work (Plan.md §4.10 B-1, review/PLAN.md §8b) -/

open Count (tick Pays)

/-- `State.presentable` with charges: a pass over the windows and three searches in the table of objects. -/
def State.presentableW (s : State lim) (h : Handle "wl_surface") : Count (Option Window) := do
  tick 4
  let .active .. := s.phase | return none
  tick s.windows.length
  let some w := s.windows.find? (·.surface == h) | return none
  if w.serial.isNone then return none
  let a ← s.registry.resolveW h
  if a.isNone then return none
  let a ← s.registry.resolveW w.shell
  if a.isNone then return none
  let a ← s.registry.resolveW w.role
  if a.isNone then return none
  return some w

/-- The price of one operation on the tables: the number of windows and three paths in the table of objects. -/
def State.price (s : State lim) : Nat := s.windows.length + 3 * TreeWork.levels lim.nodes + 100

/-- The price in terms of the number of windows. -/
theorem State.price_eq (s : State lim) : s.price = s.opened + 3 * TreeWork.levels lim.nodes + 100 := by
  unfold price opened; exact Eq.refl _

/-- The limits alone bound it. -/
theorem State.price_le (s : State lim) :
    s.price ≤ lim.eventQueue + 3 * TreeWork.levels lim.nodes + 100 := by
  have := s.few
  unfold price; omega

/-- The counted lookup gives what the lookup gives. -/
theorem State.presentableW_result (s : State lim) (h : Handle "wl_surface") :
    (s.presentableW h).result = .ok (s.presentable h) := by
  unfold presentableW presentable
  refine Count.twin_tick ?_
  cases s.phase with
  | active =>
    refine Count.twin_tick ?_
    dsimp only [bind,Option.bind]
    cases s.windows.find? (·.surface == h) with
    | none => rfl
    | some w =>
      dsimp only
      cases w.serial with
      | none => rfl
      | some =>
        change (s.registry.resolveW h >>= _ : Count (Option Window)).result = _
        rw [Count.result_bind,Registry.State.resolveW_result]
        cases s.registry.resolve h with
        | none => rfl
        | some =>
          change (s.registry.resolveW w.shell >>= _ : Count (Option Window)).result = _
          rw [Count.result_bind,Registry.State.resolveW_result]
          cases s.registry.resolve w.shell with
          | none => rfl
          | some =>
            change (s.registry.resolveW w.role >>= _ : Count (Option Window)).result = _
            rw [Count.result_bind,Registry.State.resolveW_result]
            cases s.registry.resolve w.role <;> rfl
  | _ => rfl

/-- It costs one operation. -/
theorem State.presentableW_cost (s : State lim) (h : Handle "wl_surface") : (s.presentableW h).cost ≤ s.price := by
  suffices Pays (s.presentableW h) s.price (fun _ => True) (fun _ => 0) from this.1
  have one {iface : String} (k : Handle iface) (short : iface.utf8ByteSize ≤ 12) :
      Pays (s.registry.resolveW k) (TreeWork.levels lim.nodes + 17) (fun _ => True) (fun _ => 0) :=
    Pays.of (Nat.le_trans (s.registry.resolveW_cost k) (by omega)) fun _ _ => trivial
  have stop {n : Nat} : Pays (pure none : Count (Option Window)) n (fun _ => True) (fun _ => 0) :=
    Pays.pure trivial (Nat.zero_le _)
  unfold presentableW price
  refine Pays.charge (m := s.windows.length + 3 * (TreeWork.levels lim.nodes + 17)) ?_ (by omega)
  split
  · refine Pays.charge (m := 3 * (TreeWork.levels lim.nodes + 17)) ?_ (by omega)
    split
    · refine Pays.ite (fun _ => stop) fun _ => ?_
      refine Pays.within (Pays.seq (2 * (TreeWork.levels lim.nodes + 17)) (one h (by decide)) fun _ _ _ =>
        Pays.ite (fun _ => stop) fun _ => ?_) (by omega) fun _ g => g
      refine Pays.within (Pays.seq (TreeWork.levels lim.nodes + 17) (one _ (by decide)) fun _ _ _ =>
        Pays.ite (fun _ => stop) fun _ => ?_) (by omega) fun _ g => g
      exact Pays.within (Pays.seq 0 (one _ (by decide)) fun _ _ _ =>
        Pays.ite (fun _ => stop) fun _ => Pays.pure trivial (Nat.le_refl _)) (by omega) fun _ g => g
    · exact stop
  · exact stop

/-- So does a new or a destroyed object of an interface whose name is short. -/
theorem State.price_objects (s : State lim) (r : Registry.State lim) {iface name : String} (h : Handle iface)
    (v : UInt32) (a : iface.utf8ByteSize ≤ 12) (b : name.length ≤ 12) :
    (r.childW h name v).cost ≤ s.price ∧ (r.retireW h).cost ≤ s.price := by
  have x := r.childW_cost h name v
  have y := r.retireW_cost h
  unfold price; omega

end LeanGtk.Wayland.Client
