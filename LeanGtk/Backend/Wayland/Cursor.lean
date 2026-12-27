import LeanGtk.Backend.Wayland.Registry
import LeanGtk.Core.PointerShape

/-! # The shape of the mouse pointer on Wayland (Plan.md §3.4, §4.10 B-4 to B-6;
docs/requests-plan.md §5.4)

wayland-protocols, `staging/cursor-shape/cursor-shape-v1.xml`, version 1. `Session` keeps one
`State`. Without the global nothing is bound and nothing is sent. The pointer then keeps the shape
that the compositor gives it, because a cursor theme would mean reading files of the user.

* **What is wanted.** `report` keeps the shape that the runtime told last, also while the pointer is
  elsewhere. A new window has the arrow, as in the runtime.
* **What is sent.** After `wl_pointer.enter` the shape is undefined until the client sets one, so
  `enter` forgets what was sent. `next` is the request that is missing: the wanted shape with the
  serial of the latest enter. The backend sends it when it has nothing else to do, so of several
  changes in one batch only the last one is sent.
* **Objects.** One manager, and one device for the live `wl_pointer`. `detach` destroys the device
  before its pointer is released. `unbind` destroys the device before the manager. Neither interface
  has events, so nothing arrives for an object that is gone.

`get_tablet_tool_v2`, opcode 2 of the manager, is never sent. A request is encoded by its opcode and
argument types, so the tablet protocol is not needed.
-/

namespace LeanGtk.Wayland.Cursor
open Wire
open Registry (Handle)

variable {lim : Limits}

/-- The value of `wp_cursor_shape_device_v1.shape`. All of these exist since version 1. -/
def code : PointerShape → UInt32
  | .arrow => 1
  | .pointer => 4
  | .text => 9
  | .crosshair => 8
  | .move => 13
  | .wait => 6
  | .help => 3
  | .horizontal => 26
  | .vertical => 27
  | .northWest => 21
  | .northEast => 20
  | .southWest => 24
  | .southEast => 23

/-- The largest value of the enumeration in a version of the protocol. The smallest is 1. Version 2
adds two. -/
def lastShape (version : UInt32) : UInt32 := if version < 2 then 34 else 36

/-- The name of the global. -/
def managerName : String := "wp_cursor_shape_manager_v1"

/-- The version that is bound. Version 2 has nothing that a `PointerShape` needs. -/
def version : UInt32 := 1

/-- The bound global. -/
structure Manager where
  /-- The announcement that it was bound from. -/
  global : Registry.Global
  /-- The object. -/
  handle : Handle "wp_cursor_shape_manager_v1"

/-- The object that sets the shape of one pointer. -/
structure Device where
  /-- The pointer that it was made for. -/
  pointer : Handle "wl_pointer"
  /-- The object. -/
  handle : Handle "wp_cursor_shape_device_v1"

/-- The pointer is over the window. -/
structure Crossing where
  /-- The serial of the enter event. -/
  serial : UInt32
  /-- The shape sent since then. -/
  shown : Option PointerShape := none
  deriving DecidableEq, Repr

/-- What an event of the seat means for the pointer over the window. -/
inductive Change where
  /-- The pointer stays where it is, inside or outside. -/
  | stay
  /-- It entered the window, with this serial. -/
  | enter (serial : UInt32)
  /-- It left, or there is no pointer any more. -/
  | leave
  deriving DecidableEq, Repr

/-- The pointer of one window. -/
structure State where
  /-- None unless the compositor offers the global. -/
  manager : Option Manager := none
  /-- None without a manager or without a pointer. -/
  device : Option Device := none
  /-- None while the pointer is outside. -/
  inside : Option Crossing := none
  /-- The shape that the runtime reported last. -/
  want : PointerShape := .arrow

/-- One `set_shape`. -/
structure Request where
  /-- The device. -/
  device : Handle "wp_cursor_shape_device_v1"
  /-- The serial of the latest enter event. -/
  serial : UInt32
  /-- The shape. -/
  shape : PointerShape
  deriving DecidableEq

/-- The layout of `set_shape`. -/
def Request.schema (r : Request) : Schema := ⟨r.device.id,1,[.uint,.uint]⟩

/-- The arguments of `set_shape`. -/
def Request.args (r : Request) : List Arg := [.uint r.serial,.uint (code r.shape)]

/-- The request on the wire. -/
def Request.encode (lim : Limits) (e : Endian) (r : Request) : Result ByteArray :=
  Arguments.encode lim e r.schema r.args

/-- The runtime reports a shape. None means no change. -/
def State.report (s : State) (shape : Option PointerShape) : State :=
  match shape with
  | some x => {s with want := x}
  | none => s

/-- Follow the pointer. -/
def State.follow (s : State) : Change → State
  | .stay => s
  | .enter serial => {s with inside := some ⟨serial,none⟩}
  | .leave => {s with inside := none}

/-- The request that is missing, if any. -/
def State.next (s : State) : Option Request :=
  match s.device,s.inside with
  | some d,some c => if c.shown = some s.want then none else some ⟨d.handle,c.serial,s.want⟩
  | _,_ => none

/-- The request was queued. -/
def State.sent (s : State) (r : Request) : State :=
  {s with inside := s.inside.map fun c => {c with shown := some r.shape}}

/-- The new state, the object table and the packets, in order. -/
abbrev Step (lim : Limits) := State × Registry.State lim × Array ByteArray

/-- Bind the global if it is offered and not bound yet. -/
def State.bind (s : State) (r : Registry.State lim) : Result (Step lim) :=
  match s.manager,r.find? managerName with
  | none,some g => do
    let (r,h,b) ← r.bindGlobal g "wp_cursor_shape_manager_v1" 1 version
    return ({s with manager := some ⟨g,h⟩},r,#[b])
  | _,_ => .ok (s,r,#[])

/-- Make the device for a new pointer. -/
def State.attach (s : State) (r : Registry.State lim) (pointer : Option (Handle "wl_pointer")) :
    Result (Step lim) :=
  match s.manager,s.device,pointer with
  | some m,none,some p => do
    let (r,h) ← r.child m.handle "wp_cursor_shape_device_v1" version
    let b ← Arguments.encode lim r.endian ⟨m.handle.id,1,[.newId,.object false]⟩ [.newId h.id,.object p.id]
    return ({s with device := some ⟨p,h⟩},r,#[b])
  | _,_,_ => .ok (s,r,#[])

/-- Destroy the device, unless this is still its pointer. -/
def State.detach (s : State) (r : Registry.State lim) (pointer : Option (Handle "wl_pointer")) :
    Result (Step lim) :=
  match s.device with
  | none => .ok (s,r,#[])
  | some d =>
    if pointer = some d.pointer then .ok (s,r,#[])
    else do
      let r ← r.retire d.handle
      let b ← Arguments.encode lim r.endian ⟨d.handle.id,0,[]⟩ []
      return ({s with device := none},r,#[b])

/-- Destroy the device and then the manager. -/
def State.unbind (s : State) (r : Registry.State lim) : Result (Step lim) := do
  let (s,r,a) ← s.detach r none
  let some m := s.manager | return (s,r,a)
  let r ← r.retire m.handle
  let b ← Arguments.encode lim r.endian ⟨m.handle.id,0,[]⟩ []
  return ({s with manager := none},r,a.push b)

/-! ## Histories -/

/-- What can happen to the state. -/
inductive Event where
  | bound (manager : Manager)
  | unbound
  | attached (device : Device)
  | detached
  | enter (serial : UInt32)
  | leave
  | report (shape : PointerShape)
  /-- A request was queued. -/
  | sent (request : Request)

/-- The state after an event. -/
def State.after (s : State) : Event → State
  | .bound m => {s with manager := some m}
  | .unbound => {s with manager := none}
  | .attached d => {s with device := some d}
  | .detached => {s with device := none}
  | .enter n => s.follow (.enter n)
  | .leave => s.follow .leave
  | .report x => s.report (some x)
  | .sent r => s.sent r

/-- Only what `next` names is sent. A device needs a manager, and the manager is the last to go. -/
def State.Allows (s : State) : Event → Prop
  | .bound m => m.global.iface = managerName ∧ s.manager = none
  | .unbound => s.device = none
  | .attached _ => s.manager.isSome ∧ s.device = none
  | .sent r => s.next = some r
  | _ => True

/-- A history of the state, oldest event first. -/
inductive Run : State → List Event → State → Prop where
  | refl (s : State) : Run s [] s
  | step {s t : State} {xs : List Event} (run : Run s xs t) (e : Event) (ok : t.Allows e) :
      Run s (xs ++ [e]) (t.after e)

/-- The requests of a history. -/
def requests (xs : List Event) : List Request :=
  xs.filterMap fun | .sent r => some r | _ => none

/-- The shapes that the runtime reported. -/
def reports (xs : List Event) : List PointerShape :=
  xs.filterMap fun | .report x => some x | _ => none

/-- The serials of the enter events. -/
def enters (xs : List Event) : List UInt32 :=
  xs.filterMap fun | .enter n => some n | _ => none

/-- The last shape reported. A new window has the arrow. -/
def lastReport (xs : List Event) : PointerShape :=
  xs.foldl (fun x e => match e with | .report y => y | _ => x) .arrow

/-- The serial of the latest enter event, or none if the pointer has left since. -/
def lastEnter (xs : List Event) : Option UInt32 :=
  xs.foldl (fun x e => match e with | .enter n => some n | .leave => none | _ => x) none

/-- The shape sent since the latest enter event. -/
def lastSent (xs : List Event) : Option PointerShape :=
  xs.foldl (fun x e => match e with | .sent r => some r.shape | .enter _ | .leave => none | _ => x) none

/-- The living device. -/
def lastDevice (xs : List Event) : Option (Handle "wp_cursor_shape_device_v1") :=
  xs.foldl (fun x e => match e with | .attached d => some d.handle | .detached => none | _ => x) none

/-- One event. -/
theorem Run.one {s : State} (e : Event) (ok : s.Allows e) : Run s [e] (s.after e) :=
  (Run.refl s).step e ok

/-- Histories follow each other. -/
theorem Run.trans {s t u : State} {xs ys : List Event} (h : Run s xs t) (k : Run t ys u) :
    Run s (xs ++ ys) u := by
  induction k with
  | refl => simpa using h
  | step _ e ok ih => rw [← List.append_assoc]; exact ih.step e ok

/-- A history without a report, an enter event or a request. Only objects come and go, and the
pointer may leave. -/
def Quiet (xs : List Event) : Prop := reports xs = [] ∧ enters xs = [] ∧ requests xs = []

/-- Quiet histories follow each other. -/
theorem Quiet.append {xs ys : List Event} (a : Quiet xs) (b : Quiet ys) : Quiet (xs ++ ys) := by
  obtain ⟨a₁,a₂,a₃⟩ := a
  obtain ⟨b₁,b₂,b₃⟩ := b
  simp_all [Quiet,reports,enters,requests]

/-- The global is bound only if the compositor offers it now. -/
theorem State.bind_run {s : State} {r : Registry.State lim} {out : Step lim} (ok : s.bind r = .ok out) :
    ∃ xs, Run s xs out.1 ∧ Quiet xs ∧ out.1.inside = s.inside ∧
      ∀ m, .bound m ∈ xs → out.2.1.global? m.global.name = some m.global := by
  unfold State.bind at ok
  split at ok
  · rename_i g gone _
    simp only [Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i made bound
    cases ok
    refine ⟨_,.one (.bound ⟨g,_⟩) ⟨(Registry.State.bound_global bound).2.1,gone⟩,⟨rfl,rfl,rfl⟩,rfl,?_⟩
    intro m h
    cases List.mem_singleton.mp h
    exact (Registry.State.bindGlobal_offers bound _).trans (Registry.State.bound_global bound).1
  · cases ok
    exact ⟨[],.refl _,⟨rfl,rfl,rfl⟩,rfl,nofun⟩

/-- A device changes no offer. -/
theorem State.attach_offers {s : State} {r : Registry.State lim} {p : Option (Handle "wl_pointer")}
    {out : Step lim} (ok : s.attach r p = .ok out) (n : UInt32) : out.2.1.global? n = r.global? n := by
  unfold State.attach at ok
  split at ok
  · simp only [Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i made
    split at ok <;> try contradiction
    cases ok
    exact Registry.State.child_offers made n
  · cases ok
    rfl

/-- A device is made only with a manager. -/
theorem State.attach_run {s : State} {r : Registry.State lim} {p : Option (Handle "wl_pointer")}
    {out : Step lim} (ok : s.attach r p = .ok out) :
    ∃ xs, Run s xs out.1 ∧ Quiet xs ∧ out.1.inside = s.inside ∧ ∀ m, .bound m ∉ xs := by
  unfold State.attach at ok
  split at ok
  · rename_i has none
    simp only [Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨_,.one (.attached _) ⟨by simp [has],none⟩,⟨rfl,rfl,rfl⟩,rfl,by simp⟩
  · cases ok
    exact ⟨[],.refl _,⟨rfl,rfl,rfl⟩,rfl,by simp⟩

/-- Without its pointer the device goes. -/
theorem State.detach_run {s : State} {r : Registry.State lim} {p : Option (Handle "wl_pointer")}
    {out : Step lim} (ok : s.detach r p = .ok out) :
    ∃ xs, Run s xs out.1 ∧ Quiet xs ∧ out.1.inside = s.inside ∧ (∀ m, .bound m ∉ xs) ∧
      (p = none → out.1.device = none) := by
  unfold State.detach at ok
  split at ok
  · cases ok
    exact ⟨[],.refl _,⟨rfl,rfl,rfl⟩,rfl,by simp,fun _ => by assumption⟩
  · split at ok
    · cases ok
      exact ⟨[],.refl _,⟨rfl,rfl,rfl⟩,rfl,by simp,by simp_all⟩
    · simp only [Bind.bind,Except.bind] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases ok
      exact ⟨_,.one .detached trivial,⟨rfl,rfl,rfl⟩,rfl,by simp,fun _ => rfl⟩

/-- The manager goes after the device. -/
theorem State.unbind_run {s : State} {r : Registry.State lim} {out : Step lim}
    (ok : s.unbind r = .ok out) :
    ∃ xs, Run s xs out.1 ∧ Quiet xs ∧ out.1.inside = s.inside ∧ (∀ m, .bound m ∉ xs) ∧
      out.1.manager = none ∧ out.1.device = none := by
  unfold State.unbind at ok
  simp only [Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i made gone
  obtain ⟨xs,run,quiet,same,free,all⟩ := detach_run gone
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine ⟨xs ++ [.unbound],run.step .unbound (all rfl),quiet.append ⟨rfl,rfl,rfl⟩,same,?_,rfl,all rfl⟩
    simpa using free
  · cases ok
    exact ⟨xs,run,quiet,same,free,Option.eq_none_iff_forall_ne_some.mpr ‹_›,all rfl⟩

/-- Following the seat is one event, or none. -/
theorem State.follow_run (s : State) (c : Change) :
    ∃ xs, Run s xs (s.follow c) ∧ reports xs = [] ∧ requests xs = [] ∧ (∀ m, .bound m ∉ xs) ∧
      enters xs = match c with | .enter n => [n] | _ => [] := by
  cases c with
  | stay => exact ⟨[],.refl _,rfl,rfl,by simp,rfl⟩
  | enter n => exact ⟨_,.one (.enter n) trivial,rfl,rfl,by simp,rfl⟩
  | leave => exact ⟨_,.one .leave trivial,rfl,rfl,by simp,rfl⟩

/-- A report is one event, or none. -/
theorem State.report_run (s : State) (x : Option PointerShape) :
    ∃ xs, Run s xs (s.report x) ∧ reports xs = x.toList ∧ requests xs = [] ∧ enters xs = [] ∧
      ∀ m, .bound m ∉ xs := by
  cases x with
  | none => exact ⟨[],.refl _,rfl,rfl,rfl,by simp⟩
  | some x => exact ⟨_,.one (.report x) trivial,rfl,rfl,rfl,by simp⟩

/-- Once a request is queued, nothing is missing. -/
theorem State.next_sent {s : State} {r : Request} (h : s.next = some r) : (s.sent r).next = none := by
  unfold State.next at h
  split at h <;> try contradiction
  split at h <;> cases h
  simp_all [State.next,State.sent]

end LeanGtk.Wayland.Cursor
