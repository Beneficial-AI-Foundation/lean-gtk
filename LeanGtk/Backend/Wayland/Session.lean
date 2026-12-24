import LeanGtk.Backend.Wayland.Presentation
import LeanGtk.Backend.Wayland.Seat

/-! # Single-window Wayland connection (Plan.md §3.4, §4.10 B-4 through B-9)

A turn carries its own wire bytes and mapping operations. Queue the bytes
once, attaching one descriptor at each allocation offset. Copy pixels before
sending the batch. Never infer permission to write from a frame callback.
Write only the areas that the reserved buffer missed since it was current.

The compositor decides when an image may be sent, and it asks for none while
nobody sees the window. At most one image waits for it. A newer one takes its
place and its damage (`Session.enqueue`, `LeanGtk.Spec.wayland_backlog_one`).
-/

namespace LeanGtk.Wayland

variable {lim : Limits}

/-- Immutable per-turn work for the driver. Allocate an exact-size file and
attach its fd at the indicated byte offset in this turn's display output.
Dispose only after processing all previous operations for this generation. -/
inductive Operation where
  | allocate (pool : Registry.Handle "wl_shm_pool") (size offset : Nat)
  | write (pool : Registry.Handle "wl_shm_pool") (offset : Nat) (pixels : ByteArray)
  | dispose (pool : Registry.Handle "wl_shm_pool")

/-- Logical dimensions and preferred numerator at publication, before
subsequent configure or monitor changes. -/
structure Geometry where
  width : Nat
  height : Nat
  preferred : UInt32 := 120
  deriving DecidableEq

/-- An image that the compositor has not asked for yet. The damage covers
each pixel that differs from the image sent last. Without it the whole image
does. -/
structure Waiting where
  /-- The logical size and the scale that the image was drawn for. -/
  geometry : Geometry
  /-- The pixels. -/
  image : Surface
  /-- What differs from the image sent last. `none` stands for everything. -/
  damage : Option IRect

/-- The damage as one rectangle. -/
def Waiting.area (q : Waiting) : IRect := q.damage.getD q.image.bounds

/-- The damage of a new image that takes the place of `old`. The compositor
never sees `old`, so its damage stays. After a change of size everything is
damaged. -/
def Waiting.merge (old : Option Waiting) (image : Surface) (damage : Option IRect) :
    Option IRect :=
  match old with
  | none => damage
  | some q =>
    if q.image.w = image.w ∧ q.image.h = image.h then
      match q.damage, damage with
      | some a, some b => some (a ∪ b)
      | _, _ => none
    else none

/-- One connection, one shell toplevel, at most one previous mapping still
awaiting releases, at most one image that waits for the compositor. -/
structure Session (lim : Limits) where
  client : Client.State lim
  presentation : Option (Presentation.State lim) := none
  seat : Option Seat.State := none
  shm : Option Shm.Binding := none
  geometry : Geometry
  pool : Option (Shm.Pool lim) := none
  draining : Option (Shm.Pool lim) := none
  /-- The newest image, if it is not sent yet. -/
  waiting : Option Waiting := none
  private history : Shm.History := {}
  private placed : Option Geometry := none
  display : ByteArray := {}
  operations : Array Operation := #[]
  uploaded : Bool := false
  events : List Event := []
  resize : Bool := false

namespace Session

private def bad := Error.protocol "Wayland"

/-- Clear only the transient output at the start of a new turn. -/
def clear (s : Session lim) : Session lim :=
  {s with display := {},operations := #[],uploaded := false,events := [],resize := false}

private def append (s : Session lim) (packets : Array ByteArray) : Result (Session lim) := do
  lim.check .displayReply (packets.foldl (fun n b => n + b.size) s.display.size)
  return {s with display := packets.foldl (· ++ ·) s.display}

/-- Append a request on the live window before any subsequent pool allocation.
This preserves both packet order and ancillary descriptor offsets. -/
def control (s : Session lim) (action : Client.Control) : Result (Session lim) := do
  let some p := s.presentation | throw (bad "control before window")
  s.append #[← s.client.control p.surface action]

/-- Begin the registry discovery round trip. -/
def start (lim : Limits) (e : Wire.Endian) (width height : Nat) : Result (Session lim) := do
  lim.check .side (max width height)
  if min width height == 0 then throw (bad "empty window")
  let (client,packets) ← Client.start lim e
  append {client,geometry := {width,height}} packets

private def install (s : Session lim) (o : Seat.Output lim) : Result (Session lim) := do
  let events := s.events ++ o.deliveries.toList.flatMap (·.events)
  lim.check .eventQueue events.length
  append {s with seat := some o.state,client.registry := o.registry,events} o.requests

private def bindSeat (s : Session lim) : Result (Session lim) := do
  if s.seat.isSome || (s.client.registry.find? "wl_seat" 5).isNone then return s
  s.install (← Seat.bindSeat s.client.registry)

private def openWindow (s : Session lim) (title appId : String) : Result (Session lim) := do
  let (r,b,packet) ← Shm.bindShm s.client.registry
  let s ← append {s with client.registry := r,shm := some b} #[packet]
  let s ← s.bindSeat
  let (client,w,packets) ← s.client.openWindow title appId
  let (r,p,extensions) ← Presentation.start client.registry w.surface
  append {s with client := {client with registry := r},presentation := some p} (packets ++ extensions)

private def busy (p : Shm.Pool lim) := p.first.busy || p.second.busy

private def destroy (s : Session lim) (p : Shm.Pool lim) : Result (Session lim) := do
  let (r,packets) ← p.destroy s.client.registry
  append {s with client.registry := r,operations := s.operations.push (.dispose p.handle)} packets

private def release (s : Session lim) (f : Wire.Frame) : Result (Session lim) := do
  if let some p := s.draining then
    if f.objectId == p.first.handle.id || f.objectId == p.second.handle.id then
      let p ← p.release s.client.registry f
      if busy p then return {s with draining := some p}
      return ← destroy {s with draining := none} p
  let some p := s.pool | throw (bad "unknown buffer")
  return {s with pool := some (← p.release s.client.registry f)}

/-- Return the exact ancillary payload needed for this event, even for
an in-flight keymap on a retired keyboard. Descriptors and byte fragments
are independent FIFOs. Consume the descriptor before discarding the event. -/
def keymapSize (s : Session lim) (f : Wire.Frame) : Result (Option Nat) := do
  let r := s.client.registry
  let some x := r.lookup f.objectId | throw (bad "unknown sender")
  if x.iface != "wl_keyboard" || f.opcode != 0 then return none
  let [.uint _,.fd 0,.uint size] ← Wire.Arguments.unpack lim r.endian
    ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f | throw (bad "invalid keymap")
  lim.check .displayReply size.toNat
  if size.toNat > 262144 then throw (.limitExceeded .displayReply size.toNat 262144)
  return some size.toNat

private def external (s : Session lim) (iface : String) (f : Wire.Frame)
    (keymap : Option ByteArray) : Result (Session lim) := do
  let some p := s.presentation | throw (bad "event before window")
  let r := s.client.registry
  match iface with
  | "wl_seat" | "wl_keyboard" | "wl_pointer" =>
    let some seat := s.seat | throw (bad "no seat")
    s.install (← seat.receive s.client (fun _ => some p.surface) f keymap)
  | "wl_shm" =>
    let some b := s.shm | throw (bad "missing binding")
    return {s with shm := some (← b.format r f)}
  | "wl_buffer" => s.release f
  | "wp_fractional_scale_v1" | "wl_callback" =>
    let (r,t,notice) ← p.receive r f
    let resize := match notice with
      | .preferred n => p.preferred != n && (s.client.presentable p.surface).isSome
      | .ready _ => false
    return {s with client.registry := r,presentation := some t,resize,geometry.preferred := t.preferred}
  | _ => throw (bad "unexpected live sender")

/-- Accept one complete frame after any ancillary read. Seat disappearance
cancels grabs and may bind the next available seat in the same turn. -/
def receive (s : Session lim) (title appId : String) (f : Wire.Frame)
    (keymap : Option ByteArray := none) : Result (Session lim) := do
  if (← s.keymapSize f) != keymap.map (·.size) then throw (bad "wrong descriptor payload")
  let o ← s.client.receive f
  let s ← append {s with client := o.state} o.requests
  match o.notice with
  | .ready => s.openWindow title appId
  | .configured w =>
    let width := if w.current.width == 0 then s.geometry.width else w.current.width
    let height := if w.current.height == 0 then s.geometry.height else w.current.height
    return {s with geometry := {s.geometry with width,height},resize := true}
  | .close _ => return {s with events := [⟨.window .closeRequested,false⟩]}
  | .external entry => s.external entry.iface f keymap
  | .core (.announced _) => if s.presentation.isSome then s.bindSeat else pure s
  | .core (.removed g) =>
    let some seat := s.seat | return s
    if seat.global != g then return s
    let s ← s.install (← seat.release s.client)
    bindSeat {s with seat := none}
  | _ => return s

/-- Hand over a completed runtime publication. It takes the place of an image
that still waits and takes over its damage, so any number of images may come
while the compositor asks for none. The optional damage covers each pixel that
changed since the image enqueued before this one. Without it the entire frame
is copied and damaged. Only an image that no buffer can hold is an error. -/
def enqueue (s : Session lim) (geometry : Geometry) (image : Surface)
    (damage : Option IRect := none) : Result (Session lim) := do
  lim.check .side (max image.w image.h)
  if 2 * image.bytes.size > 0x7fffffff then throw (bad "image too large for a buffer")
  return {s with waiting := some ⟨geometry,image,Waiting.merge s.waiting image damage⟩}

private def preparePool (s : Session lim) (b : Shm.Binding) (w h : Nat) :
    Result (Option (Session lim)) := do
  let mut t := s
  if let some p := s.pool then
    if p.width == w && p.height == h then
      return if p.first.busy && p.second.busy then none else some s
    if busy p then
      if s.draining.isSome then return none
      t := {s with draining := some p}
    else t ← s.destroy p
  let (r,p,plan) ← b.create t.client.registry w h
  let op := Operation.allocate p.handle p.size t.display.size
  let next ← append {t with client.registry := r,pool := some p,history := {},operations := t.operations.push op}
    #[plan.createPool,plan.first,plan.second]
  return some next

/-- Publish the waiting image if the compositor takes one. A missing format announcement,
busy pool or outstanding callback needs another server event, never a pump. -/
def flush (s : Session lim) : Result (Session lim) := do
  let some q := s.waiting | return s
  let some b := s.shm | return s
  let some p := s.presentation | return s
  if !b.argb || p.pending.isSome then return s
  let some t ← s.preparePool b q.image.w q.image.h | return s
  let some pool := t.pool | throw (bad "missing upload pool")
  -- A new viewport or density rescales every pixel on the screen.
  let damage := if t.placed == some q.geometry then q.area else q.image.bounds
  let pub ← p.refreshQueued t.client pool t.history q.geometry.preferred
    q.geometry.width q.geometry.height q.image damage
  let writes := pub.patches.map fun x => Operation.write pub.upload.pool x.offset x.bytes
  append {t with
    client.registry := pub.registry,pool := some pub.pool,presentation := some pub.state
    history := pub.history,placed := some q.geometry
    operations := t.operations ++ writes,uploaded := true
    waiting := none} pub.requests

/-- An image fits a buffer: both sides are within the limit, and the two
buffers of a pool stay within a signed 32-bit length. -/
def Fits (lim : Limits) (image : Surface) : Prop :=
  image.w ≤ lim.side ∧ image.h ≤ lim.side ∧ 2 * image.bytes.size ≤ 0x7fffffff

/-- What waits already has no influence on whether an image is taken. The
session changes in nothing but the waiting image. -/
theorem enqueue_fits (s : Session lim) (g : Geometry) {image : Surface} (damage : Option IRect)
    (fits : Fits lim image) : s.enqueue g image damage =
      .ok {s with waiting := some ⟨g,image,Waiting.merge s.waiting image damage⟩} := by
  obtain ⟨w,h,n⟩ := fits
  have side : lim.check .side (max image.w image.h) = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (show max image.w image.h ≤ lim.side by omega)
  unfold enqueue
  simp only [side,bind,Except.bind,pure,Except.pure]
  rw [ite_eq_right (by omega)]

/-- While a frame callback is outstanding nothing is sent. -/
theorem flush_blocked {s : Session lim} {p : Presentation.State lim}
    (live : s.presentation = some p) (waiting : p.pending.isSome = true) : s.flush = .ok s := by
  unfold flush
  cases s.waiting with
  | none => rfl
  | some q =>
    cases s.shm with
    | none => rfl
    | some b => simp [live,waiting,pure,Except.pure]

private theorem append_ok {s t : Session lim} {packets : Array ByteArray}
    (ok : s.append packets = .ok t) :
    t = {s with display := packets.foldl (· ++ ·) s.display} := by
  simp only [append,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · cases ok; rfl

/-- A flush changes nothing, or it publishes the waiting image. The damage is
that of the waiting image, or the whole image. -/
theorem flush_sends {s t : Session lim} (ok : s.flush = .ok t) :
    t = s ∨ ∃ q p c pool history damage,
      ∃ pub : Presentation.Refreshed lim,
      s.waiting = some q ∧ s.presentation = some p ∧ p.pending = none ∧
      Presentation.State.refreshQueued p c pool history q.geometry.preferred
        q.geometry.width q.geometry.height q.image damage = .ok pub ∧
      (damage = q.area ∨ damage = q.image.bounds) ∧
      t.waiting = none ∧ t.presentation = some pub.state ∧ t.pool = some pub.pool ∧
      (∃ before : Array Operation, t.operations =
        before ++ (pub.patches.map fun x => Operation.write pub.upload.pool x.offset x.bytes)) ∧
      ∃ before, t.display = pub.requests.foldl (· ++ ·) before := by
  unfold flush at ok
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .inl rfl)
    | (rename_i q waits _ b _ _ p live ready _ _ u _ _ pool _ _ pub sent
       cases append_ok ok
       have idle : p.pending = none := by
         cases k : p.pending with
         | none => rfl
         | some => simp [k] at ready
       refine .inr ⟨q,p,_,pool,_,_,pub,waits,live,idle,sent,?_,rfl,rfl,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩
       split
       · exact .inl rfl
       · exact .inr rfl)

/-- On graceful termination release idle resources, retire callbacks and
destroy the shell. Disconnect reclaims any still-busy buffers and mappings. -/
def finish (s : Session lim) : Result (Session lim) := do
  let mut t := s
  if let some seat := s.seat then
    let o ← seat.release s.client
    t ← append {s with seat := none,client.registry := o.registry} o.requests
  if let some pool := s.pool then
    if !busy pool then t ← t.destroy pool
  if let some p := s.presentation then
    let (r,a) ← p.finish t.client.registry
    let c := {t.client with registry := r}
    let (c,b) ← c.closeWindow p.surface
    let (c,d) ← c.finish
    t ← append {t with client := c,presentation := none} (a ++ b.push d)
  return {t with waiting := none}

end Session
end LeanGtk.Wayland
