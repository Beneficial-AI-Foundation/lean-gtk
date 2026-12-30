import LeanGtk.Backend.Wayland.DataDevice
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

The shape of the pointer is `Backend/Wayland/Cursor.lean`. `report` keeps what the runtime says and
`showPointer` sends it.

**The clipboard** is `Backend/Wayland/DataDevice.lean` (docs/wayland-clipboard-plan.md §5.6). Its device
is made after the seat and goes before it. `copy` takes the serial that the seat remembers. `read` adds
an `Operation.receive`. `ancillary` says which frame needs a descriptor and what for. Ask it before
`receive`, and serve the oldest descriptor in between.

**Key repeat.** The compositor sends only the press and the release of a held key. `clock` tells the time
from which the repeats of a press count, `repeatAt` says when the next one is due, and `again` makes it.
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
  /-- Make a pipe and attach its write end to the byte at this offset of the output. The text of the
  clipboard comes out of the other end. -/
  | receive (offset : Nat)

/-- What the oldest descriptor is for, if a frame needs one. -/
inductive Ancillary (lim : Limits) where
  /-- Read a keymap of exactly this size. -/
  | keymap (size : Nat)
  /-- Write the text of a copy, then close the descriptor. -/
  | sink (payload : Clipboard.Payload lim)
  /-- Close the descriptor. -/
  | discard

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
  /-- The shape of the pointer over the window. -/
  cursor : Cursor.State := {}
  /-- The clipboard objects of the seat. -/
  clipboard : DataDevice.State lim := {}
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
  /-- The time of the host in nanoseconds, as the driver told it last. -/
  now : Nat := 0

/-- What became of a copy or of a read. A refusal ends nothing. -/
inductive Answer (lim : Limits) where
  /-- The requests are in the output. -/
  | done (session : Session lim)
  /-- Nothing was sent, for this reason. -/
  | refused (why : Error)

/-- The session after an answer. A refusal changes nothing. -/
def Answer.after (s : Session lim) : Answer lim → Session lim
  | .done t => t
  | .refused _ => s

namespace Session

private def bad := Error.protocol "Wayland"

/-- Clear only the transient output at the start of a new turn. -/
def clear (s : Session lim) : Session lim :=
  {s with display := {},operations := #[],uploaded := false,events := [],resize := false}

private def append (s : Session lim) (packets : Array ByteArray) : Result (Session lim) := do
  lim.check .displayReply (packets.foldl (fun n b => n + b.size) s.display.size)
  return {s with display := packets.foldl (· ++ ·) s.display}

private theorem append_ok {s t : Session lim} {packets : Array ByteArray}
    (ok : s.append packets = .ok t) :
    t = {s with display := packets.foldl (· ++ ·) s.display} := by
  simp only [append,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · cases ok; rfl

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
  -- The device of the shapes goes before its pointer and comes after it.
  let (c,r,before) ← (s.cursor.follow o.crossing).detach o.registry o.state.pointer
  let (c,r,after) ← c.attach r o.state.pointer
  append {s with seat := some o.state,client.registry := r,events,cursor := c}
    (before ++ o.requests ++ after)

/-- Tell the time of the host. The repeats of a key that is pressed next count from it. -/
def clock (s : Session lim) (now : Nat) : Session lim := {s with now}

/-- When the held key repeats next. Without such a key there is no time. -/
def repeatAt (s : Session lim) : Option Nat := s.seat.bind (·.repeats.due)

/-- Repeat the held key if its time has come. Then its events are in `events`, and the next repeat is
later than `now`. -/
def again (s : Session lim) (now : Nat) : Result (Session lim) := do
  let some seat := s.seat | return s
  s.install (← seat.again s.client now)

private def bindSeat (s : Session lim) : Result (Session lim) := do
  if s.seat.isSome || (s.client.registry.find? "wl_seat" 5).isNone then return s
  s.install (← Seat.bindSeat s.client.registry)

private def bindCursor (s : Session lim) : Result (Session lim) := do
  let (c,r,a) ← s.cursor.bind s.client.registry
  let (c,r,b) ← c.attach r (s.seat.bind (·.pointer))
  append {s with client.registry := r,cursor := c} (a ++ b)

private def unbindCursor (s : Session lim) : Result (Session lim) := do
  let (c,r,a) ← s.cursor.unbind s.client.registry
  append {s with client.registry := r,cursor := c} a

-- The compositor takes a global back. If it was the one of the shapes, another one may do.
private def swapCursor (s : Session lim) (g : Registry.Global) : Result (Session lim) := do
  if s.cursor.manager.any (·.global == g) then return ← (← s.unbindCursor).bindCursor
  return s

/-- Keep the shape that the runtime reported. Nothing is sent yet. -/
def report (s : Session lim) (shape : Option PointerShape) : Session lim :=
  {s with cursor := s.cursor.report shape}

/-- Send the shape of the pointer if the compositor does not have it yet. -/
def showPointer (s : Session lim) : Result (Session lim) :=
  match s.cursor.next with
  | none => .ok s
  | some r => do
    append {s with cursor := s.cursor.sent r} #[← r.encode lim s.client.registry.endian]

private def adopt (s : Session lim) (o : DataDevice.Output lim) : Result (Session lim) :=
  append {s with client.registry := o.registry,clipboard := o.state} o.packets

-- Bind the global, if there is a seat, and make the device for it.
private def bindClipboard (s : Session lim) : Result (Session lim) := do
  let some seat := s.seat | return s
  let s ← s.adopt (← s.clipboard.bind s.client.registry)
  s.adopt (← s.clipboard.attach s.client.registry seat.seat)

private def dropClipboard (s : Session lim) : Result (Session lim) := do
  s.adopt (← s.clipboard.release s.client.registry)

/-- Offer a text to the other programs, with the serial that the seat remembers. Without a device or
before the first key, button or keyboard-enter event the answer is a refusal. If the last copy had the
same serial, its source gets the new text and nothing is sent. That is a success too. -/
def copy (s : Session lim) (payload : Clipboard.Payload lim) : Result (Answer lim) :=
  match s.clipboard.device,s.seat.bind (·.serial) with
  | none,_ => .ok (.refused (.unsupported "Wayland clipboard without a data device"))
  | some _,none => .ok (.refused (.unsupported "Wayland copy before any input"))
  | some _,some serial => do
    return .done (← s.adopt (← s.clipboard.copy s.client.registry payload serial))

/-- The actual service path retains the range of the selection request
while its individual packets are still available. Refusal, encoding error
and replacement without another request yield no range. -/
def copyLocated (s : Session lim) (payload : Clipboard.Payload lim) :
    Result (Answer lim) × Option DataDevice.Claim :=
  match s.clipboard.device,s.seat.bind (·.serial) with
  | none,_ => (.ok (.refused (.unsupported "Wayland clipboard without a data device")),none)
  | some _,none => (.ok (.refused (.unsupported "Wayland copy before any input")),none)
  | some _,some serial =>
    match s.clipboard.copy s.client.registry payload serial with
    | .error e => (.error e,none)
    | .ok out =>
      match s.adopt out with
      | .error e => (.error e,none)
      | .ok t =>
        (.ok (.done t),DataDevice.locate s.display.size out.requests out.packets.toList)

/-- Tracking packet boundaries preserves the public answer, including
the exact refusal and every failure in the checked append. -/
theorem copyLocated_answer (s : Session lim) (payload : Clipboard.Payload lim) :
    (s.copyLocated payload).1 = s.copy payload := by
  simp only [copyLocated,copy,bind,Except.bind,pure,Except.pure]
  repeat' first | rfl | split
  all_goals simp_all

/-- The marker tracks the exact selection packet in the returned display.
A replacement keeps the source and display, even for an empty text. -/
theorem copyLocated_done {s t : Session lim} {payload : Clipboard.Payload lim}
    (ok : s.copy payload = .ok (.done t)) :
    (∃ x serial, s.clipboard.holder s.client.registry serial = some x ∧
      s.seat.bind (·.serial) = some serial ∧ (s.copyLocated payload).2 = none ∧
      t.clipboard.source = some {x with payload} ∧ t.display = s.display) ∨
    (∃ c d, (s.copyLocated payload).2 = some c ∧ s.clipboard.device = some d ∧
      c.device = d.handle ∧ s.seat.bind (·.serial) = some c.serial ∧
      t.clipboard.source = some ⟨c.source,payload,c.serial⟩ ∧
      s.display.size ≤ c.start ∧ c.In lim t.client.registry.endian t.display) := by
  rw [← copyLocated_answer] at ok
  unfold copyLocated at ok ⊢
  split at ok <;> try cases ok
  rename_i d serial dev seat
  split at ok <;> try cases ok
  rename_i out made
  split at ok <;> try cases ok
  rename_i u adopted
  rw [append_ok adopted]
  simp only [dev,seat]
  rcases DataDevice.State.copy_frame made s.display with
      ⟨x,held,source,_,_,mark,eq⟩ | ⟨c,device,_,mark,has,_,handle,num,bound,source,inside,_⟩
  · exact .inl ⟨x,serial,held,rfl,mark,source,eq⟩
  · subst serial
    exact .inr ⟨c,device,mark,dev.symm.trans has,handle,rfl,source,
      bound,inside⟩

/-- Ask for the text of the clipboard. The operation `receive` says where its pipe belongs. Without a
device or without a text the answer is a refusal. -/
def read (s : Session lim) : Result (Answer lim) := do
  if s.clipboard.device.isNone then
    return .refused (.unsupported "Wayland clipboard without a data device")
  let o ← s.clipboard.read s.client.registry s.display.size
  let some (.fetch offset) := o.order | return .refused (.notFound "text on the Wayland clipboard")
  let t ← s.adopt o
  return .done {t with operations := t.operations.push (.receive offset)}

private def openWindow (s : Session lim) (title appId : String) : Result (Session lim) := do
  let (r,b,packet) ← Shm.bindShm s.client.registry
  let s ← append {s with client.registry := r,shm := some b} #[packet]
  let s ← s.bindSeat
  let (client,w,packets) ← s.client.openWindow title appId
  let (r,p,extensions) ← Presentation.start client.registry w.surface
  let s ← append {s with client := {client with registry := r},presentation := some p}
    (packets ++ extensions)
  (← s.bindCursor).bindClipboard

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

-- The frame goes to the clipboard objects. Without their global there are none, not even dead ones.
private def forClipboard (s : Session lim) (f : Wire.Frame) : Bool :=
  2 < f.objectId && s.clipboard.manager.isSome && DataDevice.handles s.client.registry f

/-- Return the exact ancillary payload needed for this event, even for
an in-flight keymap on a retired keyboard. Descriptors and byte fragments
are independent FIFOs. Consume the descriptor before discarding the event.
The descriptor of a clipboard text is no keymap. `ancillary` knows both. -/
def keymapSize (s : Session lim) (f : Wire.Frame) : Result (Option Nat) := do
  if s.forClipboard f then return none
  let r := s.client.registry
  let some x := r.lookup f.objectId | throw (bad "unknown sender")
  if x.iface != "wl_keyboard" || f.opcode != 0 then return none
  let [.uint _,.fd 0,.uint size] ← Wire.Arguments.unpack lim r.endian
    ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f | throw (bad "invalid keymap")
  lim.check .displayReply size.toNat
  if size.toNat > 262144 then throw (.limitExceeded .displayReply size.toNat 262144)
  return some size.toNat

/-- Which descriptor this frame needs and what for. Serve the oldest one that arrived, and then pass the
frame to `receive`, with the bytes if it is a keymap. A `send` needs its descriptor also after its source
was destroyed. -/
def ancillary (s : Session lim) (f : Wire.Frame) : Result (Option (Ancillary lim)) := do
  if s.forClipboard f then
    return match ← s.clipboard.descriptor s.client.registry f with
      | some (.sink payload) => some (.sink payload)
      | some .discard => some .discard
      | some (.fetch _) | none => none
  return (← s.keymapSize f).map .keymap

-- The keyboard has left the window, or it is gone.
private def unfocused (iface : String) (f : Wire.Frame) (before after : Seat.State) : Bool :=
  (iface == "wl_keyboard" && f.opcode == 2) || (before.focus.isSome && after.focus.isNone) ||
    (before.keyboard.isSome && after.keyboard.isNone)

private def seatEvent (s : Session lim) (window : Registry.Handle "wl_surface") (iface : String)
    (f : Wire.Frame) (keymap : Option ByteArray) : Result (Session lim) := do
  let some seat := s.seat | throw (bad "no seat")
  let o ← seat.receive s.client (fun _ => some window) f keymap s.now
  let t ← s.install o
  if unfocused iface f seat o.state then t.adopt (← t.clipboard.unfocus t.client.registry)
  else return t

private def external (s : Session lim) (iface : String) (f : Wire.Frame)
    (keymap : Option ByteArray) : Result (Session lim) := do
  let some p := s.presentation | throw (bad "event before window")
  let r := s.client.registry
  match iface with
  | "wl_seat" | "wl_keyboard" | "wl_pointer" =>
    s.seatEvent p.surface iface f keymap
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
cancels grabs and may bind the next available seat in the same turn. Frames
for clipboard objects come first, because `Client.State.receive` drops
those for destroyed objects. -/
def receive (s : Session lim) (title appId : String) (f : Wire.Frame)
    (keymap : Option ByteArray := none) : Result (Session lim) := do
  if (← s.keymapSize f) != keymap.map (·.size) then throw (bad "wrong descriptor payload")
  if s.forClipboard f then return ← s.adopt (← s.clipboard.receive s.client.registry f)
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
  | .core (.announced _) => 
    if s.presentation.isSome then (← (← s.bindSeat).bindCursor).bindClipboard else pure s
  | .core (.removed g) =>
    if let some seat := s.seat then
      if seat.global == g then
        let s ← s.dropClipboard
        let s ← s.install (← seat.release s.client)
        return ← (← bindSeat {s with seat := none,cursor := s.cursor.follow .leave}).bindClipboard
    s.swapCursor g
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

private def leaveSeat (s : Session lim) : Result (Session lim) := do
  let some seat := s.seat | return s
  let o ← seat.release s.client
  append {s with seat := none,client.registry := o.registry} o.requests

private def dropPool (s : Session lim) : Result (Session lim) := do
  let some pool := s.pool | return s
  if busy pool then return s
  s.destroy pool

private def closeShell (s : Session lim) : Result (Session lim) := do
  let some p := s.presentation | return s
  let (r,a) ← p.finish s.client.registry
  let c := {s.client with registry := r}
  let (c,b) ← c.closeWindow p.surface
  let (c,d) ← c.finish
  append {s with client := c,presentation := none} (a ++ b.push d)

/-- On graceful termination release idle resources, retire callbacks and
destroy the shell. Disconnect reclaims any still-busy buffers and mappings.
The objects of the pointer shapes go first, before the pointer. Then the
clipboard goes, before the seat. Its manager stays, because the protocol
has no request to destroy it. -/
def finish (s : Session lim) : Result (Session lim) := do
  let s ← s.unbindCursor
  let s ← s.dropClipboard
  let s ← {s with cursor := s.cursor.follow .leave}.leaveSeat
  let s ← s.dropPool
  return {← s.closeShell with waiting := none}

/-! ## What becomes of the pointer -/

private theorem append_same {s t : Session lim} {packets : Array ByteArray}
    (ok : s.append packets = .ok t) : t.cursor = s.cursor ∧ t.seat = s.seat ∧ t.client = s.client := by
  rw [append_ok ok]
  exact ⟨rfl,rfl,rfl⟩

/-- This frame is an enter event of the living pointer of the seat, with this serial. -/
def Entered (s : Session lim) (f : Wire.Frame) (serial : UInt32) : Prop :=
  ∃ seat h id x y, s.seat = some seat ∧ seat.pointer = some h ∧ f.objectId = h.id ∧
    (s.client.registry.resolve h).isSome ∧
    Wire.Arguments.unpack lim s.client.registry.endian
      ⟨h.id,0,[.uint,.object false,.fixed,.fixed]⟩ f = .ok [.uint serial,.object id,.fixed x,.fixed y]

/-- The shapes and the seat agree whether the pointer is over the window. -/
def Aligned (s : Session lim) : Prop :=
  s.cursor.inside.isSome = s.seat.any (·.hover.isSome)

/-- The pointer goes from `s` to `t`. Enter events satisfy `enter`, a bound global satisfies `bind`.
There is neither a report nor a request about a shape. -/
def Path (s t : Session lim) (enter : UInt32 → Prop) (bind : Cursor.Manager → Prop) : Prop :=
  (∃ xs, Cursor.Run s.cursor xs t.cursor ∧ Cursor.reports xs = [] ∧ Cursor.requests xs = [] ∧
    (∀ n ∈ Cursor.enters xs, enter n) ∧ ∀ m, .bound m ∈ xs → bind m) ∧ (s.Aligned → t.Aligned)

private abbrev never {α : Type} : α → Prop := fun _ => False

private theorem Path.same {s t : Session lim} {e : UInt32 → Prop} {b : Cursor.Manager → Prop}
    (a : t.cursor = s.cursor) (h : t.seat = s.seat) : Path s t e b := by
  refine ⟨⟨[],a ▸ .refl _,rfl,rfl,nofun,nofun⟩,?_⟩
  unfold Aligned
  rw [a,h]
  exact id

private theorem Path.trans {s t u : Session lim} {e : UInt32 → Prop} {b : Cursor.Manager → Prop}
    (h : Path s t e b) (k : Path t u e b) : Path s u e b := by
  obtain ⟨⟨xs,run,r,q,ent,bnd⟩,al⟩ := h
  obtain ⟨⟨ys,run',r',q',ent',bnd'⟩,al'⟩ := k
  refine ⟨⟨xs ++ ys,run.trans run',?_,?_,?_,?_⟩,fun a => al' (al a)⟩
  · simp_all [Cursor.reports]
  · simp_all [Cursor.requests]
  · intro n h
    simp only [Cursor.enters,List.filterMap_append,List.mem_append] at h
    exact h.elim (ent n) (ent' n)
  · intro m h
    exact (List.mem_append.mp h).elim (bnd m) (bnd' m)

private theorem Path.mono {s t : Session lim} {e e' : UInt32 → Prop} {b b' : Cursor.Manager → Prop}
    (h : Path s t e b) (x : ∀ n, e n → e' n) (y : ∀ m, b m → b' m) : Path s t e' b' := by
  obtain ⟨⟨xs,run,r,q,ent,bnd⟩,al⟩ := h
  exact ⟨⟨xs,run,r,q,fun n h => x n (ent n h),fun m h => y m (bnd m h)⟩,al⟩

private theorem install_path {s t : Session lim} {o : Seat.Output lim} {e : UInt32 → Prop}
    (ok : s.install o = .ok t)
    (stay : o.crossing = .stay → s.Aligned → s.cursor.inside.isSome = o.state.hover.isSome)
    (leave : o.crossing = .leave → o.state.hover = none)
    (enter : ∀ n, o.crossing = .enter n → e n ∧ o.state.hover.isSome) :
    Path s t e never ∧ t.seat = some o.state := by
  simp only [install,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i gone _ _ made
  cases append_ok ok
  obtain ⟨as,run₀,r₀,q₀,b₀,e₀⟩ := s.cursor.follow_run o.crossing
  obtain ⟨xs,run₁,⟨r₁,e₁,q₁⟩,i₁,b₁,_⟩ := Cursor.State.detach_run gone
  obtain ⟨ys,run₂,⟨r₂,e₂,q₂⟩,i₂,b₂⟩ := Cursor.State.attach_run made
  refine ⟨⟨⟨as ++ xs ++ ys,(run₀.trans run₁).trans run₂,?_,?_,?_,?_⟩,?_⟩,rfl⟩
  · simp_all [Cursor.reports]
  · simp_all [Cursor.requests]
  · intro n h
    have only : Cursor.enters (as ++ xs ++ ys) = Cursor.enters as := by
      simp_all [Cursor.enters]
    rw [only,e₀] at h
    split at h
    · next eq => cases List.mem_singleton.mp h; exact (enter _ eq).1
    · contradiction
  · intro m h
    simp only [List.mem_append,b₀,b₁,b₂,or_false] at h
  · intro al
    unfold Aligned
    simp only [i₂,i₁,Option.any_some]
    cases eq : o.crossing with
    | stay => exact stay eq al
    | leave => simp [Cursor.State.follow,leave eq]
    | enter n => simp [Cursor.State.follow,(enter n eq).2]

private theorem bindSeat_path {s t : Session lim} {e : UInt32 → Prop} (ok : s.bindSeat = .ok t) :
    Path s t e never := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .same rfl rfl
  · rename_i fresh
    split at ok <;> try contradiction
    rename_i bound
    obtain ⟨a,b⟩ := Seat.bindSeat_outside bound
    refine (install_path ok ?_ ?_ ?_).1
    · intro _ al
      unfold Aligned at al
      cases h : s.seat <;> simp_all
    · intro h; rw [a] at h; contradiction
    · intro n h; rw [a] at h; contradiction

private theorem bindCursor_path {s t : Session lim} {e : UInt32 → Prop} (ok : s.bindCursor = .ok t) :
    Path s t e fun m => t.client.registry.global? m.global.name = some m.global := by
  simp only [bindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i found _ _ made
  cases append_ok ok
  obtain ⟨xs,run₁,q₁,i₁,b₁⟩ := Cursor.State.bind_run found
  obtain ⟨ys,run₂,q₂,i₂,b₂⟩ := Cursor.State.attach_run made
  obtain ⟨r,n,q⟩ := q₁.append q₂
  refine ⟨⟨xs ++ ys,run₁.trans run₂,r,q,by simp [n],?_⟩,?_⟩
  · intro m h
    rcases List.mem_append.mp h with h | h
    · exact (Cursor.State.attach_offers made _).trans (b₁ m h)
    · exact (b₂ m h).elim
  · unfold Aligned
    simp only [i₂,i₁]
    exact id

private theorem bindCursor_seat {s t : Session lim} (ok : s.bindCursor = .ok t) : t.seat = s.seat := by
  simp only [bindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  exact (append_same ok).2.1

private theorem unbindCursor_path {s t : Session lim} {e : UInt32 → Prop}
    (ok : s.unbindCursor = .ok t) :
    Path s t e never ∧ t.cursor.manager = none ∧ t.cursor.device = none ∧ t.seat = s.seat := by
  simp only [unbindCursor,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i gone
  cases append_ok ok
  obtain ⟨xs,run,⟨r,n,q⟩,i,b,m,d⟩ := Cursor.State.unbind_run gone
  refine ⟨⟨⟨xs,run,r,q,by simp [n],fun m h => b m h⟩,?_⟩,m,d,rfl⟩
  unfold Aligned
  simp only [i]
  exact id

private theorem adopt_same {s t : Session lim} {o : DataDevice.Output lim} (ok : s.adopt o = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  rw [append_ok ok]
  exact ⟨rfl,rfl⟩

private theorem bindClipboard_same {s t : Session lim} (ok : s.bindClipboard = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat ∧
      ∀ n, t.client.registry.global? n = s.client.registry.global? n := by
  simp only [bindClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · repeat (split at ok <;> try contradiction)
    rename_i a bound _ _ b _ c attached
    have x := adopt_same b
    have y := adopt_same ok
    refine ⟨y.1.trans x.1,y.2.trans x.2,fun n => ?_⟩
    rw [append_ok ok]
    refine (DataDevice.State.attach_offers attached n).trans ?_
    rw [append_ok b]
    exact DataDevice.State.bind_offers bound n
  · cases ok; exact ⟨rfl,rfl,fun _ => rfl⟩

private theorem Path.offers {s t u : Session lim} {e : UInt32 → Prop}
    (h : Path s t e fun m => t.client.registry.global? m.global.name = some m.global)
    (ok : t.bindClipboard = .ok u) :
    Path s u e fun m => u.client.registry.global? m.global.name = some m.global := by
  have x := bindClipboard_same ok
  exact (h.mono (fun _ => id) fun m k => (x.2.2 _).trans k).trans (.same x.1 x.2.1)

private theorem dropClipboard_same {s t : Session lim} (ok : s.dropClipboard = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [dropClipboard,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact adopt_same ok

private theorem swapCursor_path {s t : Session lim} {g : Registry.Global} {e : UInt32 → Prop}
    (ok : s.swapCursor g = .ok t) :
    Path s t e fun m => t.client.registry.global? m.global.name = some m.global := by
  simp only [swapCursor,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i gone
    exact ((unbindCursor_path gone).1.mono (fun _ => id) nofun).trans (bindCursor_path ok)
  · cases ok; exact .same rfl rfl

private theorem swapCursor_seat {s t : Session lim} {g : Registry.Global}
    (ok : s.swapCursor g = .ok t) : t.seat = s.seat := by
  simp only [swapCursor,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    exact (bindCursor_seat ok).trans (unbindCursor_path (e := never) ‹_›).2.2.2
  · cases ok; rfl

private theorem openWindow_path {s t : Session lim} {title app : String} {e : UInt32 → Prop}
    (ok : s.openWindow title app = .ok t) :
    Path s t e fun m => t.client.registry.global? m.global.name = some m.global := by
  simp only [openWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shm
  split at ok <;> try contradiction
  rename_i seat
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shown
  split at ok <;> try contradiction
  rename_i bound
  have a := append_same shm
  have b := append_same shown
  refine Path.offers ?_ ok
  exact .trans (.same a.1 a.2.1) <| .trans ((bindSeat_path seat).mono (fun _ => id) nofun) <|
    .trans (.same b.1 b.2.1) (bindCursor_path bound)

private theorem release_same {s t : Session lim} {f : Wire.Frame} (ok : s.release f = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [release,destroy,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (have a := append_same ok; exact ⟨a.1,a.2.1⟩)

private theorem seat_path {s t : Session lim} {seat : Seat.State} {lookup : Seat.Lookup}
    {f : Wire.Frame} {keymap : Option ByteArray} {now : Nat} {o : Seat.Output lim}
    (has : s.seat = some seat) (got : seat.receive s.client lookup f keymap now = .ok o) (ok : s.install o = .ok t) :
    Path s t (s.Entered f) never := by
  have h := Seat.State.receive_followed got
  unfold Seat.Followed at h
  refine (install_path ok ?_ ?_ ?_).1
  · intro eq al
    rw [eq] at h
    unfold Aligned at al
    rw [al,has,h]
    rfl
  · intro eq
    rw [eq] at h
    exact h
  · intro n eq
    rw [eq] at h
    obtain ⟨over,p,id,x,y,rest⟩ := h
    exact ⟨⟨seat,p,id,x,y,has,rest⟩,over⟩

private theorem seatEvent_ok {s t : Session lim} {window : Registry.Handle "wl_surface"}
    {iface : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.seatEvent window iface f keymap = .ok t) : ∃ seat o u, s.seat = some seat ∧
      seat.receive s.client (fun _ => some window) f keymap s.now = .ok o ∧ s.install o = .ok u ∧
      (t = u ∨ ∃ x, u.clipboard.unfocus u.client.registry = .ok x ∧ u.adopt x = .ok t) := by
  simp only [seatEvent,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  refine ⟨_,_,_,‹_›,‹_›,‹_›,?_⟩
  split at ok
  · split at ok <;> try contradiction
    exact .inr ⟨_,‹_›,ok⟩
  · cases ok; exact .inl rfl

private theorem external_path {s t : Session lim} {iface : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.external iface f keymap = .ok t) :
    Path s t (s.Entered f) never := by
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    first
      | (have a := release_same ok; exact .same a.1 a.2)
      | (have parts := seatEvent_ok ok
         obtain ⟨seat,o,u,has,got,done,last⟩ := parts
         have h := seat_path has got done
         rcases last with rfl | ⟨x,_,last⟩
         · exact h
         · have a := adopt_same last
           exact h.trans (.same a.1 a.2))
      | (split at ok <;> try contradiction
         first
           | (cases ok; exact .same rfl rfl)
           | (split at ok <;> try contradiction
              cases ok; exact .same rfl rfl))

private theorem leave_path (s : Session lim) {e : UInt32 → Prop} {b : Cursor.Manager → Prop} :
    Path s {s with seat := none,cursor := s.cursor.follow .leave} e b := by
  obtain ⟨xs,run,r,q,b,n⟩ := s.cursor.follow_run .leave
  exact ⟨⟨xs,run,r,q,by simp [n],fun m h => (b m h).elim⟩,fun _ => rfl⟩

private theorem release_path {s t : Session lim} {seat : Seat.State} {o : Seat.Output lim}
    {e : UInt32 → Prop} (has : s.seat = some seat) (got : seat.release s.client = .ok o)
    (ok : s.install o = .ok t) : Path s t e never := by
  have h := Seat.State.release_followed got
  refine (install_path ok ?_ ?_ ?_).1
  · intro eq al
    unfold Aligned at al
    rcases h with h | h
    · rw [al,has,h.2]; rfl
    · rw [eq] at h; cases h.1
  · intro eq
    rcases h with h | h
    · rw [eq] at h; cases h.1
    · exact h.2
  · intro n eq
    rcases h with h | h <;> rw [eq] at h <;> cases h.1

/-- A repeat is no enter event, and it binds nothing. -/
theorem again_path {s t : Session lim} {now : Nat} (ok : s.again now = .ok t) :
    Path s t (fun _ => False) fun _ => False := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i seat has
    split at ok <;> try contradiction
    rename_i got
    have h := Seat.State.again_followed got
    refine (install_path ok ?_ ?_ ?_).1
    · intro eq al
      unfold Aligned at al
      rcases h with h | h
      · rw [al,has,h.2]; rfl
      · rw [eq] at h; cases h.1
    · intro eq
      rcases h with h | h
      · rw [eq] at h; cases h.1
      · exact h.2
    · intro n eq
      rcases h with h | h <;> rw [eq] at h <;> cases h.1
  · cases ok
    exact .same rfl rfl

/-- A new connection has no objects for shapes and no seat. -/
theorem start_cursor {e : Wire.Endian} {w h : Nat} {s : Session lim} (ok : start lim e w h = .ok s) :
    s.cursor = {} ∧ s.Aligned := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  have a := append_same ok
  refine ⟨a.1,?_⟩
  unfold Aligned
  rw [a.1,a.2.1]
  rfl

/-- A frame from the compositor. The pointer enters only if the frame says so, and a global is bound
only if it is offered. -/
theorem receive_path {s t : Session lim} {title app : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.receive title app f keymap = .ok t) :
    Path s t (s.Entered f) fun m => t.client.registry.global? m.global.name = some m.global := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    have a := adopt_same ok
    exact .same a.1 a.2
  split at ok <;> try contradiction
  rename_i o got
  split at ok <;> try contradiction
  rename_i u sent
  have a := append_same sent
  have first {b : Cursor.Manager → Prop} : Path s u (s.Entered f) b := .same a.1 a.2.1
  refine first.trans ?_
  split at ok
  · exact openWindow_path ok
  · cases ok; exact .same rfl rfl
  · cases ok; exact .same rfl rfl
  · rename_i entry other
    have same : u.client = s.client := a.2.2.trans (Client.State.receive_external got other)
    refine (external_path ok).mono (fun n => ?_) nofun
    unfold Entered
    rw [same,a.2.1]
    exact id
  · split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      exact Path.offers (((bindSeat_path seat).mono (fun _ => id) nofun).trans (bindCursor_path cursor)) ok
    · cases ok; exact .same rfl rfl
  · split at ok
    · rename_i seat has
      split at ok
      · split at ok <;> try contradiction
        rename_i freed
        split at ok <;> try contradiction
        rename_i left
        split at ok <;> try contradiction
        rename_i done
        split at ok <;> try contradiction
        rename_i bound
        have d := dropClipboard_same freed
        exact Path.offers ((Path.same d.1 d.2).trans <|
          ((release_path (d.2.trans has) left done).mono (fun _ => id) nofun).trans <|
            (leave_path _).trans ((bindSeat_path bound).mono (fun _ => id) nofun)) ok
      · exact swapCursor_path ok
    · exact swapCursor_path ok
  · cases ok; exact .same rfl rfl

private theorem destroy_same {s t : Session lim} {p : Shm.Pool lim} (ok : s.destroy p = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [destroy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  have a := append_same ok
  exact ⟨a.1,a.2.1⟩

private theorem preparePool_same {s t : Session lim} {b : Shm.Binding} {w h : Nat}
    (ok : s.preparePool b w h = .ok (some t)) : t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [preparePool,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (cases ok; done)
    | (cases ok
       have a := append_same ‹_ = Except.ok t›
       first
         | exact ⟨a.1,a.2.1⟩
         | (have d := destroy_same ‹_›; exact ⟨a.1.trans d.1,a.2.1.trans d.2⟩))

/-- A flush is no event for the pointer. -/
theorem flush_same {s t : Session lim} (ok : s.flush = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [flush,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (have a := append_same ok
       have p := preparePool_same ‹_›
       exact ⟨a.1.trans p.1,a.2.1.trans p.2⟩)

/-- Neither is a request about the window. -/
theorem control_same {s t : Session lim} {action : Client.Control} (ok : s.control action = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [control,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have a := append_same ok; exact ⟨a.1,a.2.1⟩)

/-- Neither is an image of the runtime. -/
theorem enqueue_same {s t : Session lim} {g : Geometry} {image : Surface} {damage : Option IRect}
    (ok : s.enqueue g image damage = .ok t) : t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)

/-- What is sent is the request that is missing, behind everything else. Afterwards none is. -/
theorem showPointer_sends {s t : Session lim} (ok : s.showPointer = .ok t) :
    t.cursor.next = none ∧ t.seat = s.seat ∧ t.client = s.client ∧
    (s.cursor.next = none ∧ t = s ∨ ∃ r bytes, s.cursor.next = some r ∧
      r.encode lim s.client.registry.endian = .ok bytes ∧ t.display = s.display ++ bytes ∧
      t.cursor = s.cursor.sent r) := by
  unfold showPointer at ok
  split at ok
  · rename_i idle
    cases ok
    exact ⟨idle,rfl,rfl,.inl ⟨idle,rfl⟩⟩
  · rename_i r missing
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i bytes made
    rw [append_ok ok]
    exact ⟨Cursor.State.next_sent missing,rfl,rfl,.inr ⟨r,bytes,missing,made,by simp,rfl⟩⟩

private theorem leaveSeat_same {s t : Session lim} (ok : s.leaveSeat = .ok t) :
    t.cursor = s.cursor ∧ t.seat = none := by
  simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    have a := append_same ok
    exact ⟨a.1,a.2.1⟩
  · cases ok
    exact ⟨rfl,Option.eq_none_iff_forall_ne_some.mpr ‹_›⟩

private theorem dropPool_same {s t : Session lim} (ok : s.dropPool = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [dropPool,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl,rfl⟩) | exact destroy_same ok

private theorem closeShell_same {s t : Session lim} (ok : s.closeShell = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [closeShell,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (have a := append_same ok; exact ⟨a.1,a.2.1⟩)

/-- At the end the device and the manager are destroyed. -/
theorem finish_path {s t : Session lim} (ok : s.finish = .ok t) :
    Path s t never never ∧ t.cursor.manager = none ∧ t.cursor.device = none ∧
      t.cursor.inside = none := by
  simp only [finish,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u unbound
  obtain ⟨path,m,d,seat⟩ := unbindCursor_path unbound
  split at ok <;> try contradiction
  rename_i v freed
  have k := dropClipboard_same freed
  suffices h : t.cursor = v.cursor.follow .leave ∧ t.seat = none by
    refine ⟨path.trans <| (Path.same k.1 k.2).trans <| (leave_path v).trans (.same h.1 h.2),
      ?_,?_,?_⟩ <;> rw [h.1] <;> simp only [Cursor.State.follow,k.1]
    · exact m
    · exact d
  split at ok <;> try contradiction
  rename_i a left
  split at ok <;> try contradiction
  rename_i b dropped
  split at ok <;> try contradiction
  rename_i c closed
  cases ok
  have x := leaveSeat_same left
  have y := dropPool_same dropped
  have z := closeShell_same closed
  exact ⟨z.1.trans (y.1.trans x.1),z.2.trans (y.2.trans x.2)⟩

/-! ## What can happen to a session -/

/-- Everything that the backend does with a living session. -/
inductive Cause (lim : Limits) where
  /-- A frame from the compositor, with the bytes of its descriptor if it is a keymap. -/
  | frame (title appId : String) (f : Wire.Frame) (keymap : Option ByteArray)
  /-- The output of the last turn is sent. -/
  | clear
  /-- The runtime reports a shape of the pointer. -/
  | report (shape : Option PointerShape)
  | showPointer
  | control (action : Client.Control)
  | enqueue (geometry : Geometry) (image : Surface) (damage : Option IRect)
  | flush
  | copy (payload : Clipboard.Payload lim)
  | read
  /-- The driver tells the time. -/
  | clock (now : Nat)
  /-- The driver asks for the repeat that is due. -/
  | again (now : Nat)

/-- Do it. -/
def act (s : Session lim) : Cause lim → Result (Session lim)
  | .frame title app f keymap => s.receive title app f keymap
  | .clear => .ok s.clear
  | .report shape => .ok (s.report shape)
  | .showPointer => s.showPointer
  | .control action => s.control action
  | .enqueue geometry image damage => s.enqueue geometry image damage
  | .flush => s.flush
  | .copy payload => (Answer.after s) <$> s.copy payload
  | .read => (Answer.after s) <$> s.read
  | .clock now => .ok (s.clock now)
  | .again now => s.again now

/-- One step of a history. -/
structure Turn (lim : Limits) where
  /-- The session before the step. -/
  before : Session lim
  /-- What happened. -/
  cause : Cause lim

/-- A history, oldest step first. -/
inductive Run : Session lim → List (Turn lim) → Session lim → Prop where
  | refl (s : Session lim) : Run s [] s
  | step {s t u : Session lim} {xs : List (Turn lim)} (run : Run s xs t) (c : Cause lim)
      (ok : t.act c = .ok u) : Run s (xs ++ [⟨t,c⟩]) u

/-- The frame goes to the seat, and it is a key, a button or a keyboard-enter event of one of its
devices, with this serial. -/
def stamp (s : Session lim) (f : Wire.Frame) : Option UInt32 :=
  match s.seat,s.client.receive f with
  | some seat,.ok ⟨_,.external x,_⟩ =>
    if x.iface ∈ ["wl_seat","wl_keyboard","wl_pointer"] then seat.stamp s.client.registry f else none
  | _,_ => none

/-- With this frame the compositor takes the seat back. -/
def vacated (s : Session lim) (f : Wire.Frame) : Bool :=
  match s.seat,s.client.receive f with
  | some seat,.ok ⟨_,.core (.removed g),_⟩ => seat.global == g
  | _,_ => false

/-- What the frame means for the keys that are down on the focused keyboard. Its seat reads it
(`Seat.State.stroke`), and with the seat the keyboard goes. -/
def stroke (s : Session lim) (f : Wire.Frame) : Option Seat.Stroke :=
  match s.seat,s.client.receive f with
  | some seat,.ok ⟨_,.external x,_⟩ =>
    if x.iface ∈ ["wl_seat","wl_keyboard","wl_pointer"] then seat.stroke s.client.registry f else none
  | some seat,.ok ⟨_,.core (.removed g),_⟩ => if seat.global == g then some .off else none
  | _,_ => none

/-- The key is held: a `wl_keyboard.key` said that it went down, and since then none said that it went
up, and neither the focus nor the keymap nor the keyboard went. -/
def down (xs : List (Turn lim)) (code : UInt32) : Bool :=
  xs.foldl (fun was x => match x.cause with
    | .frame _ _ f _ => match x.before.stroke f with
      | some (.down other) => was || other == code
      | some (.up other) => was && other != code
      | some .off => false
      | none => was
    | _ => was) false

/-- The serial of the last key, button or keyboard-enter event since the present seat was bound, in the
order of arrival. -/
def lastSerial (xs : List (Turn lim)) : Option UInt32 :=
  xs.foldl (fun last x => match x.cause with
    | .frame _ _ f _ => if x.before.vacated f then none else x.before.stamp f <|> last
    | _ => last) none

/-! ## What becomes of the serial -/

private def serial (s : Session lim) : Option UInt32 := s.seat.bind (·.serial)

private theorem bindSeat_serial {s t : Session lim} (ok : s.bindSeat = .ok t) :
    t.serial = s.serial := by
  simp only [bindSeat,install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  · rename_i fresh
    split at ok <;> try contradiction
    rename_i bound
    repeat (split at ok <;> try contradiction)
    rw [append_ok ok]
    have : s.seat = none := by cases h : s.seat <;> simp_all
    simp [serial,this,(Seat.bindSeat_fresh bound).1]

private theorem install_seat {s t : Session lim} {o : Seat.Output lim} (ok : s.install o = .ok t) :
    t.seat = some o.state := by
  simp only [install,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]

private theorem openWindow_serial {s t : Session lim} {title app : String}
    (ok : s.openWindow title app = .ok t) : t.serial = s.serial := by
  simp only [openWindow,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i shm _ _ seat _ _ _ _ _ _ _ _ shown _ _ bound
  have a := append_same shm
  have b := append_same shown
  have c := bindClipboard_same ok
  have d : t.seat = _ := c.2.1.trans ((bindCursor_seat bound).trans b.2.1)
  unfold serial at *
  rw [d]
  refine (bindSeat_serial seat).trans ?_
  unfold serial
  rw [a.2.1]

private theorem external_serial {s t : Session lim} {iface : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.external iface f keymap = .ok t) :
    t.serial = if iface ∈ ["wl_seat","wl_keyboard","wl_pointer"] then
      (s.seat.bind (·.stamp s.client.registry f)) <|> s.serial else s.serial := by
  have seated {w : Registry.Handle "wl_surface"} {iface : String}
      (ok : s.seatEvent w iface f keymap = .ok t) :
      t.serial = ((s.seat.bind (·.stamp s.client.registry f)) <|> s.serial) := by
    obtain ⟨seat,o,u,has,got,done,last⟩ := seatEvent_ok ok
    have h : t.seat = some o.state := by
      rcases last with rfl | ⟨x,_,last⟩
      · exact install_seat done
      · exact (adopt_same last).2.trans (install_seat done)
    simp [serial,h,has,Seat.State.receive_serial got]
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    first
      | (have a := release_same ok; simp [serial,a.2]; done)
      | (simpa using seated ok)
      | (repeat' split at ok
         all_goals first | contradiction | (cases ok; simp [serial]))

private theorem receive_serial {s t : Session lim} {title app : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.receive title app f keymap = .ok t) :
    t.serial = if s.vacated f then none else s.stamp f <|> s.serial := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i ours
    split at ok <;> try contradiction
    have quiet : s.vacated f = false ∧ s.stamp f = none := by
      simp only [forClipboard,DataDevice.handles,Bool.and_eq_true,decide_eq_true_eq] at ours
      obtain ⟨⟨big,_⟩,ours⟩ := ours
      unfold vacated stamp
      cases s.seat with
      | none => exact ⟨rfl,rfl⟩
      | some seat =>
        cases got : s.client.receive f with
        | error => exact ⟨rfl,rfl⟩
        | ok o =>
          obtain ⟨c,n,q⟩ := o
          cases n with
          | external x =>
            rw [(Client.State.receive_sender got rfl).1] at ours
            refine ⟨rfl,ite_eq_right ?_⟩
            intro h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with h | h | h <;> simp [h] at ours
          | core e =>
            rcases Client.State.receive_core got rfl with h | h <;> rw [h] at big <;>
              exact absurd big (by decide)
          | _ => exact ⟨rfl,rfl⟩
    rw [quiet.1,quiet.2]
    simp [serial,(adopt_same ok).2]
  split at ok <;> try contradiction
  rename_i o got
  split at ok <;> try contradiction
  rename_i u sent
  have a := append_same sent
  have same : u.serial = s.serial := by simp [serial,a.2.1]
  obtain ⟨c,n,q⟩ := o
  -- Only a frame of the seat brings a serial, and only the end of its global takes one away.
  have calm (v : s.vacated f = false) (w : s.stamp f = none) (h : t.serial = s.serial) :
      t.serial = if s.vacated f then none else s.stamp f <|> s.serial := by simp [v,w,h]
  have dull (h : ∀ x, n ≠ .external x) : s.stamp f = none := by
    unfold stamp
    rw [got]
    cases s.seat <;> cases n <;> simp_all
  have stay (h : ∀ g, n ≠ .core (.removed g)) : s.vacated f = false := by
    unfold vacated
    rw [got]
    cases s.seat with
    | none => rfl
    | some => cases n with
      | core e => cases e <;> simp_all
      | _ => rfl
  split at ok
  · next eq => cases eq; exact calm (stay nofun) (dull nofun) ((openWindow_serial ok).trans same)
  · next eq => cases eq; cases ok; exact calm (stay nofun) (dull nofun) same
  · next eq => cases eq; cases ok; exact calm (stay nofun) (dull nofun) same
  · next x eq =>
    cases eq
    have client : u.client = s.client := a.2.2.trans (Client.State.receive_external got rfl)
    rw [external_serial ok,stay nofun,same,client,a.2.1]
    unfold stamp
    rw [got]
    cases s.seat with
    | none => simp
    | some seat => by_cases h : x.iface ∈ ["wl_seat","wl_keyboard","wl_pointer"] <;> simp only [h] <;> simp
  · next eq =>
    cases eq
    refine calm (stay nofun) (dull nofun) ?_
    split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      rw [← same,← bindSeat_serial seat]
      unfold serial
      rw [(bindClipboard_same ok).2.1,bindCursor_seat cursor]
    · cases ok; exact same
  · next g eq =>
    cases eq
    split at ok
    · rename_i seat has
      have v : s.vacated f = (seat.global == g) := by
        unfold vacated; rw [got,← a.2.1,has]
      split at ok
      · rename_i mine
        repeat (split at ok <;> try contradiction)
        rename_i bound
        rw [v,mine]
        unfold serial
        rw [(bindClipboard_same ok).2.1]
        exact bindSeat_serial bound
      · rename_i other
        have e : t.serial = u.serial := by unfold serial; rw [swapCursor_seat ok]
        exact calm (by rw [v]; simpa using other) (dull nofun) (e.trans same)
    · rename_i no
      have e : t.serial = u.serial := by unfold serial; rw [swapCursor_seat ok]
      refine calm ?_ (dull nofun) (e.trans same)
      unfold vacated
      rw [← a.2.1]
      cases h : u.seat <;> simp_all
  · next far _ _ _ _ _ =>
    cases ok
    refine calm (stay ?_) (dull ?_) same
    · intro g h; simp_all
    · intro x h; simp_all

/-- What a read that is not refused does. Its pipe belongs to the first byte of its request, which is the
last one in the output. -/
theorem read_done {s t : Session lim} (ok : s.read = .ok (.done t)) :
    ∃ out, s.clipboard.read s.client.registry s.display.size = .ok out ∧
      out.order = some (.fetch s.display.size) ∧
      t = {s with
        client.registry := out.registry,clipboard := out.state
        display := out.packets.foldl (· ++ ·) s.display
        operations := s.operations.push (.receive s.display.size)} := by
  simp only [read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  split at ok <;> try contradiction
  rename_i out got
  split at ok
  · rename_i offset order
    split at ok <;> try contradiction
    rename_i made
    cases ok
    have : offset = s.display.size := by
      unfold DataDevice.State.read at got
      repeat' split at got
      all_goals
        rw [show out.order = _ from congrArg DataDevice.Step.order (DataDevice.Step.write_ok got).1] at order
        first | contradiction | (cases order; rfl)
    subst this
    exact ⟨out,got,order,by rw [append_ok made]⟩
  · cases ok

/-- What a copy that is not refused does. -/
theorem copy_done {s t : Session lim} {payload : Clipboard.Payload lim}
    (ok : s.copy payload = .ok (.done t)) : ∃ seat serial out, s.seat = some seat ∧
      seat.serial = some serial ∧ s.clipboard.copy s.client.registry payload serial = .ok out ∧
      t = {s with
        client.registry := out.registry,clipboard := out.state
        display := out.packets.foldl (· ++ ·) s.display} := by
  simp only [copy,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · cases ok
  · rename_i serial _ has
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i made
    cases ok
    obtain ⟨seat,here,this⟩ := Option.bind_eq_some_iff.mp has
    exact ⟨seat,serial,_,here,this,‹_›,append_ok made⟩

/-- A copy changes neither the seat nor the shape of the pointer. -/
theorem copy_same {s t : Session lim} {payload : Clipboard.Payload lim}
    (ok : s.copy payload = .ok (.done t)) : t.cursor = s.cursor ∧ t.seat = s.seat := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := copy_done ok
  exact ⟨rfl,rfl⟩

/-- Neither does a read. -/
theorem read_same {s t : Session lim} (ok : s.read = .ok (.done t)) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  obtain ⟨_,_,_,rfl⟩ := read_done ok
  exact ⟨rfl,rfl⟩

/-- Histories follow each other. -/
theorem Run.trans {s t u : Session lim} {xs ys : List (Turn lim)} (a : Run s xs t)
    (b : Run t ys u) : Run s (xs ++ ys) u := by
  induction b with
  | refl => simpa using a
  | step _ c ok ih => rw [← List.append_assoc]; exact ih.step c ok

/-- What a repeat does to a session. The window gets the events that the keymap has for the held key with
the present modifiers, marked as repeated, if it is time and the window is shown. The serial for a copy,
the clipboard and the work for the driver stay. -/
theorem again_exact {s t : Session lim} {now : Nat} (ok : s.again now = .ok t) :
    t.events = s.events ++ (match s.seat with
      | none => []
      | some seat => match (seat.repeats.step now).1,seat.focus,seat.keymap with
        | some code,some w,some map => if (s.client.presentable w).isSome then
            (map.events seat.modifiers code true true).map (⟨·,false⟩) else []
        | _,_,_ => []) ∧
    t.seat.bind (·.serial) = s.seat.bind (·.serial) ∧ t.clipboard = s.clipboard ∧
    t.operations = s.operations ∧ t.waiting = s.waiting := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i seat has
    split at ok <;> try contradiction
    rename_i o got
    obtain ⟨events,_,_,serial,_⟩ := Seat.State.again_exact got
    simp only [install,bind,Except.bind] at ok
    repeat (split at ok <;> try contradiction)
    rw [append_ok ok]
    simp only [has,events,Option.bind_some,serial,and_self,and_true]
    rfl
  · rename_i none_
    cases ok
    have : s.seat = none := Option.eq_none_iff_forall_ne_some.mpr none_
    simp [this]

private theorem again_serial {s t : Session lim} {now : Nat} (ok : s.again now = .ok t) :
    t.serial = s.serial := (again_exact ok).2.1

private theorem act_serial {s t : Session lim} {c : Cause lim} (ok : s.act c = .ok t) :
    t.serial = match c with
      | .frame _ _ f _ => if s.vacated f then none else s.stamp f <|> s.serial
      | _ => s.serial := by
  cases c with
  | frame => exact receive_serial ok
  | clear | report | clock => cases ok; rfl
  | again => exact again_serial ok
  | showPointer => unfold serial; rw [(showPointer_sends ok).2.1]
  | control => unfold serial; rw [(control_same ok).2]
  | enqueue => unfold serial; rw [(enqueue_same ok).2]
  | flush => unfold serial; rw [(flush_same ok).2]
  | copy payload =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => rfl
    | done u => obtain ⟨_,_,_,_,_,_,rfl⟩ := copy_done got; rfl
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => rfl
    | done u => obtain ⟨_,_,_,rfl⟩ := read_done got; rfl

/-- The seat remembers the last serial of the history. -/
theorem run_serial {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t)
    (fresh : s.seat = none) : t.seat.bind (·.serial) = lastSerial xs := by
  induction run with
  | refl => rw [fresh]; rfl
  | step _ c ok ih =>
    refine (act_serial ok).trans ?_
    simp only [lastSerial,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    cases c <;> simp only [serial,ih]

/-! ## What becomes of the held key -/

private def Sound (s : Session lim) : Prop := ∀ seat, s.seat = some seat → seat.Sound

-- One step from `s` to `t`, which means `stroke` for the keys: what repeats after it is down.
private def Holds (s t : Session lim) (stroke : Option Seat.Stroke) : Prop :=
  t.Sound ∧ ∀ seat key, t.seat = some seat → seat.repeats.held = some key →
    stroke = some (.down key.code) ∨ (stroke ≠ some .off ∧ stroke ≠ some (.up key.code) ∧
      ∃ before old, s.seat = some before ∧ before.repeats.held = some old ∧ old.code = key.code)

private theorem Holds.same {s t : Session lim} (h : s.Sound) (e : t.seat = s.seat) : Holds s t none :=
  ⟨fun seat has => h seat (e ▸ has),fun seat key has held =>
    .inr ⟨nofun,nofun,seat,key,e ▸ has,held,rfl⟩⟩

-- A new seat holds nothing, whatever the frame was.
private theorem Holds.fresh {s t : Session lim} {stroke : Option Seat.Stroke}
    (h : ∀ seat, t.seat = some seat → seat.repeats.held = none) : Holds s t stroke :=
  ⟨fun seat has key held => (by rw [h seat has] at held; cases held),
    fun seat key has held => (by rw [h seat has] at held; cases held)⟩

private theorem bindSeat_holds {s t : Session lim} (ok : s.bindSeat = .ok t) :
    t.seat = s.seat ∨ ∀ seat, t.seat = some seat → seat.repeats.held = none := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .inl rfl
  · split at ok <;> try contradiction
    rename_i bound
    refine .inr fun seat has => ?_
    rw [install_seat ok] at has
    cases has
    exact Seat.bindSeat_sound bound

private theorem Holds.bound {s t : Session lim} (h : s.Sound)
    (e : t.seat = s.seat ∨ ∀ seat, t.seat = some seat → seat.repeats.held = none) : Holds s t none :=
  e.elim (.same h) .fresh

private theorem openWindow_holds {s t : Session lim} {title app : String}
    (ok : s.openWindow title app = .ok t) :
    t.seat = s.seat ∨ ∀ seat, t.seat = some seat → seat.repeats.held = none := by
  simp only [openWindow,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i shm _ _ seat _ _ _ _ _ _ _ _ shown _ _ bound
  have d : t.seat = _ := (bindClipboard_same ok).2.1.trans ((bindCursor_seat bound).trans (append_same shown).2.1)
  have k := bindSeat_holds seat
  rw [(append_same shm).2.1] at k
  rw [d]
  exact k

private theorem external_holds {s t : Session lim} {iface : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (h : s.Sound) (ok : s.external iface f keymap = .ok t) :
    Holds s t (if iface ∈ ["wl_seat","wl_keyboard","wl_pointer"] then
      s.seat.bind (·.stroke s.client.registry f) else none) := by
  have seated {w : Registry.Handle "wl_surface"} {iface : String}
      (ok : s.seatEvent w iface f keymap = .ok t) :
      Holds s t (s.seat.bind (·.stroke s.client.registry f)) := by
    obtain ⟨seat,o,u,has,got,done,last⟩ := seatEvent_ok ok
    have e : t.seat = some o.state := by
      rcases last with rfl | ⟨x,_,last⟩
      · exact install_seat done
      · exact (adopt_same last).2.trans (install_seat done)
    have k := Seat.State.receive_held (h seat has) got
    refine ⟨fun _ a => ?_,fun _ key a held => ?_⟩ <;> cases e.symm.trans a
    · exact k.1
    · rw [has]
      exact (k.2 key held).imp_right fun ⟨a,b,old,c,d⟩ => ⟨a,b,seat,old,rfl,c,d⟩
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    first
      | (have a := release_same ok; exact .same h a.2)
      | (simpa using seated ok)
      | (repeat' split at ok
         all_goals first | contradiction | (cases ok; exact .same h rfl))

private theorem receive_holds {s t : Session lim} {title app : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (h : s.Sound) (ok : s.receive title app f keymap = .ok t) :
    Holds s t (s.stroke f) := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i ours
    split at ok <;> try contradiction
    have quiet : s.stroke f = none := by
      simp only [forClipboard,DataDevice.handles,Bool.and_eq_true,decide_eq_true_eq] at ours
      obtain ⟨⟨big,_⟩,ours⟩ := ours
      unfold stroke
      cases s.seat with
      | none => rfl
      | some seat =>
        cases got : s.client.receive f with
        | error => rfl
        | ok o =>
          obtain ⟨c,n,q⟩ := o
          cases n with
          | external x =>
            rw [(Client.State.receive_sender got rfl).1] at ours
            refine ite_eq_right ?_
            intro h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with h | h | h <;> simp [h] at ours
          | core e =>
            rcases Client.State.receive_core got rfl with h | h <;> rw [h] at big <;>
              exact absurd big (by decide)
          | _ => rfl
    rw [quiet]
    exact .same h (adopt_same ok).2
  split at ok <;> try contradiction
  rename_i o got
  split at ok <;> try contradiction
  rename_i u sent
  have a := append_same sent
  have sound : u.Sound := fun seat has => h seat (a.2.1 ▸ has)
  have back {stroke} (k : Holds u t stroke) : Holds s t stroke := by
    unfold Holds at *
    rw [a.2.1] at k
    exact k
  obtain ⟨c,n,q⟩ := o
  -- Only a frame of the seat is a stroke, or the end of its global.
  have dull (x : ∀ e, n ≠ .external e) (y : ∀ g, n ≠ .core (.removed g)) : s.stroke f = none := by
    unfold stroke
    rw [got]
    cases s.seat with
    | none => rfl
    | some => cases n with
      | core e => cases e <;> simp_all
      | external e => exact absurd rfl (x e)
      | _ => rfl
  split at ok
  · next eq =>
    cases eq
    rw [dull nofun nofun]
    refine back (.bound sound ?_)
    exact openWindow_holds ok
  · next eq => cases eq; cases ok; rw [dull nofun nofun]; exact back (.same sound rfl)
  · next eq => cases eq; cases ok; rw [dull nofun nofun]; exact back (.same sound rfl)
  · next x eq =>
    cases eq
    have client : u.client = s.client := a.2.2.trans (Client.State.receive_external got rfl)
    have k := back (external_holds sound ok)
    rw [client,a.2.1] at k
    unfold stroke
    rw [got]
    cases e : s.seat with
    | none => rw [e] at k; simpa using k
    | some seat => rw [e] at k; exact k
  · next eq =>
    cases eq
    rw [dull nofun nofun]
    refine back ?_
    split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      have e : t.seat = _ := (bindClipboard_same ok).2.1.trans (bindCursor_seat cursor)
      refine .bound sound ?_
      rw [e]
      exact bindSeat_holds seat
    · cases ok; exact .same sound rfl
  · next g eq =>
    cases eq
    split at ok
    · rename_i seat has
      split at ok
      · repeat (split at ok <;> try contradiction)
        rename_i bound
        refine .fresh ?_
        rw [(bindClipboard_same ok).2.1]
        rcases bindSeat_holds bound with e | e
        · intro seat has
          rw [e] at has
          cases (show (none : Option Seat.State) = some seat from has)
        · exact e
      · rename_i other
        have v : s.stroke f = none := by
          unfold stroke
          rw [got,← a.2.1,has]
          simpa using other
        rw [v]
        exact back (.same sound (swapCursor_seat ok))
    · rename_i no
      have v : s.stroke f = none := by
        unfold stroke
        rw [← a.2.1]
        cases e : u.seat <;> simp_all
      rw [v]
      exact back (.same sound (swapCursor_seat ok))
  · next far _ _ _ _ _ =>
    cases ok
    rw [dull (fun x e => by simp_all) (fun g e => by simp_all)]
    exact back (.same sound rfl)

private theorem act_holds {s t : Session lim} {c : Cause lim} (h : s.Sound) (ok : s.act c = .ok t) :
    Holds s t (match c with | .frame _ _ f _ => s.stroke f | _ => none) := by
  cases c with
  | frame => exact receive_holds h ok
  | clear | report | clock => cases ok; exact .same h rfl
  | showPointer => exact .same h (showPointer_sends ok).2.1
  | control => exact .same h (control_same ok).2
  | enqueue => exact .same h (enqueue_same ok).2
  | flush => exact .same h (flush_same ok).2
  | again now =>
    simp only [act,again,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i seat has
      split at ok <;> try contradiction
      rename_i got
      have k := Seat.State.again_sound (h seat has) got
      have e := install_seat ok
      refine ⟨fun _ a => ?_,fun _ key a held => ?_⟩ <;> cases e.symm.trans a
      · exact k.1
      · obtain ⟨_,old,c,d⟩ := k.2 key held
        exact .inr ⟨nofun,nofun,seat,old,has,c,d⟩
    · cases ok; exact .same h rfl
  | copy payload =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact .same h rfl
    | done u => exact .same h (copy_same got).2
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact .same h rfl
    | done u => exact .same h (read_same got).2

/-- The key that repeats is down, on the keyboard that has the focus, and the keymap lets it repeat. -/
theorem run_repeats {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t)
    (fresh : s.seat = none) : ∀ seat, t.seat = some seat → seat.Sound ∧
      ∀ key, seat.repeats.held = some key → down xs key.code = true := by
  induction run with
  | refl => intro seat has; rw [fresh] at has; cases has
  | @step t u xs run c ok ih =>
    have h := act_holds (fun seat has => (ih seat has).1) ok
    intro seat has
    refine ⟨h.1 seat has,fun key held => ?_⟩
    have k := h.2 seat key has held
    have before {old} {seat} (has : t.seat = some seat) (held : seat.repeats.held = some old) :=
      (ih seat has).2 old held
    simp only [down,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    cases c with
    | frame title app f keymap =>
      simp only at k ⊢
      rcases k with k | ⟨a,b,seat,old,x,y,z⟩
      · simp [k]
      · have was := before x y
        rw [z] at was
        cases e : t.stroke f with
        | none => exact was
        | some stroke =>
          cases stroke with
          | off => exact absurd e a
          | down other => simp [was]
          | up other =>
            have : other ≠ key.code := fun same => b (by rw [e,same])
            simp [was,this]
    | _ =>
      rcases k with k | ⟨_,_,seat,old,x,y,z⟩
      · cases k
      · exact z ▸ before x y

/-- After a repeat the next one is later. -/
theorem again_later {s t : Session lim} {now : Nat} (ok : s.again now = .ok t) {due : Nat}
    (has : t.repeatAt = some due) : now < due := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i got
    unfold repeatAt at has
    rw [install_seat ok] at has
    exact Seat.State.again_later got has
  · rename_i none_
    cases ok
    obtain ⟨seat,at_,_⟩ := Option.bind_eq_some_iff.mp has
    exact absurd at_ (none_ seat)

/-- A new connection has no seat and no clipboard. -/
theorem start_desk {e : Wire.Endian} {w h : Nat} {s : Session lim} (ok : start lim e w h = .ok s) :
    s.seat = none ∧ s.clipboard = {} ∧ ∃ packets, Client.start lim e = .ok (s.client,packets) := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  exact ⟨rfl,rfl,_,‹_›⟩

/-! ## What becomes of the clipboard -/

/-- The interfaces whose objects only the clipboard and the seat make and destroy. -/
def guarded : List String :=
  ["wl_seat","wl_data_device_manager","wl_data_device","wl_data_source","wl_data_offer"]

/-- What the clipboard shares with the rest of the session. -/
structure Desk (lim : Limits) where
  /-- The clipboard objects. -/
  clipboard : DataDevice.State lim
  /-- The table of objects. -/
  registry : Registry.State lim
  /-- The seat. -/
  seat : Option (Registry.Handle "wl_seat")

/-- That part of a session. -/
def desk (s : Session lim) : Desk lim := ⟨s.clipboard,s.client.registry,s.seat.map (·.seat)⟩

/-- A history of this part, with the steps of the clipboard. A device is made for the seat that is
there, and the seat goes only without a device. -/
inductive Course : Desk lim → List (DataDevice.Turn lim) → Desk lim → Prop where
  | refl (d : Desk lim) : Course d [] d
  /-- The rest of the connection works on the table. -/
  | aside {d e : Desk lim} {xs : List (DataDevice.Turn lim)} {r : Registry.State lim}
      (run : Course d xs e) (ok : Registry.State.Spares guarded e.registry r) :
      Course d xs {e with registry := r}
  /-- A frame or a command for the clipboard. -/
  | act {d e : Desk lim} {xs : List (DataDevice.Turn lim)} (run : Course d xs e)
      (c : DataDevice.Cause lim) {out : DataDevice.Output lim}
      (ok : e.clipboard.act e.registry c = .ok out) (there : ∀ h, c = .attach h → e.seat = some h) :
      Course d (xs ++ [⟨e.registry,c,out.requests⟩]) {e with registry := out.registry,clipboard := out.state}
  /-- The seat is bound. -/
  | sit {d e : Desk lim} {xs : List (DataDevice.Turn lim)} {r : Registry.State lim}
      {g : Registry.Global} {h : Registry.Handle "wl_seat"} {b : ByteArray} (run : Course d xs e)
      (free : e.seat = none) (ok : e.registry.bindGlobal g "wl_seat" 5 5 = .ok (r,h,b)) :
      Course d xs {e with registry := r,seat := some h}
  /-- The seat is released. -/
  | rise {d e : Desk lim} {xs : List (DataDevice.Turn lim)} {r : Registry.State lim}
      {h : Registry.Handle "wl_seat"} (run : Course d xs e) (has : e.seat = some h)
      (idle : e.clipboard.device = none) (ok : e.registry.retire h = .ok r) :
      Course d xs {e with registry := r,seat := none}

/-- Histories follow each other. -/
theorem Course.trans {d e f : Desk lim} {xs ys : List (DataDevice.Turn lim)} (a : Course d xs e)
    (b : Course e ys f) : Course d (xs ++ ys) f := by
  induction b with
  | refl => simpa using a
  | aside _ ok ih => exact ih.aside ok
  | act _ c ok there ih => rw [← List.append_assoc]; exact ih.act c ok there
  | sit _ free ok ih => exact ih.sit free ok
  | rise _ has idle ok ih => exact ih.rise has idle ok

open Registry.State (Spares)

/-- The text that a step of the clipboard copies, if it is a copy. -/
def copied (x : DataDevice.Turn lim) : Option (Clipboard.Payload lim) :=
  match x.cause with
  | .copy payload _ => some payload
  | _ => none

/-- The text that a step of the session copies, if it is a copy. -/
def Turn.copied (x : Turn lim) : Option (Clipboard.Payload lim) :=
  match x.cause with
  | .copy payload => some payload
  | _ => none

-- Such a history without a copy.
private def Leads (s t : Session lim) : Prop :=
  ∃ xs, Course s.desk xs t.desk ∧ xs.filterMap copied = []

private theorem Leads.same {s t : Session lim} (h : t.desk = s.desk) : Leads s t :=
  ⟨[],h ▸ .refl _,rfl⟩

private theorem Leads.trans {s t u : Session lim} (a : Leads s t) (b : Leads t u) : Leads s u := by
  obtain ⟨xs,a,quiet⟩ := a
  obtain ⟨ys,b,still⟩ := b
  exact ⟨_,a.trans b,by rw [List.filterMap_append,quiet,still]; rfl⟩

private theorem Leads.aside {s t : Session lim} (a : t.clipboard = s.clipboard)
    (b : t.seat.map (·.seat) = s.seat.map (·.seat))
    (c : Spares guarded s.client.registry t.client.registry) : Leads s t := by
  refine ⟨[],?_,rfl⟩
  have h := (Course.refl s.desk).aside c
  unfold desk at *
  rw [a,b]
  exact h

private theorem adopt_leads {s t : Session lim} (c : DataDevice.Cause lim) {o : DataDevice.Output lim}
    (made : s.clipboard.act s.client.registry c = .ok o) (ok : s.adopt o = .ok t)
    (there : ∀ h, c = .attach h → s.desk.seat = some h) (quiet : ∀ p n, c ≠ .copy p n := by nofun) :
    Leads s t := by
  rw [append_ok ok]
  refine ⟨_,(Course.refl s.desk).act c made there,?_⟩
  cases c <;> first | rfl | exact absurd rfl (quiet _ _)

private theorem bindClipboard_leads {s t : Session lim} (ok : s.bindClipboard = .ok t) :
    Leads s t := by
  simp only [bindClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i seat has
    repeat (split at ok <;> try contradiction)
    rename_i bound _ _ b _ _ attached
    refine (adopt_leads .bind bound b nofun).trans (adopt_leads (.attach seat.seat) attached ok ?_)
    rintro _ ⟨⟩
    simp [desk,(adopt_same b).2,has]
  · cases ok; exact .same rfl

private theorem dropClipboard_leads {s t : Session lim} (ok : s.dropClipboard = .ok t) :
    Leads s t ∧ t.clipboard = {manager := s.clipboard.manager} := by
  simp only [dropClipboard,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i made
  refine ⟨adopt_leads .release made ok nofun,?_⟩
  rw [append_ok ok]
  exact DataDevice.State.release_state made

private theorem detach_spares {c : Cursor.State} {r : Registry.State lim}
    {p : Option (Registry.Handle "wl_pointer")} {o : Cursor.Step lim} (ok : c.detach r p = .ok o) :
    Spares guarded r o.2.1 := by
  simp only [Cursor.State.detach,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; exact (Spares.refl _).retire ‹_› (by decide))

private theorem attach_spares {c : Cursor.State} {r : Registry.State lim}
    {p : Option (Registry.Handle "wl_pointer")} {o : Cursor.Step lim} (ok : c.attach r p = .ok o) :
    Spares guarded r o.2.1 := by
  simp only [Cursor.State.attach,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; exact (Spares.refl _).child ‹_› (by decide))

private theorem install_spares {s t : Session lim} {o : Seat.Output lim} (ok : s.install o = .ok t) :
    t.clipboard = s.clipboard ∧ Spares guarded o.registry t.client.registry := by
  simp only [install,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i gone _ _ made
  rw [append_ok ok]
  exact ⟨rfl,(detach_spares gone).trans (attach_spares made)⟩

private theorem bindSeat_leads {s t : Session lim} (ok : s.bindSeat = .ok t) : Leads s t := by
  have all := ok
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .same rfl
  · rename_i fresh
    split at ok <;> try contradiction
    rename_i o bound
    obtain ⟨_,g,b,sat⟩ := Seat.bindSeat_fresh bound
    have none_ : s.desk.seat = none := by unfold desk; cases h : s.seat <;> simp_all
    have h := ((Course.refl s.desk).sit none_ sat).aside (install_spares ok).2
    refine ⟨[],?_,rfl⟩
    unfold desk at *
    rw [install_seat ok,(install_spares ok).1]
    exact h

private theorem bindCursor_leads {s t : Session lim} (ok : s.bindCursor = .ok t) : Leads s t := by
  simp only [bindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i bound _ _ made
  have first := bound
  simp only [Cursor.State.bind,bind,Except.bind,pure,Except.pure] at first
  rw [append_ok ok]
  refine .aside rfl rfl (.trans ?_ (attach_spares made))
  repeat' split at first
  all_goals first
    | contradiction
    | (cases first; exact .refl _)
    | (cases first; exact (Spares.refl _).bind ‹_› (by decide))

private theorem unbindCursor_leads {s t : Session lim} (ok : s.unbindCursor = .ok t) :
    Leads s t ∧ t.clipboard = s.clipboard := by
  simp only [unbindCursor,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i gone
  rw [append_ok ok]
  refine ⟨.aside rfl rfl ?_,rfl⟩
  simp only [Cursor.State.unbind,bind,Except.bind,pure,Except.pure] at gone
  split at gone <;> try contradiction
  have h := detach_spares ‹_›
  repeat' split at gone
  all_goals first
    | contradiction
    | (cases gone; exact h)
    | (cases gone; exact h.retire ‹_› (by decide))

private theorem swapCursor_leads {s t : Session lim} {g : Registry.Global}
    (ok : s.swapCursor g = .ok t) : Leads s t := by
  simp only [swapCursor,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    exact (unbindCursor_leads ‹_›).1.trans (bindCursor_leads ok)
  · cases ok; exact .same rfl

private theorem openWindow_leads {s t : Session lim} {title app : String}
    (ok : s.openWindow title app = .ok t) : Leads s t := by
  simp only [openWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i shm
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i seat
  split at ok <;> try contradiction
  rename_i opened
  split at ok <;> try contradiction
  rename_i begun
  split at ok <;> try contradiction
  rename_i shown
  split at ok <;> try contradiction
  rename_i cursor
  refine Leads.trans ?_ <| (bindSeat_leads seat).trans <| Leads.trans ?_ <|
    (bindCursor_leads cursor).trans (bindClipboard_leads ok)
  · rw [append_ok first]
    refine .aside rfl rfl ?_
    simp only [Shm.bindShm,bind,Except.bind,pure,Except.pure] at shm
    repeat (split at shm <;> try contradiction)
    cases shm
    exact (Spares.refl _).bind ‹_› (by decide)
  · rw [append_ok shown]
    refine .aside rfl rfl ((Client.State.openWindow_spares (by decide) opened).trans ?_)
    simp only [Presentation.start,bind,Except.bind,pure,Except.pure] at begun
    repeat' split at begun
    all_goals first
      | contradiction
      | (cases begun; exact .refl _)
      | (cases begun
         exact (((((Spares.refl _).bind ‹_› (by decide)).bind ‹_› (by decide)).child ‹_› (by decide)).child
           ‹_› (by decide)).retire ‹_› (by decide) |>.retire ‹_› (by decide))

private theorem destroy_leads {s t : Session lim} {p : Shm.Pool lim} (ok : s.destroy p = .ok t) :
    Leads s t := by
  simp only [destroy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i gone
  rw [append_ok ok]
  refine .aside rfl rfl ?_
  simp only [Shm.Pool.destroy,bind,Except.bind,pure,Except.pure] at gone
  repeat (split at gone <;> try contradiction)
  cases gone
  exact (((Spares.refl _).retire ‹_› (by decide)).retire ‹_› (by decide)).retire ‹_› (by decide)

private theorem release_leads {s t : Session lim} {f : Wire.Frame} (ok : s.release f = .ok t) :
    Leads s t := by
  simp only [release,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (have h := destroy_leads ok; exact h)

private theorem seatEvent_leads {s t : Session lim} {window : Registry.Handle "wl_surface"}
    {iface : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.seatEvent window iface f keymap = .ok t) : Leads s t := by
  obtain ⟨seat,o,u,has,got,done,last⟩ := seatEvent_ok ok
  obtain ⟨same,quiet⟩ := Seat.State.receive_spares (names := guarded) (by decide) got
  have a := install_spares done
  have first : Leads s u := by
    refine .aside a.1 ?_ (quiet.trans a.2)
    rw [install_seat done,has]
    simp [same]
  rcases last with rfl | ⟨x,left,last⟩
  · exact first
  · exact first.trans (adopt_leads .unfocus left last nofun)

private theorem external_leads {s t : Session lim} {iface : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.external iface f keymap = .ok t) : Leads s t := by
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    first
      | (have h := release_leads ok; exact h)
      | (have h := seatEvent_leads ok; exact h)
      | (split at ok <;> try contradiction
         rename_i got
         cases ok
         refine .aside rfl rfl ?_
         simp only [Presentation.State.receive,bind,Except.bind,pure,Except.pure] at got
         repeat' split at got
         all_goals first
           | contradiction
           | (cases got; exact .refl _)
           | (cases got; exact (Spares.refl _).retire ‹_› (by decide)))
      | (repeat' split at ok
         all_goals first | contradiction | (cases ok; exact .same rfl))

-- The seat goes, after the clipboard has let it go.
private theorem seat_leads {s t : Session lim} {seat : Seat.State} {o : Seat.Output lim}
    (has : s.seat = some seat) (idle : s.clipboard.device = none)
    (got : seat.release s.client = .ok o) (a : t.clipboard = s.clipboard) (b : t.seat = none)
    (c : Spares guarded o.registry t.client.registry) : Leads s t := by
  obtain ⟨r,quiet,gone⟩ := Seat.State.release_spares (names := guarded) (by decide) got
  have h := (((Course.refl s.desk).aside quiet).rise (h := seat.seat) (by simp [desk,has]) idle gone).aside c
  refine ⟨[],?_,rfl⟩
  unfold desk at *
  rw [a,b]
  exact h

private theorem receive_leads {s t : Session lim} {title app : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.receive title app f keymap = .ok t) : Leads s t := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    exact adopt_leads (.frame f) ‹_› ok nofun
  split at ok <;> try contradiction
  rename_i o got
  split at ok <;> try contradiction
  rename_i u sent
  have first : Leads s u := by
    rw [append_ok sent]
    exact .aside rfl rfl (Client.State.receive_spares (by decide) got)
  refine first.trans ?_
  split at ok
  · exact openWindow_leads ok
  · cases ok; exact .same rfl
  · cases ok; exact .same rfl
  · exact external_leads ok
  · split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      exact (bindSeat_leads seat).trans ((bindCursor_leads cursor).trans (bindClipboard_leads ok))
    · cases ok; exact .same rfl
  · split at ok
    · rename_i seat has
      split at ok
      · split at ok <;> try contradiction
        rename_i freed
        split at ok <;> try contradiction
        rename_i left
        split at ok <;> try contradiction
        rename_i v done
        split at ok <;> try contradiction
        rename_i bound
        have d := dropClipboard_leads freed
        have i := install_spares done
        refine d.1.trans <| Leads.trans ?_ <| (bindSeat_leads bound).trans (bindClipboard_leads ok)
        exact seat_leads ((dropClipboard_same freed).2.trans has) (by rw [d.2]) left i.1 rfl i.2
      · exact swapCursor_leads ok
    · exact swapCursor_leads ok
  · cases ok; exact .same rfl

private theorem preparePool_leads {s t : Session lim} {b : Shm.Binding} {w h : Nat}
    (ok : s.preparePool b w h = .ok (some t)) : Leads s t := by
  have fresh {r : Registry.State lim} {v : Registry.State lim × Shm.Pool lim × Shm.Creation}
      (made : b.create r w h = .ok v) : Spares guarded r v.1 := by
    simp only [Shm.Binding.create,bind,Except.bind,pure,Except.pure] at made
    repeat (split at made <;> try contradiction)
    cases made
    exact (((Spares.refl _).child ‹_› (by decide)).child ‹_› (by decide)).child ‹_› (by decide)
  simp only [preparePool,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (cases ok; done)
    | (cases ok
       have g := fresh ‹b.create _ _ _ = _›
       rw [append_ok ‹_ = Except.ok t›]
       first
         | exact .aside rfl rfl g
         | (have d := destroy_leads ‹_›; exact d.trans (.aside rfl rfl g)))

private theorem flush_leads {s t : Session lim} (ok : s.flush = .ok t) : Leads s t := by
  simp only [flush,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (rw [append_ok ok]
       obtain ⟨_,made⟩ := Presentation.State.refreshQueued_registry ‹_›
       have d := preparePool_leads ‹_›
       exact d.trans (.aside rfl rfl ((Spares.refl _).child made (by decide))))

private theorem act_leads {s t : Session lim} {c : Cause lim} (ok : s.act c = .ok t)
    (quiet : ∀ p, c ≠ .copy p) : Leads s t := by
  cases c with
  | frame => exact receive_leads ok
  | clear | report | clock => cases ok; exact .same rfl
  | again =>
    simp only [act,again,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i seat has
      split at ok <;> try contradiction
      rename_i o got
      obtain ⟨_,_,registry,_,same,_⟩ := Seat.State.again_exact got
      have a := install_spares ok
      refine .aside a.1 ?_ (registry ▸ a.2)
      rw [install_seat ok,has]
      simp [same]
    · cases ok; exact .same rfl
  | showPointer =>
    simp only [act,showPointer,bind,Except.bind] at ok
    split at ok
    · cases ok; exact .same rfl
    · split at ok <;> try contradiction
      rw [append_ok ok]; exact .same rfl
  | control =>
    simp only [act,control,bind,Except.bind] at ok
    repeat' split at ok
    all_goals first | contradiction | (rw [append_ok ok]; exact .same rfl)
  | enqueue =>
    simp only [act,enqueue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact .same rfl)
  | flush => exact flush_leads ok
  | copy payload => exact absurd rfl (quiet payload)
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact .same rfl
    | done u =>
      obtain ⟨_,made,_,rfl⟩ := read_done got
      exact ⟨_,(Course.refl s.desk).act (.read s.display.size) made nofun,rfl⟩

/-- Every history of a session is one of the clipboard and its seat. The texts that are copied in it are
among those that the session was asked to copy, in this order and none more often. The others were
refused. -/
theorem run_copies {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t) :
    ∃ ys, Course s.desk ys t.desk ∧ (ys.filterMap copied).Sublist (xs.filterMap Turn.copied) := by
  induction run with
  | refl => exact ⟨[],.refl _,.refl _⟩
  | @step t u xs run c ok ih =>
    obtain ⟨ys,course,sub⟩ := ih
    rw [List.filterMap_append]
    by_cases copy : ∃ p, c = .copy p
    · obtain ⟨payload,rfl⟩ := copy
      simp only [act,Functor.map,Except.map] at ok
      split at ok <;> try contradiction
      rename_i a got
      cases ok
      cases a with
      | refused => exact ⟨ys,course,sub.trans (List.sublist_append_left _ _)⟩
      | done u =>
        obtain ⟨_,serial,_,_,_,made,rfl⟩ := copy_done got
        refine ⟨_,course.act (.copy payload serial) made nofun,?_⟩
        rw [List.filterMap_append]
        exact sub.append (.refl _)
    · obtain ⟨zs,more,still⟩ := act_leads ok fun p h => copy ⟨p,h⟩
      refine ⟨_,course.trans more,?_⟩
      rw [List.filterMap_append,still,List.append_nil]
      exact sub.trans (List.sublist_append_left _ _)

/-- Every history of a session is one of the clipboard and its seat. -/
theorem run_course {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t) :
    ∃ ys, Course s.desk ys t.desk :=
  let ⟨ys,course,_⟩ := run_copies run
  ⟨ys,course⟩

/-- So is the orderly close. It copies nothing, and only the manager is left. -/
theorem finish_quiet {s t : Session lim} (ok : s.finish = .ok t) :
    (∃ ys, Course s.desk ys t.desk ∧ ys.filterMap copied = []) ∧
      t.clipboard = {manager := s.clipboard.manager} := by
  simp only [finish,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u unbound
  split at ok <;> try contradiction
  rename_i v freed
  split at ok <;> try contradiction
  rename_i a left
  split at ok <;> try contradiction
  rename_i b dropped
  split at ok <;> try contradiction
  rename_i c closed
  cases ok
  have k := unbindCursor_leads unbound
  have d := dropClipboard_leads freed
  have x : Leads v a ∧ a.clipboard = v.clipboard := by
    simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at left
    split at left
    · rename_i seat has
      split at left <;> try contradiction
      rename_i got
      rw [append_ok left]
      exact ⟨seat_leads has (by rw [d.2]) got rfl rfl (.refl _),rfl⟩
    · cases left; exact ⟨.same rfl,rfl⟩
  have y : Leads a b ∧ b.clipboard = a.clipboard := by
    have h := dropped
    simp only [dropPool,destroy,bind,Except.bind,pure,Except.pure] at h
    refine ⟨?_,?_⟩
    · simp only [dropPool,pure,Except.pure] at dropped
      repeat' split at dropped
      all_goals first | (cases dropped; exact .same rfl) | exact destroy_leads dropped
    · repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (rw [append_ok h])
  have z : Leads b c ∧ c.clipboard = b.clipboard := by
    simp only [closeShell,bind,Except.bind,pure,Except.pure] at closed
    split at closed
    · split at closed <;> try contradiction
      rename_i p _ _ _ ended
      split at closed <;> try contradiction
      rename_i shut
      split at closed <;> try contradiction
      rename_i over
      rw [append_ok closed]
      refine ⟨.aside rfl rfl (.trans ?_ ((Client.State.closeWindow_spares (by decide) shut).trans
        (Client.State.finish_spares (by decide) over))),rfl⟩
      simp only [Presentation.State.finish,bind,Except.bind,pure,Except.pure] at ended
      repeat' split at ended
      all_goals first
        | contradiction
        | (cases ended; exact .refl _)
        | (cases ended; exact (Spares.refl _).retire ‹_› (by decide))
        | (cases ended; exact ((Spares.refl _).retire ‹_› (by decide)).retire ‹_› (by decide))
        | (cases ended
           exact (((Spares.refl _).retire ‹_› (by decide)).retire ‹_› (by decide)).retire ‹_› (by decide))
    · cases closed; exact ⟨.same rfl,rfl⟩
  refine ⟨k.1.trans (d.1.trans (x.1.trans (y.1.trans z.1))),?_⟩
  exact z.2.trans (y.2.trans (x.2.trans (d.2.trans (by rw [k.2]))))

/-- The orderly close is a history of the clipboard and its seat. Only the manager is left. -/
theorem finish_course {s t : Session lim} (ok : s.finish = .ok t) :
    (∃ ys, Course s.desk ys t.desk) ∧ t.clipboard = {manager := s.clipboard.manager} :=
  let ⟨⟨ys,course,_⟩,clip⟩ := finish_quiet ok
  ⟨⟨ys,course⟩,clip⟩

/-! ## Incoming clipboard descriptors -/

/-- Byte offset of a clipboard receive operation in the display output.
Pool allocation descriptors do not install clipboard readers. -/
def receiveOffset : Operation → Option Nat
  | .receive offset => some offset
  | _ => none

/-- Every incoming clipboard pipe requested in this output, in wire order. -/
def receives (s : Session lim) : List Nat := s.operations.toList.filterMap receiveOffset

variable {s t : Session lim}

/-- Discovery has no incoming clipboard pipe. -/
theorem start_receives {e : Wire.Endian} {w h : Nat} (ok : start lim e w h = .ok s) :
    s.receives = [] := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  rfl

/-- Discard transient descriptors with the previous display output. -/
theorem clear_receives (s : Session lim) : s.clear.receives = [] := rfl

/-- Each accepted paste requests one new pipe at the current byte offset. -/
theorem read_receives (ok : s.read = .ok (.done t)) :
    t.receives = s.receives ++ [s.display.size] := by
  obtain ⟨_,_,_,rfl⟩ := read_done ok
  simp [receives,receiveOffset]

/-- Offering a selection never requests an incoming pipe. -/
theorem copy_receives {payload : Clipboard.Payload lim} (ok : s.copy payload = .ok (.done t)) :
    t.receives = s.receives := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := copy_done ok
  rfl

private theorem install_receives {o : Seat.Output lim} (ok : s.install o = .ok t) :
    t.receives = s.receives := by
  simp only [install,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  rfl

private theorem bindSeat_receives (ok : s.bindSeat = .ok t) : t.receives = s.receives := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | exact install_receives ok

private theorem bindCursor_receives (ok : s.bindCursor = .ok t) : t.receives = s.receives := by
  simp only [bindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  rfl

private theorem unbindCursor_receives (ok : s.unbindCursor = .ok t) : t.receives = s.receives := by
  simp only [unbindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  rfl

private theorem swapCursor_receives {g : Registry.Global} (ok : s.swapCursor g = .ok t) :
    t.receives = s.receives := by
  simp only [swapCursor,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    exact (bindCursor_receives ok).trans (unbindCursor_receives ‹_›)
  · cases ok; rfl

private theorem adopt_receives {o : DataDevice.Output lim} (ok : s.adopt o = .ok t) :
    t.receives = s.receives := by
  rw [append_ok ok]
  rfl

private theorem bindClipboard_receives (ok : s.bindClipboard = .ok t) :
    t.receives = s.receives := by
  simp only [bindClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · repeat (split at ok <;> try contradiction)
    exact (adopt_receives ok).trans (adopt_receives ‹_›)
  · cases ok; rfl

private theorem dropClipboard_receives (ok : s.dropClipboard = .ok t) :
    t.receives = s.receives := by
  simp only [dropClipboard,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact adopt_receives ok


private theorem openWindow_receives {title app : String} (ok : s.openWindow title app = .ok t) :
    t.receives = s.receives := by
  simp only [openWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shm
  split at ok <;> try contradiction
  rename_i seat
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shown
  split at ok <;> try contradiction
  rename_i bound
  rw [bindClipboard_receives ok,bindCursor_receives bound,append_ok shown]
  have h := bindSeat_receives seat
  rw [append_ok shm] at h
  exact h

private theorem destroy_receives {p : Shm.Pool lim} (ok : s.destroy p = .ok t) :
    t.receives = s.receives := by
  simp only [destroy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rw [append_ok ok]
  simp [receives,receiveOffset]

private theorem release_receives {f : Wire.Frame} (ok : s.release f = .ok t) :
    t.receives = s.receives := by
  simp only [release,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | (have h := destroy_receives ok; exact h)

private theorem external_receives {iface : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.external iface f keymap = .ok t) : t.receives = s.receives := by
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | exact release_receives ok
    | (obtain ⟨_,_,_,_,_,done,last⟩ := seatEvent_ok ok
       rcases last with rfl | ⟨_,_,last⟩
       · exact install_receives done
       · exact (adopt_receives last).trans (install_receives done))

/-- A compositor event, including seat replacement and implicit clipboard
release on focus loss, preserves every outstanding receive offset. -/
theorem receive_receives {title app : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.receive title app f keymap = .ok t) : t.receives = s.receives := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    exact adopt_receives ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i u sent
  have initial : u.receives = s.receives := by rw [append_ok sent]; rfl
  refine Eq.trans ?_ initial
  split at ok
  · exact openWindow_receives ok
  · cases ok; rfl
  · cases ok; rfl
  · exact external_receives ok
  · split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      rw [bindClipboard_receives ok,bindCursor_receives cursor,bindSeat_receives seat]
    · cases ok; rfl
  · split at ok
    · split at ok
      · split at ok <;> try contradiction
        rename_i freed
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        rename_i done
        split at ok <;> try contradiction
        rename_i bound
        rw [bindClipboard_receives ok,bindSeat_receives bound]
        exact (install_receives done).trans (dropClipboard_receives freed)
      · exact swapCursor_receives ok
    · exact swapCursor_receives ok
  · cases ok; rfl

private theorem preparePool_receives {b : Shm.Binding} {w h : Nat}
    (ok : s.preparePool b w h = .ok (some t)) : t.receives = s.receives := by
  simp only [preparePool,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | (cases ok; done)
    | (cases ok
       rw [append_ok ‹_ = Except.ok t›]
       simp [receives,List.filterMap_cons,receiveOffset] <;> exact destroy_receives ‹_›)

/-- Neither changing a pool nor appending the writes of an upload asks
for a clipboard pipe. A blocked flush preserves the same list. -/
theorem flush_receives (ok : s.flush = .ok t) : t.receives = s.receives := by
  simp only [flush,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | (rw [append_ok ok]
       have prev := preparePool_receives ‹_›
       refine Eq.trans ?_ prev
       simp [receives,List.filterMap_map,List.filterMap_eq_nil_iff,receiveOffset])


/-- A pointer shape consumes no incoming descriptor. -/
theorem showPointer_receives (ok : s.showPointer = .ok t) : t.receives = s.receives := by
  simp only [showPointer,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | (rw [append_ok ok]; rfl)

/-- Window control messages preserve all receive offsets. -/
theorem control_receives {action : Client.Control} (ok : s.control action = .ok t) :
    t.receives = s.receives := by
  simp only [control,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]
  rfl

/-- Enqueueing an image does not change transient operations. -/
theorem enqueue_receives {g : Geometry} {image : Surface} {damage : Option IRect}
    (ok : s.enqueue g image damage = .ok t) : t.receives = s.receives := by
  simp only [enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok; rfl

/-- Repeat timers do not issue clipboard reads in the session. -/
theorem again_receives {now : Nat} (ok : s.again now = .ok t) : t.receives = s.receives := by
  unfold receives
  rw [(again_exact ok).2.2.2.1]

private theorem leaveSeat_receives (ok : s.leaveSeat = .ok t) : t.receives = s.receives := by
  simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | (rw [append_ok ok]; rfl)

private theorem dropPool_receives (ok : s.dropPool = .ok t) : t.receives = s.receives := by
  simp only [dropPool,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | (cases ok; rfl) | exact destroy_receives ok

private theorem closeShell_receives (ok : s.closeShell = .ok t) : t.receives = s.receives := by
  simp only [closeShell,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | (rw [append_ok ok]; rfl)

/-- Graceful shutdown may dispose an idle pool but neither drops nor
creates the clipboard pipes requested earlier in the turn. -/
theorem finish_receives (ok : s.finish = .ok t) : t.receives = s.receives := by
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i unbound _ _ freed _ _ left _ _ pool _ _ shell
  cases ok
  exact (closeShell_receives shell).trans <| (dropPool_receives pool).trans <|
    (leaveSeat_receives left).trans <| (dropClipboard_receives freed).trans <|
      unbindCursor_receives unbound


/-- Replay the changes to incoming descriptors. A refusal leaves the
output as it was. A clear starts the next display buffer. -/
def Turn.offsets (acc : List Nat) (x : Turn lim) : List Nat :=
  match x.cause with
  | .clear => []
  | .read =>
    match x.before.read with
    | .ok (.done _) => acc ++ [x.before.display.size]
    | _ => acc
  | _ => acc

/-- Exact descriptor accounting for each session operation. -/
theorem act_receives {c : Cause lim} (ok : s.act c = .ok t) :
    t.receives = Turn.offsets s.receives ⟨s,c⟩ := by
  cases c with
  | frame => exact receive_receives ok
  | clear | report | clock => cases ok; rfl
  | again => exact again_receives ok
  | showPointer => exact showPointer_receives ok
  | control => exact control_receives ok
  | enqueue => exact enqueue_receives ok
  | flush => exact flush_receives ok
  | copy =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => rfl
    | done => exact copy_receives got
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    simp only [Turn.offsets,got]
    cases a with
    | refused => rfl
    | done => exact read_receives got

/-- The entire receive list is reconstructed from the input session,
successful reads and buffer clears. -/
theorem Run.receives {xs : List (Turn lim)} (run : Run s xs t) :
    t.receives = xs.foldl Turn.offsets s.receives := by
  induction run with
  | refl => rfl
  | step _ _ ok ih => rw [act_receives ok,List.foldl_append,← ih]; rfl

/-- Except for preexisting operations in the starting buffer, a retained
offset comes from a concrete successful read after the last clear. -/
theorem Run.receive_source {xs : List (Turn lim)} (run : Run s xs t)
    {offset : Nat} (mem : offset ∈ t.receives) :
    (offset ∈ s.receives ∧ ∀ x ∈ xs, x.cause ≠ .clear) ∨
    ∃ pre u v post, xs = pre ++ ⟨u,.read⟩ :: post ∧ u.read = .ok (.done v) ∧
      offset = u.display.size ∧ ∀ x ∈ post, x.cause ≠ .clear := by
  induction run with
  | refl => exact .inl ⟨mem,by simp⟩
  | @step b d ys prior c ok ih =>
    rw [act_receives ok] at mem
    have change : c ≠ .clear ∧
        (offset ∈ b.receives ∨ (c = .read ∧ (∃ v, b.read = .ok (.done v)) ∧ offset = b.display.size)) := by
      cases c <;> simp [Turn.offsets] at mem ⊢
      all_goals first
        | exact mem
        | (split at mem
           · rcases List.mem_append.mp mem with old|one
             · exact .inl old
             · exact .inr ⟨⟨_,by assumption⟩,List.mem_singleton.mp one⟩
           · exact .inl mem)
    have keep (zs : List (Turn lim)) (still : ∀ x ∈ zs, x.cause ≠ .clear) (nc : c ≠ .clear) :
        ∀ x ∈ zs ++ [⟨b,c⟩], x.cause ≠ .clear := by
      intro x hx
      rcases List.mem_append.mp hx with old | one
      · exact still x old
      · obtain rfl := List.mem_singleton.mp one
        exact nc
    rcases change with ⟨nc,old | ⟨rfl,⟨v,read⟩,eq⟩⟩
    · rcases ih old with ⟨old,still⟩ | ⟨pre,u,v,post,rfl,read,eq,still⟩
      · exact .inl ⟨old,keep _ still nc⟩
      · exact .inr ⟨pre,u,v,post ++ [⟨b,c⟩],by simp,read,eq,keep _ still nc⟩
    · exact .inr ⟨ys,b,v,[],rfl,read,eq,by simp⟩

/-! ## A selection request in the output of a turn

Everything that a turn does after a copy only appends to the output. So the frame of `set_selection` stays
where `copyLocated` found it, until the bytes leave the process. -/

/-- The output of `s` is the beginning of the output of `t`. -/
def Grows (s t : Session lim) : Prop := ∃ more, t.display = s.display ++ more

theorem Grows.refl (s : Session lim) : Grows s s := ⟨{},by simp⟩

theorem Grows.trans {s t u : Session lim} (a : Grows s t) (b : Grows t u) : Grows s u := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x ++ y,by rw [hy,hx,ByteArray.append_assoc]⟩

private theorem Grows.same {s t : Session lim} (h : t.display = s.display) : Grows s t :=
  ⟨{},by simp [h]⟩

private theorem foldl_more (bs : List ByteArray) (b : ByteArray) :
    ∃ more, bs.foldl (· ++ ·) b = b ++ more := by
  induction bs generalizing b with
  | nil => exact ⟨{},by simp⟩
  | cons x xs ih =>
    obtain ⟨more,eq⟩ := ih (b ++ x)
    exact ⟨x ++ more,eq.trans ByteArray.append_assoc⟩

private theorem Grows.append {s t : Session lim} {packets : Array ByteArray}
    (ok : s.append packets = .ok t) : Grows s t := by
  rw [append_ok ok]
  obtain ⟨more,eq⟩ := foldl_more packets.toList s.display
  exact ⟨more,by rw [← eq,Array.foldl_toList]⟩

theorem copy_grows {payload : Clipboard.Payload lim} (ok : s.copy payload = .ok (.done t)) : Grows s t := by
  obtain ⟨_,_,out,_,_,_,rfl⟩ := copy_done ok
  obtain ⟨more,eq⟩ := foldl_more out.packets.toList s.display
  exact ⟨more,by rw [← eq,Array.foldl_toList]⟩

theorem read_grows (ok : s.read = .ok (.done t)) : Grows s t := by
  obtain ⟨out,_,_,rfl⟩ := read_done ok
  obtain ⟨more,eq⟩ := foldl_more out.packets.toList s.display
  exact ⟨more,by rw [← eq,Array.foldl_toList]⟩

private theorem destroy_grows {p : Shm.Pool lim} (ok : s.destroy p = .ok t) : Grows s t := by
  simp only [destroy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  have h := Grows.append ok
  exact h

private theorem preparePool_grows {b : Shm.Binding} {w h : Nat}
    (ok : s.preparePool b w h = .ok (some t)) : Grows s t := by
  simp only [preparePool,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; done)
    | (cases ok
       have h := Grows.append ‹_ = Except.ok t›
       first
         | exact h
         | (have d := destroy_grows (s := s) ‹s.destroy _ = .ok _›
            exact d.trans h))

/-- Publishing the waiting image comes after everything that is in the output. -/
theorem flush_grows (ok : s.flush = .ok t) : Grows s t := by
  simp only [flush,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (have h := Grows.append ok
       have prev := preparePool_grows ‹_›
       exact prev.trans h)

/-- So does the shape of the pointer. -/
theorem showPointer_grows (ok : s.showPointer = .ok t) : Grows s t := by
  simp only [showPointer,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _) | (have h := Grows.append ok; exact h)

/-- And so does the orderly end of the connection. -/
theorem finish_grows (ok : s.finish = .ok t) : Grows s t := by
  have shut {u v : Session lim} (ok : u.closeShell = .ok v) : Grows u v := by
    simp only [closeShell,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact .refl _) | (have h := Grows.append ok; exact h)
  have pool {u v : Session lim} (ok : u.dropPool = .ok v) : Grows u v := by
    simp only [dropPool,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | (cases ok; exact .refl _) | exact destroy_grows ok
  have seat {u v : Session lim} (ok : u.leaveSeat = .ok v) : Grows u v := by
    simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact .refl _) | (have h := Grows.append ok; exact h)
  have clip {u v : Session lim} (ok : u.dropClipboard = .ok v) : Grows u v := by
    simp only [dropClipboard,adopt,bind,Except.bind] at ok
    split at ok <;> try contradiction
    have h := Grows.append ok; exact h
  have cursor {u v : Session lim} (ok : u.unbindCursor = .ok v) : Grows u v := by
    simp only [unbindCursor,bind,Except.bind] at ok
    split at ok <;> try contradiction
    have h := Grows.append ok; exact h
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i unbound _ _ freed _ _ left _ _ dropped _ _ shell
  cases ok
  have e := shut shell
  exact (cursor unbound).trans <| (clip freed).trans <| (seat left).trans <| (pool dropped).trans e

/-- The last copy was made with the serial that the seat has now, and its source lives. -/
def Holding (s : Session lim) : Prop :=
  ∃ serial, s.seat.bind (·.serial) = some serial ∧
    (s.clipboard.holder s.client.registry serial).isSome = true

theorem copy_holding {payload : Clipboard.Payload lim} (ok : s.copy payload = .ok (.done t)) :
    t.Holding := by
  obtain ⟨seat,serial,out,has,num,made,rfl⟩ := copy_done ok
  exact ⟨serial,by simp [has,num],DataDevice.State.copy_holds made⟩

theorem Holding.read (h : s.Holding) (ok : s.read = .ok (.done t)) : t.Holding := by
  obtain ⟨serial,has,held⟩ := h
  obtain ⟨out,made,_,rfl⟩ := read_done ok
  refine ⟨serial,has,?_⟩
  unfold DataDevice.State.read at made
  repeat' split at made
  all_goals rw [(DataDevice.Step.write_ok made).1]; exact held

/-- Then another copy sends no selection request. -/
theorem Holding.copy (h : s.Holding) {payload : Clipboard.Payload lim}
    (ok : s.copy payload = .ok (.done t)) : (s.copyLocated payload).2 = none := by
  obtain ⟨serial,has,held⟩ := h
  rcases copyLocated_done ok with ⟨_,_,_,_,no,_⟩ | ⟨c,d,_,dev,_,num,_⟩
  · exact no
  · unfold copyLocated
    rw [dev,has]
    cases made : s.clipboard.copy s.client.registry payload serial with
    | error _ => simp only [made]
    | ok out =>
      simp only [made]
      split
      · rfl
      · exact DataDevice.State.copy_held made held _

/-- The output of a copy without its selection request: the bytes before the copy, and then every other
request of the copy, whole and in order. The objects are those of the full output. -/
theorem copyLocated_without {payload : Clipboard.Payload lim} (ok : s.copy payload = .ok (.done t))
    {c : DataDevice.Claim} (mark : (s.copyLocated payload).2 = some c) :
    ∃ (out : DataDevice.Output lim) (kept : List ByteArray),
      s.clipboard.copy s.client.registry payload c.serial = .ok out ∧
      t.client.registry = out.registry ∧ t.clipboard = out.state ∧
      DataDevice.Request.Written lim t.client.registry.endian
        (out.requests.filter DataDevice.Request.other) kept ∧
      DataDevice.without c.start c.stop t.display = kept.foldl (· ++ ·) s.display := by
  obtain ⟨seat,serial,out,has,num,made,rfl⟩ := copy_done ok
  have same : serial = c.serial := by
    rcases copyLocated_done ok with ⟨_,_,_,_,no,_⟩ | ⟨_,_,yes,_,_,n,_⟩
    · rw [mark] at no; cases no
    · rw [mark] at yes; cases yes
      rw [has] at n
      exact Option.some.inj (num.symm.trans n)
  subst same
  have located : DataDevice.locate s.display.size out.requests out.packets.toList = some c := by
    unfold copyLocated at mark
    split at mark <;> try cases mark
    rename_i n _ now
    rw [has] at now
    cases Option.some.inj (num.symm.trans now)
    rw [made] at mark
    dsimp only at mark
    split at mark <;> try cases mark
    exact mark
  obtain ⟨kept,written,eq⟩ := DataDevice.State.copy_without made s.display located
  exact ⟨out,kept,made,rfl,rfl,written,eq⟩

/-- Every marked selection request can be left out of the output of the copy. -/
theorem copyLocated_separable {payload : Clipboard.Payload lim} (ok : s.copy payload = .ok (.done t))
    {c : DataDevice.Claim} (mark : (s.copyLocated payload).2 = some c) :
    DataDevice.Separable lim c t.display := by
  obtain ⟨out,kept,made,reg,_,written,eq⟩ := copyLocated_without ok mark
  rcases copyLocated_done ok with ⟨_,_,_,_,no,_⟩ | ⟨d,_,yes,_,_,_,_,_,inside⟩
  · rw [mark] at no; cases no
  rw [mark] at yes; cases yes
  obtain ⟨seat,serial,out',has,num,made',rfl⟩ := copy_done ok
  have serial_ : serial = c.serial := by
    rcases copyLocated_done ok with ⟨_,_,_,_,no,_⟩ | ⟨_,_,yes,_,_,n,_⟩
    · rw [mark] at no; cases no
    · rw [mark] at yes; cases yes
      rw [has] at n
      exact Option.some.inj (num.symm.trans n)
  subst serial_
  cases Except.ok.inj (made.symm.trans made')
  have located : DataDevice.locate s.display.size out.requests out.packets.toList = some c := by
    unfold copyLocated at mark
    split at mark <;> try cases mark
    rename_i n _ now
    rw [has] at now
    cases Option.some.inj (num.symm.trans now)
    rw [made] at mark
    dsimp only at mark
    split at mark <;> try cases mark
    exact mark
  have full := made
  simp only [DataDevice.State.copy,bind,Except.bind] at full
  have full : DataDevice.Request.Written lim out.registry.endian out.requests out.packets.toList := by
    repeat' split at full
    all_goals first
      | contradiction
      | (have w := DataDevice.Step.write_ok full; rw [w.1]; exact w.2)
  refine ⟨_,s.display,{},out.requests,out.packets.toList,kept,full,located,?_,inside,written,?_⟩
  · simp
  · rw [eq]; simp

/-- The end of the living source, as the loop makes it after a denied selection request: the source is
destroyed and its number is retired, no other clipboard object changes, and no later copy finds it. So the
next copy makes a new source, even with the same serial. -/
theorem cancelled_ends {title app : String} {x : DataDevice.Source lim} (source : s.clipboard.source = some x)
    (live : (s.client.registry.resolve x.handle).isSome) (manager : s.clipboard.manager.isSome)
    (own : 2 < x.handle.id) (ok : s.receive title app ⟨x.handle.id,2,{}⟩ = .ok t) :
    t.clipboard = {s.clipboard with source := none} ∧
      s.client.registry.retire x.handle = .ok t.client.registry ∧
      ∃ frame, DataDevice.Request.Written lim t.client.registry.endian [.destroySource x.handle] frame ∧
        t.display = frame.foldl (· ++ ·) s.display := by
  obtain ⟨y,has⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨found,_,name,_⟩ := Registry.State.resolved has
  have clip : s.forClipboard ⟨x.handle.id,2,{}⟩ = true := by
    simp [forClipboard,DataDevice.handles,manager,own,found,name]
  simp only [receive,bind,Except.bind,clip,ite_true] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i out made
  obtain ⟨state,registry,requests,_⟩ := DataDevice.State.cancelled_ends source live made
  have written := made
  simp only [DataDevice.State.receive,bind,Except.bind] at written
  split at written <;> try contradiction
  have w := DataDevice.Step.write_ok written
  have w : DataDevice.Request.Written lim out.registry.endian out.requests out.packets.toList := by
    rw [w.1]; exact w.2
  rw [requests] at w
  rw [append_ok ok]
  exact ⟨state,registry,out.packets.toList,w,by simp⟩

/-! ## A keymap frame is no other event -/

section
open Wire

private theorem bind_ok {α β : Type} {x : Result α} {g : α → Result β} {b : β} (ok : (x >>= g) = .ok b) :
    ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem read32_pos {e : Endian} {r s : Bytes.Reader} {x : UInt32} (ok : e.read32 r = .ok (x,s)) :
    s.pos = r.pos + 4 := by
  cases e
  · exact (Bytes.Reader.u32le_step ok).pos
  · exact (Bytes.Reader.u32be_step ok).pos

-- One round of the loop over the arguments, whatever reads one of them.
private theorem peel {one : ArgType → Nat → Bytes.Reader → Result (Arg × Bytes.Reader)} {t : ArgType}
    {ts : List ArgType} {slot : Nat} {args : List Arg} {r : Bytes.Reader} {st : Nat × List Arg × Bytes.Reader}
    (ran : (forIn (m := Result) (t::ts) (slot,args,r) fun t s => do
      let (x,next) ← one t s.1 s.2.2
      if t == .fd then return .yield (s.1+1,x::s.2.1,next)
      return .yield (s.1,x::s.2.1,next)) = .ok st) :
    ∃ x next slot', one t slot r = .ok (x,next) ∧ (forIn (m := Result) ts (slot',x::args,next) fun t s => do
      let (x,next) ← one t s.1 s.2.2
      if t == .fd then return .yield (s.1+1,x::s.2.1,next)
      return .yield (s.1,x::s.2.1,next)) = .ok st := by
  rw [List.forIn_cons] at ran
  obtain ⟨a,got,ran⟩ := bind_ok ran
  obtain ⟨⟨x,next⟩,one_,got⟩ := bind_ok got
  dsimp only at got
  split at got <;> cases got
  · exact ⟨x,next,_,one_,ran⟩
  · exact ⟨x,next,_,one_,ran⟩

-- The arguments are read one after the other from the start of the body to its end.
private theorem unpack_reads {e : Endian} {f : Wire.Frame} {lim : Limits} {args : List Arg} {s : Schema}
    (ok : Arguments.unpack lim e s f = .ok args) : ∃ (one : ArgType → Nat → Bytes.Reader →
      Result (Arg × Bytes.Reader)) (st : Nat × List Arg × Bytes.Reader),
    (∀ slot r x n, one .uint slot r = .ok (x,n) → n.pos = r.pos + 4) ∧
    (∀ slot r x n, one .int slot r = .ok (x,n) → n.pos = r.pos + 4) ∧
    (∀ slot r x n, one (.object false) slot r = .ok (x,n) → n.pos = r.pos + 4) ∧
    (∀ slot r x n, one .fd slot r = .ok (x,n) → n.pos = r.pos) ∧
    (∀ slot r x n, one .array slot r = .ok (x,n) → r.pos + 4 ≤ n.pos) ∧
    (∀ slot r x n, one (.string false) slot r = .ok (x,n) → r.pos + 4 ≤ n.pos) ∧
    f.body.size = st.2.2.pos ∧
    (forIn (m := Result) s.types (0,[],.ofBytes f.body "Wayland arguments") fun t s => do
      let (x,next) ← one t s.1 s.2.2
      if t == .fd then return .yield (s.1+1,x::s.2.1,next)
      return .yield (s.1,x::s.2.1,next)) = .ok st := by
  obtain ⟨_,_,_,_,_,_,_,r,whole,pos⟩ := Arguments.unpack_ok ok
  replace whole : (if (f.objectId != s.objectId || f.opcode != s.opcode) = true then _ else _) = Except.ok _ := whole
  split at whole
  · cases whole
  obtain ⟨st,ran,last⟩ := bind_ok whole
  cases last
  refine ⟨_,st,?_,?_,?_,?_,?_,?_,pos.symm,ran⟩
  · intro slot r x n ok
    obtain ⟨⟨_,_⟩,k,l⟩ := bind_ok ok
    cases l; exact read32_pos k
  · intro slot r x n ok
    obtain ⟨⟨_,_⟩,k,l⟩ := bind_ok ok
    cases l; exact read32_pos k
  · intro slot r x n ok
    obtain ⟨⟨_,_⟩,k,l⟩ := bind_ok ok
    cases l
    obtain ⟨⟨_,_⟩,k,l⟩ := bind_ok k
    replace l : (if _ then _ else _) = Except.ok _ := l
    split at l <;> cases l
    exact read32_pos k
  · intro slot r x n ok
    cases ok; rfl
  · intro slot r x n ok
    obtain ⟨⟨_,_⟩,k,l⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,d,l⟩ := bind_ok l
    cases l
    obtain ⟨⟨_,a⟩,b,d⟩ := bind_ok d
    obtain ⟨⟨_,_⟩,al,d⟩ := bind_ok d
    cases d
    have := read32_pos k
    have := (Bytes.Reader.bytesN_step b).pos
    have := (Bytes.Reader.skip_step al).pos
    omega
  · intro slot r x n ok
    obtain ⟨⟨_,_⟩,t,l⟩ := bind_ok ok
    cases l
    obtain ⟨⟨w,_⟩,k,t⟩ := bind_ok t
    have := read32_pos k
    replace t : (if _ then _ else _) = Except.ok _ := t
    split at t
    · cases t
    obtain ⟨⟨_,_⟩,b,t⟩ := bind_ok t
    obtain ⟨⟨_,_⟩,z,t⟩ := bind_ok t
    have := (Bytes.Reader.bytesN_step b).pos
    have := (Bytes.Reader.u8_step z).pos
    replace t : (if _ then _ else _) = Except.ok _ := t
    split at t
    · cases t
    dsimp only at t
    split at t
    · obtain ⟨⟨_,_⟩,al,t⟩ := bind_ok t
      cases t
      have := (Bytes.Reader.skip_step al).pos
      dsimp only at *
      omega
    · cases t

-- The body of a keymap frame has eight bytes, so it is no other event.
private theorem keymap_body {e : Endian} {f : Wire.Frame} {lim : Limits} {args : List Arg} {id : UInt32}
    {op : UInt16} (ok : Arguments.unpack lim e ⟨id,op,[.uint,.fd,.uint]⟩ f = .ok args) : f.body.size = 8 := by
  obtain ⟨one,st,u,_,_,d,_,_,size,ran⟩ := unpack_reads ok
  obtain ⟨_,_,_,a,ran⟩ := peel ran
  obtain ⟨_,_,_,b,ran⟩ := peel ran
  obtain ⟨_,_,_,c,ran⟩ := peel ran
  cases ran
  have := u _ _ _ _ a
  have := d _ _ _ _ b
  have := u _ _ _ _ c
  simp only [Bytes.Reader.ofBytes] at *
  omega

private theorem other_body {e : Endian} {f : Wire.Frame} {lim : Limits} {args : List Arg} {s : Schema}
    (types : s.types ∈ [[.uint],[.object false],[.int,.int,.array],[.uint,.string false,.uint]])
    (ok : Arguments.unpack lim e s f = .ok args) : f.body.size ≠ 8 := by
  obtain ⟨one,st,u,i,o,_,arr,str,size,ran⟩ := unpack_reads ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at types
  rcases types with h | h | h | h <;> rw [h] at ran
  · obtain ⟨_,_,_,a,ran⟩ := peel ran
    cases ran
    have := u _ _ _ _ a
    simp only [Bytes.Reader.ofBytes] at *
    omega
  · obtain ⟨_,_,_,a,ran⟩ := peel ran
    cases ran
    have := o _ _ _ _ a
    simp only [Bytes.Reader.ofBytes] at *
    omega
  · obtain ⟨_,_,_,a,ran⟩ := peel ran
    obtain ⟨_,_,_,b,ran⟩ := peel ran
    obtain ⟨_,_,_,c,ran⟩ := peel ran
    cases ran
    have := i _ _ _ _ a
    have := i _ _ _ _ b
    have := arr _ _ _ _ c
    simp only [Bytes.Reader.ofBytes] at *
    omega
  · obtain ⟨_,_,_,a,ran⟩ := peel ran
    obtain ⟨_,_,_,b,ran⟩ := peel ran
    obtain ⟨_,_,_,c,ran⟩ := peel ran
    cases ran
    have := u _ _ _ _ a
    have := str _ _ _ _ b
    have := u _ _ _ _ c
    simp only [Bytes.Reader.ofBytes] at *
    omega

-- So the client passes it on, or drops it if its keyboard was destroyed.
private theorem keymap_client {c : Client.State lim} {f : Wire.Frame} {x : Registry.Entry} {args : List Arg}
    {o : Client.Output lim} (at_ : c.registry.lookup f.objectId = some x) (code : f.opcode = 0)
    (read : Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f = .ok args)
    (ok : c.receive f = .ok o) : o.state = c ∧ o.requests = #[] ∧
      (o.notice = .none ∧ x.retired = true ∨ o.notice = .external x ∧ x.retired = false) := by
  obtain ⟨id,op,body⟩ := f
  dsimp only at code
  subst code
  have eight := keymap_body read
  -- Every other reader of this frame stops at its arguments.
  have no (types : List ArgType) (t : types ∈ [[.uint],[.object false],[.int,.int,.array],
      [.uint,.string false,.uint]]) : ∃ e : UInt32 → UInt16 → Error, ∀ i op,
      Arguments.unpack lim c.registry.endian ⟨i,op,types⟩ ⟨id,0,body⟩ = .error (e i op) := by
    have one i op : ∃ e, Arguments.unpack lim c.registry.endian ⟨i,op,types⟩ ⟨id,0,body⟩ = .error e := by
      cases h : Arguments.unpack lim c.registry.endian ⟨i,op,types⟩ ⟨id,0,body⟩ with
      | error e => exact ⟨e,rfl⟩
      | ok => exact absurd eight (other_body t h)
    exact ⟨fun i op => (one i op).choose,fun i op => (one i op).choose_spec⟩
  obtain ⟨_,n1⟩ := no [.uint] (by simp)
  obtain ⟨_,n2⟩ := no [.object false] (by simp)
  obtain ⟨_,n3⟩ := no [.int,.int,.array] (by simp)
  obtain ⟨_,n4⟩ := no [.uint,.string false,.uint] (by simp)
  simp only [Client.State.receive,at_,n1,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · exfalso
    split at ok <;> try contradiction
    rename_i got
    simp only [Registry.State.receive,n4,bind,Except.bind,pure,Except.pure] at got
    repeat' split at got
    all_goals first
      | contradiction
      | simp_all
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact ⟨rfl,rfl,.inl ⟨rfl,‹_›⟩⟩
  rename_i live
  have live : x.retired = false := Bool.eq_false_iff.mpr live
  suffices last : o = {state := c,notice := .external x} by
    subst last; exact ⟨rfl,rfl,.inr ⟨rfl,live⟩⟩
  repeat' split at ok
  all_goals try contradiction
  -- An event of a window. The function is private there, but its first step shows it.
  all_goals
    conv at ok => lhs; whnf
    simp only [n1,n2,n3,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · repeat' split at ok
      all_goals contradiction
    · cases ok; rfl
end

/-! ## What the seat accepts (Plan.md §4.10 B-1, B-6)

A frame of the seat, the keyboard or the pointer passes `Seat.State.receive` with the same payload, and
its events and the new seat come together. If anything refuses the frame, there is no new session. -/

/-- The interfaces whose events the seat reads. -/
def inputs : List String := ["wl_seat","wl_keyboard","wl_pointer"]

/-- The frame comes from a live object of the table with one of these interfaces. The seat accepted it with
this payload, and `t` has the seat of that step and its events after the ones of `s`. -/
def Passed (s : Session lim) (f : Wire.Frame) (keymap : Option ByteArray) (t : Session lim) : Prop :=
  ∃ x p seat o, s.client.registry.lookup f.objectId = some x ∧ x.retired = false ∧ x.iface ∈ inputs ∧
    s.presentation = some p ∧ s.seat = some seat ∧
    seat.receive s.client (fun _ => some p.surface) f keymap s.now = .ok o ∧
    t.seat = some o.state ∧ t.events = s.events ++ o.deliveries.toList.flatMap (·.events)

/-- The client gives this frame to the seat. -/
def isInput (s : Session lim) (f : Wire.Frame) : Bool :=
  match s.client.receive f with
  | .ok ⟨_,.external x,_⟩ => x.iface ∈ inputs
  | _ => false

/-- The seat comes new from the table, or there is none. -/
def Renewed (t : Session lim) : Prop :=
  t.seat = none ∨ ∃ r o, Seat.bindSeat (lim := lim) r = .ok o ∧ t.seat = some o.state

private theorem install_events {s t : Session lim} {o : Seat.Output lim} (ok : s.install o = .ok t) :
    t.events = s.events ++ o.deliveries.toList.flatMap (·.events) := by
  simp only [install,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [append_ok ok]

private theorem adopt_events {s t : Session lim} {o : DataDevice.Output lim} (ok : s.adopt o = .ok t) :
    t.events = s.events := by
  unfold adopt at ok
  rw [append_ok ok]

private theorem clip_foreign {s : Session lim} {f : Wire.Frame} (ours : s.forClipboard f = true)
    {o : Client.Output lim} (got : s.client.receive f = .ok o) :
    (∀ x, o.notice = .external x → x.iface ∉ inputs) ∧ ∀ e, o.notice ≠ .core e := by
  simp only [forClipboard,DataDevice.handles,Bool.and_eq_true,decide_eq_true_eq] at ours
  obtain ⟨⟨big,_⟩,ours⟩ := ours
  refine ⟨fun x n m => ?_,fun e n => ?_⟩
  · rw [(Client.State.receive_sender got n).1] at ours
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h | h | h <;> simp [h] at ours
  · rcases Client.State.receive_core got n with h | h <;> rw [h] at big <;> exact absurd big (by decide)

private theorem bindSeat_renews {s t : Session lim} (ok : s.bindSeat = .ok t) :
    t.seat = s.seat ∨ s.seat = none ∧ t.Renewed := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .inl rfl
  · rename_i none_
    split at ok <;> try contradiction
    rename_i bound
    refine .inr ⟨by cases h : s.seat <;> simp_all,.inr ⟨_,_,bound,install_seat ok⟩⟩

private theorem openWindow_renews {s t : Session lim} {title app : String}
    (ok : s.openWindow title app = .ok t) : t.seat = s.seat ∨ s.seat = none ∧ t.Renewed := by
  simp only [openWindow,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i shm _ _ seat _ _ _ _ _ _ _ _ shown _ _ bound
  have d : t.seat = _ := (bindClipboard_same ok).2.1.trans ((bindCursor_seat bound).trans (append_same shown).2.1)
  have k := bindSeat_renews seat
  rw [(append_same shm).2.1] at k
  unfold Renewed at *
  rw [d]
  exact k

private theorem external_seat {s t : Session lim} {iface : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.external iface f keymap = .ok t) : ∃ p, s.presentation = some p ∧
      (iface ∈ inputs → s.seatEvent p.surface iface f keymap = .ok t) ∧
      (iface ∉ inputs → t.seat = s.seat) := by
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i p shown
  refine ⟨p,shown,?_⟩
  split at ok <;> try contradiction
  all_goals
    first
      | exact ⟨fun _ => ok,fun n => absurd (by simp [inputs]) n⟩
      | exact ⟨fun m => absurd m (by decide),fun _ => (release_same ok).2⟩
      | (refine ⟨fun m => absurd m (by decide),fun _ => ?_⟩
         repeat' split at ok
         all_goals first | contradiction | (cases ok; rfl))

/-- A frame that the seat has to read is accepted by the seat, or by nobody. Any other frame leaves the seat
as it is, unless there was none or the compositor takes it back. Then a new one may come. -/
theorem receive_seat {s t : Session lim} {title app : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (ok : s.receive title app f keymap = .ok t) :
    if s.isInput f then s.Passed f keymap t
    else t.seat = s.seat ∧ s.vacated f = false ∨ (s.seat = none ∨ s.vacated f = true) ∧ t.Renewed := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i ours
    split at ok <;> try contradiction
    have quiet : s.isInput f = false ∧ s.vacated f = false := by
      unfold isInput vacated
      cases got : s.client.receive f with
      | error => exact ⟨rfl,by cases s.seat <;> rfl⟩
      | ok o =>
        obtain ⟨c,n,q⟩ := o
        have k := clip_foreign ours got
        cases n with
        | external x => exact ⟨by simpa using k.1 x rfl,by cases s.seat <;> rfl⟩
        | core e => exact absurd rfl (k.2 e)
        | _ => exact ⟨rfl,by cases s.seat <;> rfl⟩
    rw [quiet.1,ite_eq_right (by decide)]
    exact .inl ⟨(adopt_same ok).2,quiet.2⟩
  split at ok <;> try contradiction
  rename_i o got
  split at ok <;> try contradiction
  rename_i u sent
  have a := append_same sent
  obtain ⟨c,n,q⟩ := o
  have still : s.vacated f = false ∨ s.vacated f = true := by cases s.vacated f <;> simp
  split at ok
  · next eq =>
    cases eq
    have dull : s.isInput f = false ∧ s.vacated f = false := by
      unfold isInput vacated; rw [got]; exact ⟨rfl,by cases s.seat <;> rfl⟩
    rw [dull.1,dull.2,ite_eq_right (by decide)]
    have k := openWindow_renews ok
    rw [a.2.1] at k
    exact k.elim (fun e => .inl ⟨e,rfl⟩) fun ⟨e,r⟩ => .inr ⟨.inl e,r⟩
  · next eq =>
    cases eq; cases ok
    have dull : s.isInput f = false ∧ s.vacated f = false := by
      unfold isInput vacated; rw [got]; exact ⟨rfl,by cases s.seat <;> rfl⟩
    rw [dull.1,dull.2,ite_eq_right (by decide)]
    exact .inl ⟨a.2.1,rfl⟩
  · next eq =>
    cases eq; cases ok
    have dull : s.isInput f = false ∧ s.vacated f = false := by
      unfold isInput vacated; rw [got]; exact ⟨rfl,by cases s.seat <;> rfl⟩
    rw [dull.1,dull.2,ite_eq_right (by decide)]
    exact .inl ⟨a.2.1,rfl⟩
  · next x eq =>
    cases eq
    have v : s.vacated f = false := by unfold vacated; rw [got]; cases s.seat <;> rfl
    have i : s.isInput f = decide (x.iface ∈ inputs) := by unfold isInput; rw [got]
    have same := Client.State.receive_external got rfl
    dsimp only at same
    rw [append_ok sent,same] at ok
    obtain ⟨p,shown,input,other⟩ := external_seat ok
    by_cases m : x.iface ∈ inputs
    · rw [i,ite_eq_left (by simpa using m)]
      obtain ⟨seat,o,w,has,took,done,last⟩ := seatEvent_ok (input m)
      obtain ⟨at_,live⟩ := Client.State.receive_sender got rfl
      refine ⟨x,p,seat,o,at_,live,m,shown,has,took,?_⟩
      have a := install_seat done
      have b := install_events done
      dsimp only at b
      rcases last with rfl | ⟨y,_,last⟩
      · exact ⟨a,b⟩
      · exact ⟨(adopt_same last).2.trans a,(adopt_events last).trans b⟩
    · rw [i,ite_eq_right (by simpa using m)]
      exact .inl ⟨other m,v⟩
  · next eq =>
    cases eq
    have dull : s.isInput f = false ∧ s.vacated f = false := by
      unfold isInput vacated; rw [got]; exact ⟨rfl,by cases s.seat <;> rfl⟩
    rw [dull.1,dull.2,ite_eq_right (by decide)]
    split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      have d : t.seat = _ := (bindClipboard_same ok).2.1.trans (bindCursor_seat cursor)
      have k := bindSeat_renews seat
      rw [a.2.1] at k
      unfold Renewed at *
      rw [d]
      exact k.elim (fun e => .inl ⟨e,rfl⟩) fun ⟨e,r⟩ => .inr ⟨.inl e,r⟩
    · cases ok; exact .inl ⟨a.2.1,rfl⟩
  · next g eq =>
    cases eq
    have dull : s.isInput f = false := by unfold isInput; rw [got]
    rw [dull,ite_eq_right (by decide)]
    split at ok
    · rename_i seat has
      have v : s.vacated f = (seat.global == g) := by unfold vacated; rw [got,← a.2.1,has]
      split at ok
      · rename_i mine
        repeat (split at ok <;> try contradiction)
        rename_i bound
        refine .inr ⟨.inr (v.trans mine),?_⟩
        unfold Renewed
        rw [(bindClipboard_same ok).2.1]
        rcases bindSeat_renews bound with e | ⟨_,e⟩
        · exact .inl e
        · exact e
      · rename_i other
        exact .inl ⟨(swapCursor_seat ok).trans a.2.1,v.trans (Bool.eq_false_iff.mpr other)⟩
    · rename_i no
      refine .inl ⟨(swapCursor_seat ok).trans a.2.1,?_⟩
      unfold vacated
      rw [← a.2.1]
      cases e : u.seat with
      | none => rfl
      | some seat => exact absurd e (no seat)
  · next far _ _ _ _ _ =>
    cases ok
    have i : s.isInput f = false := by
      unfold isInput; rw [got]
      cases n <;> simp_all
    have v : s.vacated f = false := by
      unfold vacated; rw [got]
      cases s.seat with
      | none => rfl
      | some => cases n with
        | core e => cases e <;> simp_all
        | _ => rfl
    rw [i,v,ite_eq_right (by decide)]
    exact .inl ⟨a.2.1,rfl⟩

/-- A keymap that comes with a frame has the size that the frame announces, and that is within the limits.
A live keyboard gives it to the seat, which has this keymap or none afterwards. If the keyboard was
destroyed, the bytes are dropped. Neither says anything to the window. -/
theorem receive_keymap {s t : Session lim} {title app : String} {f : Wire.Frame} {bytes : ByteArray}
    (ok : s.receive title app f (some bytes) = .ok t) :
    s.keymapSize f = .ok (some bytes.size) ∧ ∃ x format size,
      s.client.registry.lookup f.objectId = some x ∧ x.iface = "wl_keyboard" ∧ f.opcode = 0 ∧
      Wire.Arguments.unpack lim s.client.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      size.toNat = bytes.size ∧ bytes.size ≤ lim.displayReply ∧ bytes.size ≤ 262144 ∧
      t.events = s.events ∧
      (x.retired = true ∧ t.seat = s.seat ∨ x.retired = false ∧ ∃ seat, t.seat = some seat ∧
        seat.repeats.held = none ∧
        if format = 1 then ∃ map, XkbKeymap.decode lim bytes = .ok map ∧ seat.keymap = some map
        else seat.keymap = none) := by
  have whole := ok
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i asked sized
  split at ok <;> try contradiction
  rename_i equal
  have equal : asked = some bytes.size := by simpa using equal
  rw [equal] at sized
  refine ⟨sized,?_⟩
  simp only [keymapSize,bind,Except.bind,pure,Except.pure] at sized
  split at sized
  · cases sized
  rename_i theirs
  split at sized <;> try contradiction
  rename_i x at_
  split at sized
  · cases sized
  rename_i board
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at board
  split at sized <;> try contradiction
  split at sized <;> try contradiction
  rename_i format size read
  split at sized <;> try contradiction
  rename_i fits
  split at sized <;> try contradiction
  rename_i small
  have length : size.toNat = bytes.size := by simpa [pure,Except.pure] using sized
  refine ⟨x,format,size,at_,board.1,board.2,read,length,length ▸ (Limits.check_eq_ok_iff ..).mp fits,
    length ▸ Nat.le_of_not_lt small,?_⟩
  rw [ite_eq_right (by simpa using theirs)] at ok
  split at ok <;> try contradiction
  rename_i o got
  obtain ⟨same,none_,notice⟩ := keymap_client at_ board.2 read got
  rcases notice with ⟨notice,gone⟩ | ⟨notice,live⟩
  · split at ok <;> try contradiction
    rename_i u sent
    rw [notice] at ok
    dsimp only at ok
    cases ok
    rw [append_ok sent]
    exact ⟨rfl,.inl ⟨gone,rfl⟩⟩
  · have mine : s.isInput f = true := by
      obtain ⟨c,n,q⟩ := o
      dsimp only at notice
      subst notice
      unfold isInput; rw [got]
      simp [board.1,inputs]
    have k := receive_seat whole
    rw [ite_eq_left mine] at k
    obtain ⟨y,p,seat,o,_,_,_,_,has,took,now_,events⟩ := k
    obtain ⟨_,_,who,args,sender,_,kind,_⟩ := Seat.State.receive_checked took
    obtain ⟨rfl,_⟩ := kind.mp rfl
    obtain ⟨format',size',b,e,read',_,_,_,map,held,quiet,_⟩ := Seat.State.receive_keymapped took sender board.2
    cases e
    rw [read] at read'
    cases read'
    refine ⟨by rw [events,quiet]; simp,.inr ⟨live,o.state,now_,held,map⟩⟩

/-- The mask of a `wl_seat.capabilities` event that the seat reads. -/
def capability (s : Session lim) (f : Wire.Frame) : Option UInt32 :=
  if s.isInput f then s.seat.bind (·.capability s.client.registry f) else none

/-- The devices that the compositor said the present seat has: the mask of its last
`wl_seat.capabilities`, and 0 before the first. -/
def devices (xs : List (Turn lim)) : UInt32 :=
  xs.foldl (fun last x => match x.cause with
    | .frame _ _ f _ => if x.before.vacated f then 0 else (x.before.capability f).getD last
    | _ => last) 0

private def Equipped (s : Session lim) (mask : UInt32) : Prop :=
  match s.seat with
  | none => mask = 0
  | some seat => seat.Closed ∧ seat.pointer.isSome = (mask &&& 1 != 0) ∧
      seat.keyboard.isSome = (mask &&& 2 != 0)

private theorem Equipped.same {s t : Session lim} {mask : UInt32} (h : s.Equipped mask)
    (e : t.seat = s.seat) : t.Equipped mask := by
  unfold Equipped at *
  rw [e]; exact h

private theorem Renewed.equipped {t : Session lim} (h : t.Renewed) : t.Equipped 0 := by
  unfold Equipped
  rcases h with e | ⟨r,o,bound,e⟩
  · rw [e]
  · rw [e]
    obtain ⟨a,b,c,_⟩ := Seat.bindSeat_closed bound
    refine ⟨a,?_,?_⟩
    · rw [b]; rfl
    · rw [c]; rfl

private theorem act_equipped {s t : Session lim} {c : Cause lim} {mask : UInt32} (h : s.Equipped mask)
    (ok : s.act c = .ok t) : t.Equipped (match c with
      | .frame _ _ f _ => if s.vacated f then 0 else (s.capability f).getD mask
      | _ => mask) := by
  cases c with
  | frame title app f keymap =>
    dsimp only
    have k := receive_seat ok
    by_cases mine : s.isInput f = true
    · rw [ite_eq_left mine] at k
      obtain ⟨x,p,seat,o,at_,_,_,_,has,took,now_,_⟩ := k
      have v : s.vacated f = false := by
        unfold isInput at mine
        unfold vacated
        split at mine
        · rename_i got; rw [got,has]
        · cases mine
      rw [v,ite_eq_right (by decide)]
      unfold Equipped at h ⊢
      rw [has] at h
      rw [now_]
      unfold capability
      rw [ite_eq_left mine,has]
      have d := (Seat.State.receive_devices took).2
      refine ⟨Seat.State.receive_closed h.1 took,?_⟩
      simp only [Option.bind_some]
      split at d
      · rename_i e; rw [e]; exact d
      · rename_i e; rw [e]; exact ⟨(congrArg _ d.1).trans h.2.1,(congrArg _ d.2).trans h.2.2⟩
    · rw [ite_eq_right mine] at k
      have none_ : s.capability f = none := by unfold capability; exact ite_eq_right mine
      rw [none_]
      rcases k with ⟨e,v⟩ | ⟨why,new⟩
      · rw [v]; exact h.same e
      · have e := new.equipped
        split
        · exact e
        · rename_i v
          rcases why with n | n
          · unfold Equipped at h
            rw [n] at h
            cases h
            exact e
          · exact absurd n v
  | clear | report | clock => cases ok; exact h.same rfl
  | showPointer => exact h.same (showPointer_sends ok).2.1
  | control => exact h.same (control_same ok).2
  | enqueue => exact h.same (enqueue_same ok).2
  | flush => exact h.same (flush_same ok).2
  | again now =>
    simp only [act,again,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i seat has
      split at ok <;> try contradiction
      rename_i got
      have e := install_seat ok
      unfold Equipped at h ⊢
      rw [has] at h
      rw [e]
      have d := Seat.State.again_devices got
      exact ⟨Seat.State.again_closed h.1 got,(congrArg _ d.1).trans h.2.1,(congrArg _ d.2).trans h.2.2⟩
    · cases ok; exact h.same rfl
  | copy payload =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact h.same rfl
    | done u => exact h.same (copy_same got).2
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact h.same rfl
    | done u => exact h.same (read_same got).2

/-- Along a history the seat has the devices that the compositor said last, and the stream of its pointer is
closed when no window has the pointer. -/
theorem run_devices {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t) (fresh : s.seat = none)
    {seat : Seat.State} (has : t.seat = some seat) : seat.Closed ∧
      seat.pointer.isSome = (devices xs &&& 1 != 0) ∧ seat.keyboard.isSome = (devices xs &&& 2 != 0) := by
  have all : t.Equipped (devices xs) := by
    clear has
    induction run with
    | refl => unfold Equipped; rw [fresh]; rfl
    | step run c ok ih =>
      have k := act_equipped ih ok
      unfold devices at k ⊢
      rw [List.foldl_append]
      cases c <;> exact k
  unfold Equipped at all
  rw [has] at all
  exact all

private def Light (s : Session lim) : Prop := ∀ seat, s.seat = some seat → seat.Small lim

private theorem Light.same {s t : Session lim} (h : s.Light) (e : t.seat = s.seat) : t.Light := by
  unfold Light at *
  rw [e]; exact h

private theorem act_light {s t : Session lim} {c : Cause lim} (h : s.Light) (ok : s.act c = .ok t) : t.Light := by
  cases c with
  | frame title app f keymap =>
    have k := receive_seat ok
    by_cases mine : s.isInput f = true
    · rw [ite_eq_left mine] at k
      obtain ⟨x,p,seat,o,_,_,_,_,has,took,now_,_⟩ := k
      intro next e
      rw [now_] at e
      cases e
      exact Seat.State.receive_small (h seat has) took
    · rw [ite_eq_right mine] at k
      rcases k with ⟨e,_⟩ | ⟨_,e | ⟨r,o,bound,e⟩⟩
      · exact h.same e
      · intro _ has; rw [e] at has; cases has
      · intro _ has; rw [e] at has; cases has; exact Seat.bindSeat_small bound
  | clear | report | clock => cases ok; exact h.same rfl
  | showPointer => exact h.same (showPointer_sends ok).2.1
  | control => exact h.same (control_same ok).2
  | enqueue => exact h.same (enqueue_same ok).2
  | flush => exact h.same (flush_same ok).2
  | again now =>
    simp only [act,again,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i seat has
      split at ok <;> try contradiction
      rename_i got
      have e := install_seat ok
      intro next n
      rw [e] at n
      cases n
      exact Seat.State.again_small (h seat has) got
    · cases ok; exact h.same rfl
  | copy payload =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact h.same rfl
    | done u => exact h.same (copy_same got).2
  | read =>
    simp only [act,Functor.map,Except.map] at ok
    split at ok <;> try contradiction
    rename_i a got
    cases ok
    cases a with
    | refused => exact h.same rfl
    | done u => exact h.same (read_same got).2

/-- A history that begins with a seat within the limits keeps every seat within them. -/
theorem run_seat {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t)
    (h : ∀ seat, s.seat = some seat → seat.Small lim) : ∀ seat, t.seat = some seat → seat.Small lim := by
  induction run with
  | refl => exact h
  | step _ _ ok ih => exact act_light ih ok

/-- The orderly close leaves no seat. -/
theorem finish_seat {s t : Session lim} (ok : s.finish = .ok t) : t.seat = none := by
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i left _ _ dropped _ _ shell
  cases ok
  have gone : ∀ {u v : Session lim}, u.leaveSeat = .ok v → v.seat = none := fun {u v} ok => by
    simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (rw [append_ok ok]) | (cases ok; assumption) | (cases ok; exact Option.eq_none_iff_forall_ne_some.mpr (by assumption))
  have pool : ∀ {u v : Session lim}, u.dropPool = .ok v → v.seat = u.seat := fun {u v} ok => by
    simp only [dropPool,destroy,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl) | (rw [append_ok ok])
  have shut : ∀ {u v : Session lim}, u.closeShell = .ok v → v.seat = u.seat := fun {u v} ok => by
    simp only [closeShell,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl) | (rw [append_ok ok])
  exact (shut shell).trans ((pool dropped).trans (gone left))

/-- Along a history what the seat holds stays within the limits. -/
theorem run_small {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t) (fresh : s.seat = none)
    {seat : Seat.State} (has : t.seat = some seat) : seat.Small lim := by
  suffices all : t.Light from all seat has
  clear has
  induction run with
  | refl => intro _ e; rw [fresh] at e; cases e
  | step _ _ ok ih => exact act_light ih ok

/-- Every frame of a history that the seat has to read was accepted by the seat. So a frame that the seat
refuses has no place in one. -/
theorem Run.passed {s t : Session lim} {xs : List (Turn lim)} (run : Run s xs t) {x : Turn lim} (m : x ∈ xs)
    {title app : String} {f : Wire.Frame} {keymap : Option ByteArray} (cause : x.cause = .frame title app f keymap)
    (mine : x.before.isInput f = true) :
    ∃ after, x.before.receive title app f keymap = .ok after ∧ x.before.Passed f keymap after := by
  induction run with
  | refl => cases m
  | step run c ok ih =>
    rcases List.mem_append.mp m with m | m
    · exact ih m
    · cases List.mem_singleton.mp m
      dsimp only at cause
      subst cause
      have k := receive_seat ok
      rw [ite_eq_left mine] at k
      exact ⟨_,ok,k⟩

private theorem external_quiet {s t : Client.State lim} {f : Wire.Frame} {x : Registry.Entry}
    {q : Array ByteArray} (ok : s.receive f = .ok ⟨t,.external x,q⟩) : q = #[] := by
  simp only [Client.State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try (first | contradiction | (cases ok <;> rfl))
  all_goals
    conv at ok => lhs; whnf
    simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
  all_goals try (first | contradiction | (cases ok <;> rfl))
  all_goals
    replace ok : (if _ then _ else _) = Except.ok _ := ok
    split at ok
    · cases ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨_,_,ok⟩ := bind_ok ok
      cases ok

/-- What the seat refuses, the session refuses with the same error. The session has said before which bytes
the frame needs, and has room for them. -/
theorem receive_refused {s : Session lim} {title app : String} {f : Wire.Frame} {keymap : Option ByteArray}
    {p : Presentation.State lim} {seat : Seat.State} {why : Error} (mine : s.isInput f = true)
    (asked : s.keymapSize f = .ok (keymap.map (·.size))) (room : s.display.size ≤ lim.displayReply)
    (shown : s.presentation = some p) (has : s.seat = some seat)
    (bad : seat.receive s.client (fun _ => some p.surface) f keymap s.now = .error why) :
    s.receive title app f keymap = .error why := by
  unfold isInput at mine
  split at mine
  case h_2 => cases mine
  rename_i c x q got
  have member : x.iface ∈ inputs := by simpa using mine
  have same := Client.State.receive_external got rfl
  have quiet := external_quiet got
  dsimp only at same quiet
  subst same quiet
  have free : s.forClipboard f = false := by
    cases ours : s.forClipboard f with
    | false => rfl
    | true => exact absurd member ((clip_foreign ours got).1 x rfl)
  have sent : ({s with client := s.client} : Session lim).append #[] = .ok s := by
    unfold append
    rw [show lim.check .displayReply ((#[] : Array ByteArray).foldl (fun n b => n + b.size) s.display.size) =
      .ok () from (Limits.check_eq_ok_iff ..).mpr room]
    rfl
  simp only [receive,asked,free,got,sent,bind,Except.bind,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h <;>
    simp only [h,external,seatEvent,shown,has,bad,bind,Except.bind]

/-- A frame for the seat asks for no other size of the window. -/
theorem receive_still {s t : Session lim} {title app : String} {f : Wire.Frame} {keymap : Option ByteArray}
    (mine : s.isInput f = true) (ok : s.receive title app f keymap = .ok t) : t.resize = s.resize := by
  unfold isInput at mine
  split at mine
  case h_2 => cases mine
  rename_i c x q got
  have member : x.iface ∈ inputs := by simpa using mine
  have free : s.forClipboard f = false := by
    cases ours : s.forClipboard f with
    | false => rfl
    | true => exact absurd member ((clip_foreign ours got).1 x rfl)
  simp only [receive,got,free,bind,Except.bind,Bool.false_eq_true,ite_false] at ok
  repeat (split at ok <;> try contradiction)
  rename_i u sent
  rw [append_ok sent] at ok
  obtain ⟨p,_,input,_⟩ := external_seat ok
  obtain ⟨seat,o,w,_,_,done,last⟩ := seatEvent_ok (input member)
  have a : w.resize = s.resize := by
    simp only [install,bind,Except.bind] at done
    repeat (split at done <;> try contradiction)
    rw [append_ok done]
  rcases last with rfl | ⟨y,_,last⟩
  · exact a
  · unfold adopt at last
    rw [append_ok last]; exact a

/-- A frame for the seat that needs no descriptor announces no keymap. -/
theorem ancillary_none {s : Session lim} {f : Wire.Frame} (mine : s.isInput f = true)
    (asked : s.ancillary f = .ok none) : s.keymapSize f = .ok none := by
  unfold isInput at mine
  split at mine
  case h_2 => cases mine
  rename_i c x q got
  have member : x.iface ∈ inputs := by simpa using mine
  have free : s.forClipboard f = false := by
    cases ours : s.forClipboard f with
    | false => rfl
    | true => exact absurd member ((clip_foreign ours got).1 x rfl)
  simp only [ancillary,free,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,ite_false] at asked
  split at asked <;> try contradiction
  rename_i n size
  rw [size]
  cases n with
  | none => rfl
  | some => cases asked

/-! ## How much one session keeps (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The pixels that an operation carries, in bytes. -/
def _root_.LeanGtk.Wayland.Operation.pixels : Operation → Nat
  | .write _ _ pixels => pixels.size
  | _ => 0

/-- The operations of this output on shared memory. The others make the pipe of a clipboard read. -/
def changes (s : Session lim) : List Operation := s.operations.toList.filter fun op => (receiveOffset op).isNone

/-- Most operations on shared memory in one output: the end of a drained pool, the end of an old pool, a new
pool, and one write for each row of each damaged area. -/
def mostChanges (lim : Limits) : Nat := 3 + max 1 (Shm.areaCap lim) * lim.side

/-- What a session may keep between two steps. The output has at most `displayReply` bytes, and a frame gives
at most `eventQueue` events. An image that waits fits a buffer, and the remembered damage is short. -/
structure Tight (s : Session lim) : Prop where
  display : s.display.size ≤ lim.displayReply
  events : s.events.length ≤ max 1 lim.eventQueue
  waiting : ∀ q, s.waiting = some q → Fits lim q.image
  private damage : ∀ p, s.pool = some p →
    Shm.Bounded lim p.width p.height s.history.first ∧ Shm.Bounded lim p.width p.height s.history.second

/-- A session within its limits, with at most so many operations on shared memory and bytes of pixels in its
output. -/
structure Within (s : Session lim) (count bytes : Nat) : Prop extends Tight s where
  count : s.changes.length ≤ count
  bytes : (s.changes.map (·.pixels)).sum ≤ bytes

/-- More room does no harm. -/
theorem Within.mono {a b c d : Nat} (h : s.Within a b) (x : a ≤ c) (y : b ≤ d) : s.Within c d :=
  ⟨h.toTight,Nat.le_trans h.count x,Nat.le_trans h.bytes y⟩

/-- A cleared session has no output. -/
theorem Tight.clear (h : s.Tight) : s.clear.Within 0 0 :=
  ⟨⟨Nat.zero_le _,Nat.zero_le _,h.waiting,h.damage⟩,Nat.le_refl _,Nat.le_refl _⟩

private theorem folded (packets : List ByteArray) (b : ByteArray) :
    (packets.foldl (· ++ ·) b).size = packets.foldl (fun n x => n + x.size) b.size := by
  induction packets generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,ByteArray.size_append]

private theorem append_size {packets : Array ByteArray} (ok : s.append packets = .ok t) :
    t.display.size ≤ lim.displayReply := by
  have same := append_ok ok
  simp only [append,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i fits
  rw [same]
  show (packets.foldl (· ++ ·) s.display).size ≤ _
  rw [← Array.foldl_toList,folded,Array.foldl_toList]
  exact (Limits.check_eq_ok_iff ..).mp fits

-- A step that only adds checked bytes and checked events.
private structure Calm (s t : Session lim) : Prop where
  display : s.display.size ≤ lim.displayReply → t.display.size ≤ lim.displayReply
  events : s.events.length ≤ max 1 lim.eventQueue → t.events.length ≤ max 1 lim.eventQueue
  waiting : t.waiting = s.waiting
  pool : t.pool = s.pool
  history : t.history = s.history
  operations : t.operations = s.operations

private theorem Calm.refl (s : Session lim) : Calm s s := ⟨id,id,rfl,rfl,rfl,rfl⟩

private theorem Calm.trans {s t u : Session lim} (a : Calm s t) (b : Calm t u) : Calm s u :=
  ⟨b.display ∘ a.display,b.events ∘ a.events,b.waiting.trans a.waiting,b.pool.trans a.pool,
    b.history.trans a.history,b.operations.trans a.operations⟩

private theorem Calm.sent {u : Session lim} {packets : Array ByteArray} (ok : u.append packets = .ok t)
    (events : u.events = s.events ∨ u.events.length ≤ lim.eventQueue := by exact .inl rfl)
    (waiting : u.waiting = s.waiting := by rfl) (pool : u.pool = s.pool := by rfl)
    (history : u.history = s.history := by rfl) (operations : u.operations = s.operations := by rfl) :
    Calm s t := by
  have size := append_size ok
  rw [append_ok ok] at size ⊢
  refine ⟨fun _ => size,fun h => ?_,waiting,pool,history,operations⟩
  rcases events with e | e
  · show u.events.length ≤ _
    rw [e]; exact h
  · exact Nat.le_trans e (Nat.le_max_right ..)

private theorem Within.calm {n b : Nat} (h : s.Within n b) (c : Calm s t) : t.Within n b :=
  ⟨⟨c.display h.display,c.events h.events,by rw [c.waiting]; exact h.waiting,
    by rw [c.pool,c.history]; exact h.damage⟩,by unfold changes; rw [c.operations]; exact h.count,
    by unfold changes; rw [c.operations]; exact h.bytes⟩

private theorem install_calm {o : Seat.Output lim} (ok : s.install o = .ok t) : Calm s t := by
  simp only [install,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i fits
  repeat (split at ok <;> try contradiction)
  exact .sent ok (.inr ((Limits.check_eq_ok_iff ..).mp fits))

private theorem bindSeat_calm (ok : s.bindSeat = .ok t) : Calm s t := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _) | exact install_calm ok

private theorem bindCursor_calm (ok : s.bindCursor = .ok t) : Calm s t := by
  simp only [bindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  exact .sent ok

private theorem unbindCursor_calm (ok : s.unbindCursor = .ok t) : Calm s t := by
  simp only [unbindCursor,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  exact .sent ok

private theorem swapCursor_calm {g : Registry.Global} (ok : s.swapCursor g = .ok t) : Calm s t := by
  simp only [swapCursor,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    exact (unbindCursor_calm ‹_›).trans (bindCursor_calm ok)
  · cases ok; exact .refl _

private theorem adopt_calm {o : DataDevice.Output lim} (ok : s.adopt o = .ok t) : Calm s t := .sent ok

private theorem bindClipboard_calm (ok : s.bindClipboard = .ok t) : Calm s t := by
  simp only [bindClipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · repeat (split at ok <;> try contradiction)
    exact (adopt_calm ‹_›).trans (adopt_calm ok)
  · cases ok; exact .refl _

private theorem dropClipboard_calm (ok : s.dropClipboard = .ok t) : Calm s t := by
  simp only [dropClipboard,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact adopt_calm ok

private theorem openWindow_calm {title app : String} (ok : s.openWindow title app = .ok t) : Calm s t := by
  simp only [openWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shm
  split at ok <;> try contradiction
  rename_i seat
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i shown
  split at ok <;> try contradiction
  rename_i bound
  have a : Calm s _ := .sent shm
  exact a.trans <| (bindSeat_calm seat).trans <| (Calm.sent shown).trans <| (bindCursor_calm bound).trans
    (bindClipboard_calm ok)

private theorem changes_push (s : Session lim) (op : Operation) (own : (receiveOffset op).isNone = true) :
    (s.operations.push op).toList.filter (fun op => (receiveOffset op).isNone) = s.changes ++ [op] := by
  simp [changes,own]

-- The end of a pool is one operation without pixels.
private theorem destroy_within {p : Shm.Pool lim} {n b : Nat} (h : s.Within n b) (ok : s.destroy p = .ok t) :
    t.Within (n+1) b := by
  simp only [destroy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  have size := append_size ok
  rw [append_ok ok] at size ⊢
  have eq := changes_push s (.dispose p.handle) rfl
  refine ⟨⟨size,h.events,h.waiting,h.damage⟩,?_,?_⟩
  · unfold changes; rw [eq,List.length_append]; exact Nat.succ_le_succ h.count
  · unfold changes; rw [eq,List.map_append,List.sum_append]
    simpa [Operation.pixels] using h.bytes

private theorem release_within {f : Wire.Frame} {n b : Nat} (h : s.Within n b) (ok : s.release f = .ok t) :
    t.Within (n+1) b := by
  have more {u : Session lim} (h : u.Within n b) : u.Within (n+1) b := h.mono (Nat.le_succ _) (Nat.le_refl _)
  have current {p q : Shm.Pool lim} (has : s.pool = some p) (freed : p.release s.client.registry f = .ok q) :
      ({s with pool := some q} : Session lim).Within (n+1) b := by
    refine more ⟨⟨h.display,h.events,h.waiting,?_⟩,h.count,h.bytes⟩
    rintro _ ⟨⟩
    have old := h.damage p has
    rcases Shm.release_ok freed with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact old
  simp only [release,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact more ⟨⟨h.display,h.events,h.waiting,h.damage⟩,h.count,h.bytes⟩)
    | (cases ok; exact current ‹_› ‹_›)
    | exact destroy_within (s := {s with draining := none})
        ⟨⟨h.display,h.events,h.waiting,h.damage⟩,h.count,h.bytes⟩ ok

private theorem external_within {iface : String} {f : Wire.Frame} {keymap : Option ByteArray} {n b : Nat}
    (h : s.Within n b) (ok : s.external iface f keymap = .ok t) : t.Within (n+1) b := by
  have more {u : Session lim} (c : Calm s u) : u.Within (n+1) b :=
    (h.calm c).mono (Nat.le_succ _) (Nat.le_refl _)
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact more ⟨id,id,rfl,rfl,rfl,rfl⟩)
    | exact release_within h ok
    | (obtain ⟨_,_,_,_,_,done,last⟩ := seatEvent_ok ok
       rcases last with rfl | ⟨_,_,last⟩
       · exact more (install_calm done)
       · exact more ((install_calm done).trans (adopt_calm last)))

/-- A frame from the compositor adds at most the end of one pool. -/
theorem receive_within {title app : String} {f : Wire.Frame} {keymap : Option ByteArray} {n b : Nat}
    (h : s.Within n b) (ok : s.receive title app f keymap = .ok t) : t.Within (n+1) b := by
  have more {u : Session lim} (c : Calm s u) : u.Within (n+1) b :=
    (h.calm c).mono (Nat.le_succ _) (Nat.le_refl _)
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    exact more (adopt_calm ok)
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i u sent
  have first : Calm s u := .sent sent
  split at ok
  · exact more (first.trans (openWindow_calm ok))
  · cases ok; exact more ⟨first.display,first.events,first.waiting,first.pool,first.history,first.operations⟩
  · cases ok
    have g := more first
    exact ⟨⟨g.display,Nat.le_max_left ..,g.waiting,g.damage⟩,g.count,g.bytes⟩
  · exact external_within (h.calm first) ok
  · split at ok
    · split at ok <;> try contradiction
      rename_i seat
      split at ok <;> try contradiction
      rename_i cursor
      exact more <| first.trans <| (bindSeat_calm seat).trans <| (bindCursor_calm cursor).trans
        (bindClipboard_calm ok)
    · cases ok; exact more first
  · split at ok
    · split at ok
      · split at ok <;> try contradiction
        rename_i freed
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        rename_i done
        split at ok <;> try contradiction
        rename_i bound
        have c : Calm _ _ := bindSeat_calm bound
        exact more <| first.trans <| (dropClipboard_calm freed).trans <| (install_calm done).trans <|
          Calm.trans ⟨c.display,c.events,c.waiting,c.pool,c.history,c.operations⟩ (bindClipboard_calm ok)
      · exact more (first.trans (swapCursor_calm ok))
    · exact more (first.trans (swapCursor_calm ok))
  · cases ok; exact more first

/-- A window control adds checked bytes only. -/
theorem control_within {action : Client.Control} {n b : Nat} (h : s.Within n b)
    (ok : s.control action = .ok t) : t.Within n b := by
  simp only [control,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  exact h.calm (.sent ok)

/-- So does the shape of the pointer. -/
theorem showPointer_within {n b : Nat} (h : s.Within n b) (ok : s.showPointer = .ok t) : t.Within n b := by
  simp only [showPointer,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h) | exact h.calm (.sent ok)

/-- A repeat adds checked events. -/
theorem again_within {now n b : Nat} (h : s.Within n b) (ok : s.again now = .ok t) : t.Within n b := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h) | exact h.calm (install_calm ok)

/-- A copy adds checked bytes only. -/
theorem copy_within {payload : Clipboard.Payload lim} {n b : Nat} (h : s.Within n b)
    (ok : s.copy payload = .ok (.done t)) : t.Within n b := by
  simp only [copy,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; done) | (cases ok; exact h.calm (adopt_calm ‹_›))

/-- A read adds checked bytes and its pipe, which is no operation on shared memory. -/
theorem read_within {n b : Nat} (h : s.Within n b) (ok : s.read = .ok (.done t)) : t.Within n b := by
  simp only [read,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; done) | skip
  rename_i offset _ _ u adopted
  cases ok
  have g := h.calm (adopt_calm adopted)
  have same : ({u with operations := u.operations.push (.receive offset)} : Session lim).changes = u.changes := by
    simp [changes,receiveOffset]
  exact ⟨⟨g.display,g.events,g.waiting,g.damage⟩,by rw [same]; exact g.count,by rw [same]; exact g.bytes⟩

/-- An image is kept only if a buffer can hold it. -/
theorem enqueue_within {g : Geometry} {image : Surface} {damage : Option IRect} {n b : Nat}
    (h : s.Within n b) (ok : s.enqueue g image damage = .ok t) : t.Within n b := by
  simp only [enqueue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i side
  split at ok <;> cases ok
  rename_i small
  refine ⟨⟨h.display,h.events,?_,h.damage⟩,h.count,h.bytes⟩
  rintro _ ⟨⟩
  have := (Limits.check_eq_ok_iff ..).mp side
  exact ⟨Nat.le_trans (Nat.le_max_left ..) this,Nat.le_trans (Nat.le_max_right ..) this,Nat.not_lt.mp small⟩

/-- What the runtime and the driver only tell changes no size. -/
theorem Within.told {n b : Nat} (h : s.Within n b) (shape : Option PointerShape) (now : Nat) :
    (s.report shape).Within n b ∧ (s.clock now).Within n b :=
  ⟨h.calm ⟨id,id,rfl,rfl,rfl,rfl⟩,h.calm ⟨id,id,rfl,rfl,rfl,rfl⟩⟩

-- A new pool, from a session that has the same work apart from it.
private theorem created_within {u w v : Session lim} {packets : Array ByteArray} {handle : Registry.Handle "wl_shm_pool"}
    {size offset n k : Nat} (hu : u.Within n k) (made : w.append packets = .ok v)
    (events : w.events = u.events) (waiting : w.waiting = u.waiting) (history : w.history = {})
    (operations : w.operations = u.operations.push (.allocate handle size offset)) : v.Within (n+1) k := by
  have size_ := append_size made
  rw [append_ok made] at size_ ⊢
  have eq := changes_push u (.allocate handle size offset) rfl
  rw [← operations] at eq
  refine ⟨⟨size_,?_,?_,?_⟩,?_,?_⟩
  · show w.events.length ≤ _
    rw [events]; exact hu.events
  · show ∀ q, w.waiting = some q → _
    rw [waiting]; exact hu.waiting
  · intro _ _
    show Shm.Bounded _ _ _ w.history.first ∧ Shm.Bounded _ _ _ w.history.second
    rw [history]; exact ⟨nofun,nofun⟩
  · show (w.operations.toList.filter _).length ≤ _
    rw [eq,List.length_append]; exact Nat.succ_le_succ hu.count
  · show ((w.operations.toList.filter _).map _).sum ≤ _
    rw [eq,List.map_append,List.sum_append]
    simpa [Operation.pixels] using hu.bytes

private theorem preparePool_within {b : Shm.Binding} {w h n k : Nat} (ok : s.preparePool b w h = .ok (some t))
    (hs : s.Within n k) : t.Within (n+2) k := by
  have old : s.Within (n+1) k := hs.mono (Nat.le_succ _) (Nat.le_refl _)
  simp only [preparePool,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · split at ok <;> cases ok
      exact hs.mono (Nat.le_add_right ..) (Nat.le_refl _)
    split at ok
    · split at ok
      · cases ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i made
      cases ok
      exact created_within old made rfl rfl rfl rfl
    · split at ok <;> try contradiction
      rename_i gone
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i made
      cases ok
      exact created_within (destroy_within hs gone) made rfl rfl rfl rfl
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i made
    cases ok
    exact created_within old made rfl rfl rfl rfl

/-- Sending the image that waits adds the end of an old pool, a new pool and the writes of one image. -/
theorem flush_within {n b : Nat} (h : s.Within n b) (ok : s.flush = .ok t) :
    t.Within (n+2+max 1 (Shm.areaCap lim)*lim.side) (b+4*(lim.side*lim.side)) := by
  have same : s.Within (n+2+max 1 (Shm.areaCap lim)*lim.side) (b+4*(lim.side*lim.side)) :=
    h.mono (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (Nat.le_add_right ..)
  simp only [flush,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact same) | skip
  rename_i u ready _ pool has _ pub sent
  have hu := preparePool_within ready h
  obtain ⟨r,surface,q,refreshed,poolEq,historyEq,patches⟩ := Presentation.State.refreshQueued_pool sent
  have old := hu.damage pool has
  obtain ⟨_,_,width,height,first,second,bytes,count⟩ := Shm.refresh_bounded old.1 old.2 refreshed
  have size := append_size ok
  rw [append_ok ok] at size ⊢
  have eq : (u.operations ++ (pub.patches.map fun x => Operation.write pub.upload.pool x.offset x.bytes)).toList.filter
      (fun op => (receiveOffset op).isNone) =
      u.changes ++ pub.patches.map fun x => Operation.write pub.upload.pool x.offset x.bytes := by
    rw [Array.toList_appendList,List.filter_append]
    congr 1
    exact List.filter_eq_self.mpr fun op m => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  have wide := pool.bounded.1
  have high := pool.bounded.2.1
  refine ⟨⟨size,hu.events,nofun,?_⟩,?_,?_⟩
  · rintro _ ⟨⟩
    dsimp only
    rw [poolEq,historyEq,width,height]; exact ⟨first,second⟩
  · unfold changes
    rw [eq,List.length_append,List.length_map,patches]
    exact Nat.add_le_add hu.count (Nat.le_trans count (Nat.mul_le_mul_left _ high))
  · unfold changes
    rw [eq,List.map_append,List.sum_append,List.map_map,patches]
    refine Nat.add_le_add hu.bytes (Nat.le_trans bytes ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul wide high)

private theorem closeShell_calm (ok : s.closeShell = .ok t) : Calm s t := by
  simp only [closeShell,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _) | exact .sent ok

private theorem leaveSeat_calm (ok : s.leaveSeat = .ok t) : Calm s t := by
  simp only [leaveSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _) | exact .sent ok

/-- The orderly close adds at most the end of one pool. -/
theorem finish_within {n b : Nat} (h : s.Within n b) (ok : s.finish = .ok t) : t.Within (n+1) b := by
  have pool {u v : Session lim} (h : u.Within n b) (ok : u.dropPool = .ok v) : v.Within (n+1) b := by
    simp only [dropPool,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact h.mono (Nat.le_succ _) (Nat.le_refl _))
      | exact destroy_within h ok
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i unbound _ _ freed _ _ left _ _ dropped _ _ shell
  cases ok
  have c : Calm _ _ := leaveSeat_calm left
  have g := h.calm <| (unbindCursor_calm unbound).trans <| (dropClipboard_calm freed).trans
    ⟨c.display,c.events,c.waiting,c.pool,c.history,c.operations⟩
  have g := (pool g dropped).calm (closeShell_calm shell)
  exact ⟨⟨g.display,g.events,nofun,g.damage⟩,g.count,g.bytes⟩

/-- A new connection is within its limits, and its first output has no work on shared memory. -/
theorem start_within {e : Wire.Endian} {w h : Nat} (ok : start lim e w h = .ok s) : s.Within 0 0 := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  have size := append_size ok
  rw [append_ok ok] at size ⊢
  exact ⟨⟨size,Nat.zero_le _,nofun,nofun⟩,Nat.le_refl _,Nat.le_refl _⟩

/-! ## A buffer that is never released -/

/-- No buffer is free for an image of the size that waits: both buffers of the pool are in use, or the pool has
another size, is in use, and an older pool still waits for a buffer. -/
def Starved (s : Session lim) : Prop :=
  ∃ q p, s.waiting = some q ∧ s.pool = some p ∧
    if p.width = q.image.w ∧ p.height = q.image.h then p.first.busy = true ∧ p.second.busy = true
    else (p.first.busy = true ∨ p.second.busy = true) ∧ s.draining.isSome = true

/-- Without a free buffer nothing is sent, and no memory is asked for. The image waits. -/
theorem flush_starved (h : s.Starved) : s.flush = .ok s := by
  obtain ⟨q,p,waits,pool,none_⟩ := h
  have hold (b : Shm.Binding) : s.preparePool b q.image.w q.image.h = .ok none := by
    unfold preparePool
    simp only [pool,bind,Except.bind,pure,Except.pure]
    split at none_
    · rename_i same
      simp [same.1,same.2,none_]
    · rename_i other
      have ne : (p.width == q.image.w && p.height == q.image.h) = false := by
        rw [← Bool.not_eq_true]; simpa using other
      have used : busy p = true := by simpa [busy] using none_.1
      simp [ne,used,none_.2]
  unfold flush
  simp only [waits,hold,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first | rfl | contradiction | simp_all

/-- A newer image of the same size takes the place of the one that waits, and still no buffer is free. -/
theorem enqueue_starved {g : Geometry} {image : Surface} {damage : Option IRect} (h : s.Starved)
    (ok : s.enqueue g image damage = .ok t)
    (same : ∀ q, s.waiting = some q → image.w = q.image.w ∧ image.h = q.image.h) :
    t.Starved ∧ t.display = s.display ∧ t.changes = s.changes ∧ t.waiting.map (·.image) = some image := by
  obtain ⟨q,p,waits,pool,none_⟩ := h
  have size := same q waits
  simp only [enqueue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  refine ⟨⟨_,p,rfl,pool,?_⟩,rfl,rfl,rfl⟩
  dsimp only
  rw [size.1,size.2]
  exact none_

end Session
end LeanGtk.Wayland
