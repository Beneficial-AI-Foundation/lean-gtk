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
  /-- The shape of the pointer over the window. -/
  cursor : Cursor.State := {}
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

/-- Keep the shape that the runtime reported. Nothing is sent yet. -/
def report (s : Session lim) (shape : Option PointerShape) : Session lim :=
  {s with cursor := s.cursor.report shape}

/-- Send the shape of the pointer if the compositor does not have it yet. -/
def showPointer (s : Session lim) : Result (Session lim) :=
  match s.cursor.next with
  | none => .ok s
  | some r => do
    append {s with cursor := s.cursor.sent r} #[← r.encode lim s.client.registry.endian]

private def openWindow (s : Session lim) (title appId : String) : Result (Session lim) := do
  let (r,b,packet) ← Shm.bindShm s.client.registry
  let s ← append {s with client.registry := r,shm := some b} #[packet]
  let s ← s.bindSeat
  let (client,w,packets) ← s.client.openWindow title appId
  let (r,p,extensions) ← Presentation.start client.registry w.surface
  let s ← append {s with client := {client with registry := r},presentation := some p}
    (packets ++ extensions)
  s.bindCursor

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
  | .core (.announced _) => 
    if s.presentation.isSome then (← s.bindSeat).bindCursor else pure s
  | .core (.removed g) =>
    if s.cursor.manager.any (·.global == g) then return ← (← s.unbindCursor).bindCursor
    let some seat := s.seat | return s
    if seat.global != g then return s
    let s ← s.install (← seat.release s.client)
    bindSeat {s with seat := none,cursor := s.cursor.follow .leave}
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
The objects of the pointer shapes go first, before the pointer. -/
def finish (s : Session lim) : Result (Session lim) := do
  let s ← s.unbindCursor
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
  have a := append_same shm
  have b := append_same shown
  exact .trans (.same a.1 a.2.1) <| .trans ((bindSeat_path seat).mono (fun _ => id) nofun) <|
    .trans (.same b.1 b.2.1) (bindCursor_path ok)

private theorem release_same {s t : Session lim} {f : Wire.Frame} (ok : s.release f = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  simp only [release,destroy,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl⟩)
    | (have a := append_same ok; exact ⟨a.1,a.2.1⟩)

private theorem seat_path {s t : Session lim} {seat : Seat.State} {lookup : Seat.Lookup}
    {f : Wire.Frame} {keymap : Option ByteArray} {o : Seat.Output lim} (has : s.seat = some seat)
    (got : seat.receive s.client lookup f keymap = .ok o) (ok : s.install o = .ok t) :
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

private theorem external_path {s t : Session lim} {iface : String} {f : Wire.Frame}
    {keymap : Option ByteArray} (ok : s.external iface f keymap = .ok t) :
    Path s t (s.Entered f) never := by
  simp only [external,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    first
      | (have a := release_same ok; exact .same a.1 a.2)
      | (split at ok <;> try contradiction
         first
           | (cases ok; exact .same rfl rfl)
           | (split at ok <;> try contradiction
              first
                | (cases ok; exact .same rfl rfl)
                | exact seat_path ‹s.seat = some _› ‹_› ok))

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
      exact ((bindSeat_path seat).mono (fun _ => id) nofun).trans (bindCursor_path ok)
    · cases ok; exact .same rfl rfl
  · split at ok
    · split at ok <;> try contradiction
      rename_i gone
      exact ((unbindCursor_path gone).1.mono (fun _ => id) nofun).trans (bindCursor_path ok)
    · split at ok
      · rename_i seat has
        split at ok
        · cases ok; exact .same rfl rfl
        · split at ok <;> try contradiction
          rename_i left
          split at ok <;> try contradiction
          rename_i done
          exact ((release_path has left done).mono (fun _ => id) nofun).trans <|
            (leave_path _).trans ((bindSeat_path ok).mono (fun _ => id) nofun)
      · cases ok; exact .same rfl rfl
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
  suffices h : t.cursor = u.cursor.follow .leave ∧ t.seat = none by
    refine ⟨path.trans ((leave_path u).trans (.same h.1 h.2)),?_,?_,?_⟩ <;> rw [h.1]
    · exact m
    · exact d
    · rfl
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

end Session
end LeanGtk.Wayland
