import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.Shm
import LeanGtk.Core.Scale

/-! # Wayland toplevel presentation (Plan.md §3.4, §4.10 B-4, B-5, B-8, B-9)

Core wayland.xml, stable viewporter.xml and fractional-scale-v1.xml.
Each window owns one presentation state. Install the successor registry
in the client and enqueue each packet batch as a unit. Frame callbacks
throttle redraws independently of buffer releases and of the app clock.
`State.submit` copies whole frames and is the reference for `State.refresh`,
which writes and reports only damaged areas (§8.4 "present", R-4, R-10).
-/

namespace LeanGtk.Wayland.Presentation
open Wire
open Registry (Handle)

variable {lim : Limits}

private def bad := Error.protocol "Wayland presentation"

private def checked (lim : Limits) (packets : Array ByteArray) : Result (Array ByteArray) := do
  lim.check .eventQueue packets.size
  lim.check .displayReply (packets.foldl (fun n b => n + b.size) 0)
  return packets

/-- These two extensions are used together. The surface's buffer scale
stays at its default of one. Only the viewport changes the destination. -/
structure Extensions where
  viewport : Handle "wp_viewport"
  fractional : Handle "wp_fractional_scale_v1"

/-- At most one outstanding frame callback per surface. Preferred scale
is expressed in 120ths, including before the first preference arrives. -/
structure State (lim : Limits) where
  private mk ::
  surface : Handle "wl_surface"
  extensions : Option Extensions
  preferred : UInt32 := 120
  pending : Option (Handle "wl_callback") := none

/-- Once per new surface, after initial global discovery. Absent either
extension, use core 1× rendering. Both managers may be destroyed immediately
after their factory requests. Their child objects have independent lifetimes. -/
def start (r : Registry.State lim) (surface : Handle "wl_surface") :
    Result (Registry.State lim × State lim × Array ByteArray) := do
  if (r.resolve surface).isNone then throw (bad "stale surface")
  let basic : State lim := {surface,extensions := none}
  let some v := r.find? "wp_viewporter" | return (r,basic,#[])
  let some f := r.find? "wp_fractional_scale_manager_v1" | return (r,basic,#[])
  let (r,vm,a) ← r.bindGlobal v "wp_viewporter" 1 1
  let (r,fm,b) ← r.bindGlobal f "wp_fractional_scale_manager_v1" 1 1
  let (r,vp) ← r.child vm "wp_viewport" 1
  let (r,fs) ← r.child fm "wp_fractional_scale_v1" 1
  let create := fun manager id => Arguments.encode lim r.endian
    ⟨manager,1,[.newId,.object false]⟩ [.newId id,.object surface.id]
  let destroy := fun id => Arguments.encode lim r.endian ⟨id,0,[]⟩ []
  let packets ← checked lim #[a,b,← create vm.id vp.id,← create fm.id fs.id,
    ← destroy vm.id,← destroy fm.id]
  let r ← r.retire vm
  return (← r.retire fm,{basic with extensions := some ⟨vp,fs⟩},packets)

/-- Round the nonnegative extent to the nearest pixel, halves up.
Widen the product before adding the half-pixel bias. -/
def pixels (logical : Nat) (preferred : UInt32) := (logical * preferred.toNat + 60) / 120

/-- Rounding is within half a pixel, with an exact tie going upwards. -/
theorem pixels_nearest (logical : Nat) (preferred : UInt32) :
    120 * pixels logical preferred ≤ logical * preferred.toNat + 60 ∧
    logical * preferred.toNat < 120 * pixels logical preferred + 60 := by
  unfold pixels
  omega

/-- Accepted extents meet the configured device limit and fit both
slots of the signed-length shared memory pool. -/
structure Extent (lim : Limits) where
  scale : Scale
  width : Nat
  height : Nat
  bounded : 0 < width ∧ width ≤ lim.side ∧ 0 < height ∧ height ≤ lim.side ∧
    2 * (4 * width * height) ≤ 0x7fffffff

private def fits (lim : Limits) (scale : Scale) (width height : Nat) : Option (Extent lim) :=
  if ok : 0 < width ∧ width ≤ lim.side ∧ 0 < height ∧ height ≤ lim.side ∧
      2 * (4 * width * height) ≤ 0x7fffffff then some ⟨scale,width,height,ok⟩ else none

/-- The caller chooses positive logical dimensions for any unspecified
xdg configure axes. Try the preferred scale, falling back to 1× on rounded
zero, excessive sides or oversized pools. If neither fits, reject before
allocation. Never clip a buffer to a different aspect ratio. -/
def State.measure (s : State lim) (w h : Nat) : Result (Extent lim) := do
  lim.check .side w
  lim.check .side h
  if w == 0 || h == 0 || max w h > 0x7fffffff then throw (bad "invalid logical size")
  if s.extensions.isSome then
    let some scale := Scale.ofRat? ((s.preferred.toNat : Rat) / 120)
      | throw (bad "zero preferred scale")
    if let some size := fits lim scale (pixels w s.preferred) (pixels h s.preferred) then
      return size
  let some size := fits lim .one w h | throw (bad "double buffer too large at 1×")
  return size

/-- The callback timestamp is a wrapping compositor hint only. A scale
change can arrive while blocked and applies to the next submission. -/
inductive Notice where
  | ready (time : UInt32)
  | preferred (numerator : UInt32)
  deriving DecidableEq

/-- Dispatch a live external frame for this surface. Reject stale senders,
malformed messages and zero preferences. A done event destroys the callback
and leaves a tombstone until wl_display.delete_id. -/
def State.receive (s : State lim) (r : Registry.State lim) (f : Frame) :
    Result (Registry.State lim × State lim × Notice) := do
  if (r.resolve s.surface).isNone then throw (bad "stale surface")
  if let some h := s.pending then
    if f.objectId == h.id then
      if (r.resolve h).isNone then throw (bad "stale callback")
      let [.uint time] ← Arguments.unpack lim r.endian ⟨h.id,0,[.uint]⟩ f
        | throw (bad "invalid callback")
      return (← r.retire h,{s with pending := none},.ready time)
  let some x := s.extensions | throw (bad "unexpected sender")
  if (r.resolve x.fractional).isNone then throw (bad "stale fractional scale")
  let [.uint n] ← Arguments.unpack lim r.endian ⟨x.fractional.id,0,[.uint]⟩ f
    | throw (bad "invalid scale event")
  if n == 0 then throw (bad "zero preferred scale")
  return (r,{s with preferred := n},.preferred n)

/-- Write upload.bytes to its mapping at upload.offset first. Send only
requests, which already include attach, damage and commit in wire order. -/
structure Publication (lim : Limits) where
  registry : Registry.State lim
  state : State lim
  pool : Shm.Pool lim
  upload : Shm.Upload
  requests : Array ByteArray

-- Requests and objects that do not depend on how the pixels are written.
private structure Lead (lim : Limits) where
  registry : Registry.State lim
  callback : Handle "wl_callback"
  version : UInt32
  requests : Array ByteArray
  frame : ByteArray

private def State.lead (s : State lim) (c : Client.State lim) (w h : Nat) (image : Surface) :
    Result (Lead lim) := do
  if s.pending.isSome then throw (bad "waiting for frame callback")
  if (c.presentable s.surface).isNone then throw (bad "unconfigured surface")
  let size ← s.measure w h
  if image.w != size.width || image.h != size.height then throw (bad "wrong device extent")
  let r := c.registry
  let some entry := r.resolve s.surface | throw (bad "stale surface")
  let send := Arguments.encode lim r.endian
  let mut requests := #[]
  if let some x := s.extensions then
    if (r.resolve x.viewport).isNone || (r.resolve x.fractional).isNone then
      throw (bad "stale scale extension")
    requests := requests.push (← send ⟨x.viewport.id,2,[.int,.int]⟩
      [.int w.toUInt32.toInt32,.int h.toUInt32.toInt32])
  let (r,callback) ← r.child s.surface "wl_callback" 1
  let frame ← send ⟨s.surface.id,3,[.newId]⟩ [.newId callback.id]
  return ⟨r,callback,entry.version,requests,frame⟩

-- Before version 4, damage the whole surface in logical coordinates.
private def State.batch (s : State lim) (l : Lead lim) (w h : Nat) (u : Shm.Upload) :
    Result (ByteArray × Array ByteArray) := do
  let damage ← if l.version ≥ 4 then pure u.damage else
    Arguments.encode lim l.registry.endian ⟨s.surface.id,2,[.int,.int,.int,.int]⟩
      [.int 0,.int 0,.int w.toUInt32.toInt32,.int h.toUInt32.toInt32]
  return (damage,← checked lim (l.requests ++ #[u.attach,damage,l.frame,u.commit]))

/-- Publish only configured windows with a matching, free buffer and no
outstanding callback. Damage on pre-v4 surfaces uses logical coordinates. -/
def State.submit (s : State lim) (c : Client.State lim) (pool : Shm.Pool lim)
    (w h : Nat) (image : Surface) : Result (Publication lim) := do
  let l ← s.lead c w h image
  let (next,upload) ← pool.submit l.registry s.surface image
  let (damage,batch) ← s.batch l w h upload
  return ⟨l.registry,{s with pending := some l.callback},next,{upload with damage},batch⟩

/-- A queued publication uses the preference at render time and the
current callback, registry and pool. Restore the latest preference on the
successor so an older frame cannot undo a later monitor change. -/
def State.submitQueued (s : State lim) (c : Client.State lim) (p : Shm.Pool lim)
    (preferred : UInt32) (w h : Nat) (image : Surface) : Result (Publication lim) := do
  let staged := {s with preferred}
  let pub ← staged.submit c p w h image
  return {pub with state := {pub.state with preferred := s.preferred}}

/-- A pending frame always prevents a second submission, even after a
buffer release or a preferred scale change. -/
theorem State.blocked (s : State lim) (c : Client.State lim) (p : Shm.Pool lim)
    (w h : Nat) (image : Surface) (waiting : s.pending.isSome = true) :
    ∃ err, s.submit c p w h image = .error err := by
  unfold submit lead
  rw [waiting]
  exact ⟨_,rfl⟩

/-- A partial publication. Apply all patches to the pool's mapping before
sending the requests. The upload carries no pixels of its own. -/
structure Refreshed (lim : Limits) where
  registry : Registry.State lim
  state : State lim
  pool : Shm.Pool lim
  history : Shm.History
  upload : Shm.Upload
  patches : List Shm.Patch
  requests : Array ByteArray

/-- Publish like `submit`, but write only what the reserved buffer lacks and
report only the given damage, in buffer coordinates, relative to the last
frame published from this pool. Surfaces before version 4 are damaged whole. -/
def State.refresh (s : State lim) (c : Client.State lim) (pool : Shm.Pool lim)
    (history : Shm.History) (w h : Nat) (image : Surface) (damage : IRect) :
    Result (Refreshed lim) := do
  let l ← s.lead c w h image
  let q ← pool.refresh history l.registry s.surface image damage
  let (damage,batch) ← s.batch l w h q.upload
  return ⟨l.registry,{s with pending := some l.callback},q.pool,q.history,
    {q.upload with damage},q.patches,batch⟩

/-- The partial counterpart of `submitQueued`. -/
def State.refreshQueued (s : State lim) (c : Client.State lim) (p : Shm.Pool lim)
    (history : Shm.History) (preferred : UInt32) (w h : Nat) (image : Surface)
    (damage : IRect) : Result (Refreshed lim) := do
  let staged := {s with preferred}
  let pub ← staged.refresh c p history w h image damage
  return {pub with state := {pub.state with preferred := s.preferred}}

/-- After a publication the surface waits for the compositor again. -/
theorem State.refreshQueued_waits {s : State lim} {c : Client.State lim} {p : Shm.Pool lim}
    {history : Shm.History} {preferred : UInt32} {w h : Nat} {image : Surface} {damage : IRect}
    {pub : Refreshed lim}
    (ok : s.refreshQueued c p history preferred w h image damage = .ok pub) :
    pub.state.pending.isSome = true := by
  simp only [refreshQueued,refresh,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rename_i sent
  repeat (split at sent <;> try contradiction)
  cases sent
  rfl

/-- A publication makes one object, the callback of its frame. -/
theorem State.refreshQueued_registry {s : State lim} {c : Client.State lim} {p : Shm.Pool lim}
    {history : Shm.History} {preferred : UInt32} {w h : Nat} {image : Surface} {damage : IRect}
    {pub : Refreshed lim}
    (ok : s.refreshQueued c p history preferred w h image damage = .ok pub) :
    ∃ callback, c.registry.child s.surface "wl_callback" 1 = .ok (pub.registry,callback) := by
  simp only [refreshQueued,refresh,lead,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rename_i sent
  repeat (split at sent <;> try contradiction)
  rename_i led _ _ _ _ _ _
  cases sent
  repeat' split at led
  all_goals first | contradiction | (cases led; exact ⟨_,‹_›⟩)

/-- The pool, its history and the writes of a publication are those of `Pool.refresh`. -/
theorem State.refreshQueued_pool {s : State lim} {c : Client.State lim} {p : Shm.Pool lim}
    {history : Shm.History} {preferred : UInt32} {w h : Nat} {image : Surface} {damage : IRect}
    {pub : Refreshed lim}
    (ok : s.refreshQueued c p history preferred w h image damage = .ok pub) :
    ∃ r surface q, p.refresh history r surface image damage = .ok q ∧
      pub.pool = q.pool ∧ pub.history = q.history ∧ pub.patches = q.patches := by
  simp only [refreshQueued,refresh,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rename_i sent
  repeat (split at sent <;> try contradiction)
  rename_i made _ _ _
  cases sent
  exact ⟨_,_,_,made,rfl,rfl,rfl⟩

/-- Both ways to publish have the same outcome, successor states and mapping.
The request batches differ at most in one damage request of equal length,
which names the area `sent` in buffer coordinates. -/
def Agrees (e : Endian) (surface : Handle "wl_surface") (mem : ByteArray) (sent : Shm.Area) :
    Result (Publication lim) → Result (Refreshed lim) → Prop
  | .error a,.error b => a = b
  | .ok a,.ok b => b.registry = a.registry ∧ b.state = a.state ∧ b.pool = a.pool ∧
      b.upload = {a.upload with bytes := .empty,damage := b.upload.damage} ∧
      (∃ lead frame,
        a.requests = lead ++ #[a.upload.attach,a.upload.damage,frame,a.upload.commit] ∧
        b.requests = lead ++ #[a.upload.attach,b.upload.damage,frame,a.upload.commit]) ∧
      b.upload.damage.size = a.upload.damage.size ∧
      (b.upload.damage = a.upload.damage ∨ ∃ opcode, Arguments.encode lim e
        ⟨surface.id,opcode,[.int,.int,.int,.int]⟩ [.int sent.x0.toUInt32.toInt32,
          .int sent.y0.toUInt32.toInt32,.int (sent.x1-sent.x0).toUInt32.toInt32,
          .int (sent.y1-sent.y0).toUInt32.toInt32] = .ok b.upload.damage) ∧
      Shm.written mem b.patches = Shm.written mem [⟨a.upload.offset,a.upload.bytes⟩]
  | _,_ => False

private theorem checked_same (l : Array ByteArray) (a d d' f c : ByteArray) (h : d'.size = d.size) :
    checked lim (l ++ #[a,d',f,c]) =
      (checked lim (l ++ #[a,d,f,c])).map fun _ => l ++ #[a,d',f,c] := by
  have total : (l ++ #[a,d',f,c]).foldl (fun n b => n + b.size) 0 =
      (l ++ #[a,d,f,c]).foldl (fun n b => n + b.size) 0 := by
    simp [h]
  have count : (l ++ #[a,d',f,c]).size = (l ++ #[a,d,f,c]).size := by simp
  unfold checked
  rw [total,count]
  simp only [bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · split <;> rfl

private theorem checked_ok {a b : Array ByteArray} (ok : checked lim a = .ok b) : b = a := by
  simp only [checked,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rfl

private theorem lead_endian {s : State lim} {c : Client.State lim} {w h : Nat} {image : Surface}
    {l : Lead lim} (ok : s.lead c w h image = .ok l) : l.registry.endian = c.registry.endian := by
  have child : ∀ {r t : Registry.State lim} {h : Handle "wl_callback"},
      r.child s.surface "wl_callback" 1 = .ok (t,h) → t.endian = r.endian := by
    intro r t h ok
    simp only [Registry.State.child,Registry.State.allocate,bind,Except.bind,pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    rfl
  simp only [State.lead,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | cases ok
      exact child (by assumption)

/-- P-1. Partial publication refines the full copy whenever the history is
true of the mapping and the damage covers every changed pixel. -/
theorem State.refresh_agrees (s : State lim) (c : Client.State lim) {pool : Shm.Pool lim}
    {history : Shm.History} {mem : ByteArray} {shown : Option Surface} (w h : Nat)
    {image : Surface} {damage : IRect} (coh : Shm.Coherent pool history mem shown)
    (cov : Shm.Covers shown image damage) :
    Agrees c.registry.endian s.surface mem (history.sent pool damage) (s.submit c pool w h image)
      (s.refresh c pool history w h image damage) := by
  unfold submit refresh
  cases started : s.lead c w h image with
  | error => rfl
  | ok l =>
    rw [← lead_endian started]
    have base := Shm.refresh_agrees coh cov l.registry s.surface
    simp only [bind,Except.bind]
    cases x : pool.submit l.registry s.surface image with
    | error a =>
      cases y : pool.refresh history l.registry s.surface image damage with
      | error b => rw [x,y] at base; exact base
      | ok => rw [x,y] at base; exact base.elim
    | ok v =>
      obtain ⟨next,u⟩ := v
      cases y : pool.refresh history l.registry s.surface image damage with
      | error b => rw [x,y] at base; exact base.elim
      | ok q =>
        rw [x,y] at base
        obtain ⟨hp,hu,size,names,same⟩ := base
        have ha : q.upload.attach = u.attach := by rw [hu]
        have hc : q.upload.commit = u.commit := by rw [hu]
        have merged : ∀ d, ({q.upload with attach := u.attach,damage := d,commit := u.commit} :
            Shm.Upload) = {u with bytes := .empty,damage := d} := by
          intro d; rw [hu]
        simp only [batch,bind,Except.bind,pure,Except.pure,ha,hc]
        by_cases v4 : l.version ≥ 4
        · simp only [v4,↓reduceIte,checked_same l.requests u.attach u.damage q.upload.damage
            l.frame u.commit size]
          cases k : checked lim (l.requests ++ #[u.attach,u.damage,l.frame,u.commit]) with
          | error => rfl
          | ok b =>
            cases checked_ok k
            exact ⟨rfl,rfl,hp,merged _,⟨_,_,rfl,rfl⟩,size,names,same⟩
        · simp only [v4,↓reduceIte]
          cases Arguments.encode lim l.registry.endian ⟨s.surface.id,2,[.int,.int,.int,.int]⟩
              [.int 0,.int 0,.int w.toUInt32.toInt32,.int h.toUInt32.toInt32] with
          | error => rfl
          | ok d =>
            cases k : checked lim (l.requests ++ #[u.attach,d,l.frame,u.commit]) with
            | error => simp only [k]; rfl
            | ok b =>
              cases checked_ok k
              simp only [k]
              exact ⟨rfl,rfl,hp,merged _,⟨_,_,rfl,rfl⟩,rfl,.inl rfl,same⟩

/-- Before closing the window, retire its callback locally. wl_callback
has no destructor request. Client.receive will ignore late tombstone events.
Destroy the two extensions before destroying the underlying surface. -/
def State.finish (s : State lim) (r : Registry.State lim) :
    Result (Registry.State lim × Array ByteArray) := do
  if (r.resolve s.surface).isNone then throw (bad "stale surface")
  let r ← match s.pending with
    | some h => r.retire h
    | none => pure r
  let some x := s.extensions | return (r,#[])
  let a ← Arguments.encode lim r.endian ⟨x.fractional.id,0,[]⟩ []
  let b ← Arguments.encode lim r.endian ⟨x.viewport.id,0,[]⟩ []
  let r ← r.retire x.fractional
  return (← r.retire x.viewport,← checked lim #[a,b])

end LeanGtk.Wayland.Presentation
