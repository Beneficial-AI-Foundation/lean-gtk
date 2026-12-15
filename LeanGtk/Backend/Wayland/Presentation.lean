import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.Shm
import LeanGtk.Core.Scale

/-! # Wayland toplevel presentation (Plan.md §3.4, §4.10 B-4, B-5, B-8, B-9)

Core wayland.xml, stable viewporter.xml and fractional-scale-v1.xml.
Each window owns one presentation state. Install the successor registry
in the client and enqueue each packet batch as a unit. Frame callbacks
throttle redraws independently of buffer releases and of the app clock.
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

/-- Publish only configured windows with a matching, free buffer and no
outstanding callback. Damage on pre-v4 surfaces uses logical coordinates. -/
def State.submit (s : State lim) (c : Client.State lim) (pool : Shm.Pool lim)
    (w h : Nat) (image : Surface) : Result (Publication lim) := do
  if s.pending.isSome then throw (bad "waiting for frame callback")
  if (c.presentable s.surface).isNone then throw (bad "unconfigured surface")
  let size ← s.measure w h
  if image.w != size.width || image.h != size.height then throw (bad "wrong device extent")
  let r := c.registry
  let some entry := r.resolve s.surface | throw (bad "stale surface")
  let send := Arguments.encode lim r.endian
  let width := Arg.int w.toUInt32.toInt32
  let height := Arg.int h.toUInt32.toInt32
  let mut requests := #[]
  if let some x := s.extensions then
    if (r.resolve x.viewport).isNone || (r.resolve x.fractional).isNone then
      throw (bad "stale scale extension")
    requests := requests.push (← send ⟨x.viewport.id,2,[.int,.int]⟩ [width,height])
  let (r,callback) ← r.child s.surface "wl_callback" 1
  let frame ← send ⟨s.surface.id,3,[.newId]⟩ [.newId callback.id]
  let (next,upload) ← pool.submit r s.surface image
  let damage ← if entry.version ≥ 4 then pure upload.damage else
    send ⟨s.surface.id,2,[.int,.int,.int,.int]⟩ [.int 0,.int 0,width,height]
  let batch ← checked lim (requests ++ #[upload.attach,damage,frame,upload.commit])
  return ⟨r,{s with pending := some callback},next,{upload with damage},batch⟩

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
  unfold submit
  rw [waiting]
  exact ⟨_,rfl⟩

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
