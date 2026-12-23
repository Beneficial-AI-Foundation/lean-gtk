import LeanGtk.Backend.Wayland.Backend

/-! # Wayland buffer reuse with damage (Plan.md §4.10 B-8, §8.4 "present", R-4, R-10)

The model follows one connection through any history of frames, releases and
pool replacements. It keeps the bytes of the current mapping and, for each of
the two buffers, the image last committed with it. The compositor may read a
buffer from its commit until its release. Registries are arbitrary at every
event, so no assumption is made about the peer's messages. Replacement stands
for a change of pixel size or format. A scale change that keeps the pixel
size is a frame with full damage. No event names a retired mapping.
-/

namespace LeanGtk.Spec
namespace WaylandPool
open Wayland Wayland.Shm

variable {lim : Limits}

/-- The pool, its history, the current mapping and the committed images. -/
structure World (lim : Limits) where
  pool : Pool lim
  history : History := {}
  memory : ByteArray
  /-- The last frame committed to the surface, also from an earlier pool. -/
  shown : Option Surface := none
  /-- The image last committed with the first buffer. -/
  first : Option Surface := none
  /-- The image last committed with the second buffer. -/
  second : Option Surface := none

/-- One attempt to present, one wire event for a buffer, or a new pool whose
mapping has arbitrary contents. -/
inductive PoolEvent (lim : Limits) where
  | present (r : Registry.State lim) (surface : Registry.Handle "wl_surface")
      (image : Surface) (damage : IRect)
  | release (r : Registry.State lim) (event : Wire.Frame)
  | replace (pool : Pool lim) (contents : ByteArray)

/-- A new pool. Its mapping has exactly the pool's size. -/
def World.fresh (p : Pool lim) (contents : ByteArray) (shown : Option Surface := none) :
    World lim :=
  {pool := p,memory := Buf.build p.size (Buf.rd contents),shown}

/-- Rejected frames and releases change nothing. -/
def World.step (w : World lim) : PoolEvent lim → World lim
  | .present r surface image damage =>
    match w.pool.refresh w.history r surface image damage with
    | .error _ => w
    | .ok q =>
      let next := {w with
        pool := q.pool,history := q.history,memory := written w.memory q.patches
        shown := some image}
      if w.pool.first.busy then {next with second := some image}
      else {next with first := some image}
  | .release r event =>
    match w.pool.release r event with
    | .error _ => w
    | .ok pool => {w with pool}
  | .replace p contents => .fresh p contents w.shown

/-- Every presented frame comes with damage that covers what changed since
the last committed frame. See `wayland_pool_runtime`. -/
def Honest (w : World lim) : List (PoolEvent lim) → Prop
  | [] => True
  | e::es => (∀ r surface image damage, e = .present r surface image damage →
      Covers w.shown image damage) ∧ Honest (w.step e) es

/-- States after an honest history that starts with a new pool. -/
def Reachable (w : World lim) : Prop :=
  ∃ p contents es, Honest (.fresh p contents) es ∧ w = es.foldl World.step (.fresh p contents)

/-- Bytes of one buffer. -/
def World.slot (w : World lim) (second : Bool) : ByteArray :=
  let n := 4 * w.pool.width * w.pool.height
  if second then w.memory.extract n (n+n) else w.memory.extract 0 n

end WaylandPool

open Wayland Wayland.Shm WaylandPool

/-- PRIMARY SPEC
After any history of frames, resizes and releases (late, reordered, repeated
or forged), each buffer of the current pool holds exactly the server bytes
of the whole image last committed with it, although only damaged areas were
written (B-8, R-10). -/
def wayland_pool_contents : Prop :=
  ∀ (lim : Limits) (w : World lim), Reachable w →
    (∀ s, w.first = some s → w.slot false = PixelFormat.bgra.toServerRow s.bytes) ∧
    (∀ s, w.second = some s → w.slot true = PixelFormat.bgra.toServerRow s.bytes) ∧
    (∀ r surface image damage q, Covers w.shown image damage →
      w.pool.refresh w.history r surface image damage = .ok q →
      (w.step (.present r surface image damage)).slot w.pool.first.busy =
        PixelFormat.bgra.toServerRow image.bytes)

/-- PRIMARY SPEC
A buffer that the compositor has not released is never written. No frame is
accepted while both are busy. An accepted release frees one busy buffer and
nothing else (B-9). -/
def wayland_pool_busy : Prop :=
  ∀ (lim : Limits) (w : World lim), Reachable w →
    (∀ r surface image damage, Covers w.shown image damage →
      let next := w.step (.present r surface image damage)
      (w.pool.first.busy = true → next.slot false = w.slot false) ∧
      (w.pool.second.busy = true → next.slot true = w.slot true) ∧
      (w.pool.first.busy = true → w.pool.second.busy = true →
        ∃ e, w.pool.refresh w.history r surface image damage = .error e)) ∧
    ∀ r event q, w.pool.release r event = .ok q →
      q.handle = w.pool.handle ∧ q.width = w.pool.width ∧ q.height = w.pool.height ∧
      q.first.handle = w.pool.first.handle ∧ q.second.handle = w.pool.second.handle ∧
      ((w.pool.first.busy = true ∧ q.first.busy = false ∧ q.second.busy = w.pool.second.busy) ∨
        (w.pool.second.busy = true ∧ q.second.busy = false ∧ q.first.busy = w.pool.first.busy))

/-- PRIMARY SPEC
Publishing partially and publishing a full copy are interchangeable at every
point of every history. Both fail with the same error or give the same
successor states, the same mapping and the same requests, except that one
damage request of equal length may name a smaller area (P-1, B-8). -/
def wayland_pool_reference : Prop :=
  ∀ (lim : Limits) (w : World lim), Reachable w →
    ∀ (s : Wayland.Presentation.State lim) (c : Client.State lim) width height image damage,
      Covers w.shown image damage →
      Wayland.Presentation.Agrees c.registry.endian s.surface w.memory
        (w.history.sent w.pool damage)
        (s.submit c w.pool width height image)
        (s.refresh c w.pool w.history width height image damage)

/-- PRIMARY SPEC
The area reported to the compositor lies inside the buffer and covers every
pixel that differs from the frame committed before, if that had the same
size. For a new pool it is the whole buffer (R-4). -/
def wayland_pool_damage : Prop :=
  ∀ (lim : Limits) (p : Pool lim) (t : History) shown (image : Surface) damage,
    Covers shown image damage → image.w = p.width → image.h = p.height →
    (t.sent p damage).Inside p.width p.height ∧
    Covers shown image (t.sent p damage).rect ∧
    ({} : History).sent p damage = ⟨0,0,p.width,p.height⟩

/-- PRIMARY SPEC
Remembered damage has at most sixteen areas per buffer, and no more than
`Limits.eventQueue`. All lie in the buffer. One frame's writes are nonempty,
stay in one buffer, copy no more bytes than the full frame, and number at
most one per area and row (R-4, §3.7). -/
def wayland_pool_bounds : Prop :=
  ∀ (lim : Limits) (w : World lim), Reachable w →
    (∀ m ∈ [w.history.first,w.history.second], ∀ ds, m = some ds →
      ds.length ≤ min 16 lim.eventQueue ∧ ∀ a ∈ ds, a.Inside w.pool.width w.pool.height) ∧
    ∀ r surface image damage q, Covers w.shown image damage →
      w.pool.refresh w.history r surface image damage = .ok q →
      (q.patches.map (·.bytes.size)).sum ≤ 4 * w.pool.width * w.pool.height ∧
      q.patches.length ≤ max 1 (min 16 lim.eventQueue) * w.pool.height ∧
      ∀ x ∈ q.patches, 0 < x.bytes.size ∧ w.pool.base ≤ x.offset ∧
        x.offset + x.bytes.size ≤ w.pool.base + 4 * w.pool.width * w.pool.height

/-- PRIMARY SPEC
The damage that the live backend passes to the pool is honest. The rectangle
around a published step's native uploads covers every pixel whose bytes
differ from the previous front (R-4). -/
def wayland_pool_runtime : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
      (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let staged := (Runtime.update mode p s (Runtime.receiveInput p s e) cs e).state
    let (n,out) := Runtime.stepWith mode p s e cs
    out.published →
    ∃ b, n.front = some b ∧
      Covers (staged.front.map (·.surface)) b.surface (Wayland.Backend.changed out.present)

end LeanGtk.Spec
