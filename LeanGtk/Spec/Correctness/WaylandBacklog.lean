import LeanGtk.Backend.Wayland.Session

/-! # Wayland images that wait for the compositor (Plan.md §3.7, §4.10 B-8, R-4)

The compositor asks for the next image with a frame callback. It asks for none
while nobody sees the window, and the program may go on drawing. These
statements are about `Session.enqueue` and `Session.flush`, the functions that
the live backend calls. Sessions are arbitrary: any registry, pool, history and
output, as long as the stated conditions hold. `wayland_pool_runtime` shows that
the damage of each image that the runtime hands over is honest.
-/

namespace LeanGtk.Spec
namespace WaylandBacklog
open Wayland Wayland.Shm

variable {lim : Limits}

/-- Hand over images one after the other. -/
def offer (s : Session lim) (us : List Waiting) : Result (Session lim) :=
  us.foldlM (fun s u => s.enqueue u.geometry u.image u.damage) s

/-- The same, and try to send after each one, as the backend does. -/
def draw (s : Session lim) (us : List Waiting) : Result (Session lim) :=
  us.foldlM (fun s u => do (← s.enqueue u.geometry u.image u.damage).flush) s

/-- The damage of each image covers what changed since the one before it. The
first one is compared with `before`. -/
def Honest (before : Option Surface) : List Waiting → Prop
  | [] => True
  | u::us => Covers before u.image u.area ∧ Honest (some u.image) us

/-- What waits, if anything does, has damage that covers every difference from
the image sent last. -/
def Truthful (s : Session lim) (sent : Option Surface) : Prop :=
  ∀ q, s.waiting = some q → Covers sent q.image q.area

/-- The image handed over last: the waiting one, or the one sent last. -/
def latest (s : Session lim) (sent : Option Surface) : Option Surface :=
  (s.waiting.map (·.image)).or sent

end WaylandBacklog

open Wayland Wayland.Shm WaylandBacklog

/-- PRIMARY SPEC
Any number of images may be handed over while the compositor asks for none. It
never fails, however many there are and whatever waited before. Afterwards one
image waits, the newest with its own size and scale, and nothing else in the
session has changed. The only condition is that each image fits a buffer, and
every size that the backend draws for does (B-8, §3.7). -/
def wayland_backlog_one : Prop :=
  ∀ (lim : Limits) (s : Session lim) (us : List Waiting) (u : Waiting),
    ((∀ v ∈ us ++ [u], Session.Fits lim v.image) →
      ∃ damage, offer s (us ++ [u]) = .ok {s with waiting := some ⟨u.geometry,u.image,damage⟩}) ∧
    ∀ (size : Wayland.Presentation.Extent lim) (image : Surface),
      image.w = size.width → image.h = size.height → Session.Fits lim image

/-- PRIMARY SPEC
A hidden window sends nothing. While a frame callback is outstanding, any
number of images with an attempt to send after each one leaves the bytes for
the display, the writes to shared memory, the buffers and the callback as they
were. Only the waiting image is another one, the newest (B-8, §3.7). -/
def wayland_backlog_hidden : Prop :=
  ∀ (lim : Limits) (s : Session lim) (p : Wayland.Presentation.State lim) (us : List Waiting)
      (u : Waiting),
    s.presentation = some p → p.pending.isSome = true →
    (∀ v ∈ us ++ [u], Session.Fits lim v.image) →
      ∃ damage, draw s (us ++ [u]) = .ok {s with waiting := some ⟨u.geometry,u.image,damage⟩}

/-- PRIMARY SPEC
Replacing images loses no damage. If the damage of every image covers what
changed since the one before it, the damage of the image that waits in the end
covers every pixel that differs from the image sent last, whatever the
replaced images showed and whatever sizes they had (R-4). -/
def wayland_backlog_damage : Prop :=
  ∀ (lim : Limits) (s t : Session lim) (sent : Option Surface) (us : List Waiting),
    Truthful s sent → Honest (latest s sent) us → offer s us = .ok t →
      Truthful t sent ∧ latest t sent = ((us.getLast?).map (·.image)).or (latest s sent)

/-- PRIMARY SPEC
The image sent next is the one that waits. A flush changes nothing, or it
publishes the waiting image with its own size and scale. That happens only
without an outstanding callback and starts a new one. The damage passed on
covers all that the damage of the waiting image covers. Its writes to shared
memory and its requests go out, and nothing waits any more (B-8, R-4). -/
def wayland_backlog_sent : Prop :=
  ∀ (lim : Limits) (s t : Session lim), s.flush = .ok t →
    t = s ∨ ∃ q p c pool history damage, ∃ pub : Wayland.Presentation.Refreshed lim,
      s.waiting = some q ∧ s.presentation = some p ∧ p.pending = none ∧
      p.refreshQueued c pool history q.geometry.preferred
        q.geometry.width q.geometry.height q.image damage = .ok pub ∧
      (∀ sent, Covers sent q.image q.area → Covers sent q.image damage) ∧
      t.waiting = none ∧ t.presentation = some pub.state ∧ pub.state.pending.isSome = true ∧
      t.pool = some pub.pool ∧
      (∃ before : Array Operation, t.operations =
        before ++ (pub.patches.map fun x => Operation.write pub.upload.pool x.offset x.bytes)) ∧
      ∃ before, t.display = pub.requests.foldl (· ++ ·) before

end LeanGtk.Spec
