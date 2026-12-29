import LeanGtk.Backend.Wayland.LoopHistory

/-! # What waits for the Wayland compositor (Plan.md §4.1 S-7, review/PLAN.md §7b)

The counterpart of `Stability/DisplayBounds` for Wayland. Between a turn of the application and the compositor
there are the work on shared memory, one output with its descriptors, the image that waits for a buffer, and the
bytes and descriptors that came the other way. Every run is a `Loop.History`: it begins with the real start, and
the system, the compositor and the other programs may answer anything that `Desk.Gives` allows. -/

namespace LeanGtk.Spec
open Wayland Wayland.Loop

/-- PRIMARY SPEC
S-7. At every moment of every run at most `Session.mostChanges` pieces of work on shared memory, and one new
pipe, wait to be carried out: the end of at most two pools, one new pool, and at most
`max 1 (min 16 eventQueue)` writes for each row of a surface. Together the writes carry at most four bytes for
each pixel of a square with the largest side. -/
def wayland_changes_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    s.unfinished.length ≤ 3 + max 1 (min 16 lim.eventQueue) * lim.side + 1 ∧
    (s.unfinished.map (·.pixels)).sum ≤ 4*(lim.side*lim.side)

/-- PRIMARY SPEC
S-7. At every moment of every run there is one output for the compositor, with at most `displayReply` bytes,
those included that were sent already. When a part of it is sent, the output of the application and the bytes
stay as they are, and the next part starts right after the last byte that was taken. So a compositor that takes
one byte at a time gets the same bytes in the same order. -/
def wayland_output_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    s.pending.data.size ≤ lim.displayReply ∧
    ∀ now e seg resume, s.plan now = .ok (.send e seg resume) → ∀ n clock t, resume n clock = .ok t →
      t.current = s.current ∧ t.pending.data = s.pending.data ∧ t.pending.cursor = s.pending.cursor + n.toNat

/-- PRIMARY SPEC
S-7. A compositor that takes no bytes cannot hold the loop for ever. While the endpoint is open and bytes wait,
there is a deadline, in every run. At the deadline or after it the loop does nothing more and ends with an error.
An answer without a byte keeps the deadline. One that sends a byte and leaves some sets it ten seconds ahead.

A compositor that takes one byte before each deadline is not stopped. It costs time, and no more memory than the
one output. -/
def wayland_write_stall : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    (s.linked = true → s.pending.next.isSome = true → ∃ deadline, s.sendBy = some deadline ∧
      ∀ now, deadline ≤ now → ∃ e, s.plan now = .error e) ∧
    ∀ now e seg resume, s.plan now = .ok (.send e seg resume) → ∀ n clock t, resume n clock = .ok t →
      t.pending.next.isSome = true →
      t.sendBy = if n = 0 then s.sendBy else some (max (max s.time now) clock + 10000000000)

/-- PRIMARY SPEC
S-7. What the compositor sends waits within the limits too, in every run, also while the loop cannot write. The
bytes that were read and not handed on, those that wait for the clock, and those that the decoder keeps are at
most `displayReply` each. The loop never asks for more than fits, and at most 28 descriptors wait. The events
that the runtime has not got are at most `eventQueue` in a group of the pointer that still grows, and
`eventQueue + max 1 eventQueue` behind it. -/
def wayland_input_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    s.arrived.size ≤ lim.displayReply ∧
    (∀ bytes, s.reading = some bytes → bytes.size ≤ lim.displayReply) ∧
    s.program.unread.1.size ≤ lim.displayReply ∧
    (∀ now e cap resume, s.plan now = .ok (.recv e cap resume) →
      s.arrived.size + cap.toNat ≤ lim.displayReply) ∧
    s.queued ≤ 28 ∧
    s.program.samples.length ≤ lim.eventQueue ∧
    s.program.undelivered.length ≤ lim.eventQueue + max 1 lim.eventQueue

/-- PRIMARY SPEC
S-7, B-8. At every moment of every run, also in the middle of a turn, the endpoint maps the memory of at most
two pools, and together they have at most `poolBudget` bytes. This holds however often the window was resized,
and whether or not the compositor ever released a buffer. -/
def wayland_memory_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    d.mapped.map (·.1) = d.pools ∧ d.mapped.length ≤ 2 ∧ (d.mapped.map (·.2)).sum ≤ cfg.poolBudget

/-- PRIMARY SPEC
S-7, B-8. A compositor that never releases a buffer makes nothing grow. If no buffer is free for the image that
waits (`Session.Starved`), sending changes nothing: no bytes, no work and no new memory. Every newer image of
the same size takes the place of the one that waits, and then again no buffer is free. -/
def wayland_buffer_unreleased : Prop :=
  ∀ (lim : Limits) (s : Session lim), s.Starved →
    s.flush = .ok s ∧
    ∀ g image damage t, s.enqueue g image damage = .ok t →
      (∀ q, s.waiting = some q → image.w = q.image.w ∧ image.h = q.image.h) →
      t.Starved ∧ t.display = s.display ∧ t.changes = s.changes ∧ (t.waiting.map (·.image)) = some image

/-- PRIMARY SPEC
S-7, B-7. At every moment of every run at most 40 descriptors are open besides the socket: 28 that came from
the compositor and were not used, two pools, the two ends of one pipe, and eight that other programs read
from. -/
def wayland_descriptors_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    d.queue.length ≤ 28 ∧ d.pools.length ≤ 2 ∧ d.sinks.length ≤ 8 ∧ d.held.length ≤ 40

/-- PRIMARY SPEC
S-7. The table of the objects of a connection stays within the limits, for every table that there can be. The
objects, with those that wait until the compositor confirms their end, the numbers that can be used again, and
the globals that the compositor announced are at most `nodes` each. The names of these globals have at most
`displayReply` bytes together. -/
def wayland_objects_bounded : Prop :=
  ∀ (lim : Limits) (r : Registry.State lim),
    r.objects ≤ lim.nodes ∧ r.spare ≤ lim.nodes ∧ r.globals.length ≤ lim.nodes ∧
    (r.globals.map (·.iface.utf8ByteSize)).sum ≤ lim.displayReply

end LeanGtk.Spec
