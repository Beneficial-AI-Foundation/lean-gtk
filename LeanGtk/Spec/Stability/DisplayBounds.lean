import LeanGtk.Backend.X11.Segments
import LeanGtk.Backend.X11.Host

/-! # What waits for the X11 display (Plan.md §4.1 S-7, review/PLAN.md §7b)

Between a turn of the application and the display server its requests pass through a chain of queues:
the changes of the windows, the requests of the session, the requests without an answer, the output of
one step, the rest of a write that was cut short, and the segments of shared memory. -/

namespace LeanGtk.Spec
open X11 X11.Multi

/-- PRIMARY SPEC
S-7. At the end of every finite sequence of successful X11 steps, from an ordinary, input-method,
restricted or scoped start, at most twice `eventQueue` changes of the windows wait to be carried out:
closed and new windows count together against the limit, and frames count once more. While the
connection lives, its session holds at most `eventQueue` requests that were not sent, `eventQueue`
requests that wait for an answer and `eventQueue` events that wait for new key tables. -/
def display_changes_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t →
    t.staged.length ≤ 2*lim.eventQueue ∧
    (t.halted = false → ∀ wire, t.session = some wire →
      wire.pending ≤ lim.eventQueue ∧ wire.awaited ≤ lim.eventQueue ∧
      wire.postponed ≤ lim.eventQueue)

/-- PRIMARY SPEC
S-7. One iteration of the X11 loop never mixes the changes of two application turns. Either the
waiting changes stay as they are, apart from some first ones that left, so their order is kept. Or
all changes of the last turn were carried out before, or there was no turn yet, and the new ones are
at most twice `eventQueue`. -/
def display_changes_ordered : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)),
    iteration b = .ok r →
    r.value.1.staged <:+ b.1.staged ∨
      ((b.1.runtime = none ∨ b.1.staged = []) ∧ r.value.1.staged.length ≤ 2*lim.eventQueue)

/-- SECONDARY SPEC
S-7. The queue of changes gets empty. Each iteration that carries out a change reduces the number of
such iterations that are still due, which is at most two for each waiting change. -/
def display_changes_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (b : Batch σ μ ε ρ lim),
    b.1.due ≤ 2*b.1.staged.length ∧
    ∀ r : ForInStep (Batch σ μ ε ρ lim), b.1.staging = true → iteration b = .ok r →
      r.value.1.due < b.1.due

/-- PRIMARY SPEC
S-7. One successful X11 step, from any state, gives the host at most `displayReply` bytes for the
display server. The packets that hand over shared memory go alone and have at most 40 bytes, which
matters only under a limit too small to connect. The step also returns at most `eventQueue` outputs of
the application, `eventQueue` finished uploads and two segments. -/
def display_output_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) i (out : Output μ ε),
    step s i = .ok (t,out) →
    out.display.size ≤ max lim.displayReply 40 ∧ out.outputs.size ≤ lim.eventQueue ∧
    out.uploadedOwners.size ≤ lim.eventQueue ∧ out.attach.length ≤ Shm.segments

/-- PRIMARY SPEC
S-7. Requests that wait hold back the application. While the connection lives, an iteration gives an
output of the application only if the session has no request left to send. The decision about a scoped
clipboard transfer is the one exception, since a grant can end while others wait. -/
def display_output_waits : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)),
    b.1.halted = false → ¬ b.1.granting → iteration b = .ok r →
    r.value.2.2.1 = b.2.2.1 ∨ ∃ wire, b.1.session = some wire ∧ wire.pending = 0

/-- Bytes of pixels that a request carries to the server. -/
def pixelBytes : Wire.GraphicsRequest → Nat
  | .putImage _ _ _ _ _ _ _ _ _ pixels => pixels.size
  | _ => 0

/-- PRIMARY SPEC
S-7. The requests of one frame together carry at most four bytes for each pixel of a square with the
largest side, however the frame was cut into rectangles and packets. A larger frame is refused before
any packet is made. -/
def frame_pixels_bounded : Prop :=
  ∀ (lim : Limits) (target : Present.Target) (pending : Nat) (ops : Array PresentOp) requests,
    Session.frameRequests lim target pending ops = .ok requests →
    (requests.map pixelBytes).sum ≤ 4*(lim.side*lim.side)

/-- PRIMARY SPEC
S-7. In every finite run of the X11 driver from an ordinary, input-method, restricted or scoped start,
whatever the socket reports and the services do, exactly one output waits for the server. It has at
most `displayReply` bytes, and what is left of a write that was cut short is an end of it. -/
def partial_write_bounded : Prop :=
  ∀ (β σ μ ε ρ : Type) (stop : Option Duration) (initial current : Driver.XHost.Batch β σ μ ε ρ),
    (∃ s : State σ μ ε ρ .default, (∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        start p cfg name data mode now = .ok (s,initial.out)) ∨
      (∃ (p : Program σ μ ε ρ), ∃ cfg address uid name data mode now timeout,
        startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,initial.out)) ∨
      (∃ profile access, ∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        startProfile profile access p cfg name data mode now = .ok (s,initial.out))) →
    initial.loop.off = 0 → Driver.XHost.Batch.Reached stop initial current →
    current.out.display.size ≤ Limits.default.displayReply ∧
    (current.loop.off = 0 ∨ current.loop.off < current.out.display.size)

/-- PRIMARY SPEC
S-7. A write that was cut short leaves everything in its place. Each turn of the X11 driver that goes on
keeps the display, the application output and the bytes, and the next write starts right after the last
byte sent. Or a clipboard claim was denied before its first byte, and a request of the same length without
effect takes its place. Only when the last byte was sent does the display take one more step, and then
the output of that step waits from its first byte. -/
def partial_write_ordered : Prop :=
  ∀ (β σ μ ε ρ : Type) (stop : Option Duration) (b next : Driver.XHost.Batch β σ μ ε ρ),
    Driver.XHost.Batch.Returned stop b next →
    (next.display = b.display ∧ next.out = b.out ∧
      ∃ n, b.Wrote n ∧ next.loop.off = b.loop.off + n ∧ next.loop.off < b.out.display.size) ∨
    (∃ claim, b.out.claim = some claim ∧ b.loop.off = claim.offset ∧ next = b.withdraw claim ∧
      next.out.display.size = b.out.display.size) ∨
    (∃ n input, b.Wrote n ∧ b.loop.off + n = b.out.display.size ∧ next.loop.off = 0 ∧
      step b.display input = .ok (next.display,next.out))

/-- PRIMARY SPEC
S-7. A server that takes no bytes cannot hold the driver for ever. After each short write the transfer
has a deadline. The first short write of an output and each one that sends a byte set it ten seconds
ahead. One that sends nothing keeps the old deadline, which has not passed. A write that reports nothing at or after the deadline ends the run with an
error. -/
def partial_write_stall : Prop :=
  ∀ (β σ μ ε ρ : Type) (b : Driver.XHost.Batch β σ μ ε ρ) (stop : Option Duration) (time : Instant),
    (∀ n sent keep, b.write n stop time = .ok (.retry sent keep) →
      ∃ deadline, (∀ ready, (keep ready).loop.stallAt = some deadline) ∧
        ((n ≠ 0 ∨ b.loop.stallAt = none) ∧ deadline = time+10000000000 ∨
          (n = 0 ∧ b.loop.stallAt = some deadline ∧ time < deadline))) ∧
    ∀ deadline, b.loop.off < b.out.display.size → b.loop.stallAt = some deadline → deadline ≤ time →
      ∃ e, b.write 0 stop time = .error e

/-- SECONDARY SPEC
S-7. While an output waits, the driver still reads what the server sends, since a server may wait for
that. With what is unread or half decoded this is at most `displayReply` bytes. -/
def partial_write_reads : Prop :=
  ∀ (β σ μ ε ρ : Type) (s : Driver.Loop.State β σ μ ε ρ) (x : State σ μ ε ρ .default)
    (out : Output μ ε) (jobs : Bool) (time : Instant), s.off < out.display.size →
    (s.plan x out jobs time).readLimit = 0 ∨
      (s.plan x out jobs time).readLimit + x.buffered + s.buf.size ≤ Limits.default.displayReply

/-- PRIMARY SPEC
S-7, B-8. The segments of shared memory that the host has after any finite run of the X11 loop, from every
start, each belong to a window of the connection. These windows have at most two segments for each one that
is not closing, so the host has no more than that, however often windows were resized or closed and
whether or not the server ever answered. Before there is a connection the host has none. A run
that was stopped is not meant: then the host drops all of them. -/
def shared_memory_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) (held : List UInt32),
    Kept.Opened s → Segments.Holding s held t → t.halted = false →
    (t.session = none → held = []) ∧
    ∀ wire, t.session = some wire →
      (∀ id ∈ held, id ∈ wire.segments) ∧
      wire.segments.length ≤ 2*(wire.slots.filter fun w => !w.closing).length ∧
      ∀ ids : List UInt32, ids.Nodup → (∀ id ∈ ids, id ∈ held) →
        ids.length ≤ 2*(wire.slots.filter fun w => !w.closing).length

/-- PRIMARY SPEC
S-7, B-8. One step asks the host for at most two segments. Together they have at most four bytes for
each pixel of a square with the largest side. -/
def shared_memory_step : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) i (out : Output μ ε),
    step s i = .ok (t,out) →
    out.attach.length ≤ 2 ∧ (out.attach.map (·.size)).sum ≤ 4*lim.side*lim.side

/-- SECONDARY SPEC
S-7, B-8. The list of released segments lives for one step of the X11 loop only: after every step that succeeds the
connection has none left, because the output has told the host all of them. -/
def released_segments_reported : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) i (out : Output μ ε),
    step s i = .ok (t,out) → ∀ wire, t.session = some wire → wire.released = []

/-- PRIMARY SPEC
S-7, B-8. A completion that never comes stops no frame. While the server has every segment of a window, no
frame of it is planned for them. A frame without a plan goes to the ordinary requests in the same step, with
all its rectangles, and nothing waits for the server. -/
def shared_memory_unanswered : Prop :=
  ∀ (lim : Limits),
    (∀ (share : Shm.Share lim) (pool : Shm.Pool lim) target ops, share.pool = some pool →
      (∀ slot ∈ pool.slots, slot.phase ≠ .free) → share.plan target ops = none) ∧
    ∀ (s t : MultiSession.State lim) o ops, s.prepare o ops = .ok (t,none) →
      ∃ u : MultiSession.State lim, u.slots = s.slots ∧ u.present o ops = .ok t

end LeanGtk.Spec
