import LeanGtk.Backend.X11.RandRCaller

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

end LeanGtk.Spec
