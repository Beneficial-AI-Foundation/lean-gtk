import LeanGtk.Backend.X11.Ended

/-! # Bytes that wait in an X11 connection (Plan.md §4.1 S-7, review/PLAN.md §7b)

`Stability/DisplayBounds` counts what waits for the display server. This group adds the bytes: of the requests,
of the pixels in the frames, and of the input that was not decoded yet. The bounds hold after every run from
every start, also when the connection was lost and only the application still runs. -/

namespace LeanGtk.Spec
open X11 X11.Multi

/-- PRIMARY SPEC
S-7. After every finite run of the X11 loop, from every start, also after the connection was lost: the requests
that were not sent carry together at most `eventQueue` times `displayReply` bytes of texts, properties and
pixels. The session has at most twice `children` windows, with those that wait for the server's last answer. A
window has shared memory at most once, and the pixels that wait for their request there are at most one full
surface of four bytes a pixel for each of these windows. -/
def x11_request_bytes_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → ∀ wire, t.session = some wire →
      wire.pendingBytes ≤ lim.eventQueue*lim.displayReply ∧ wire.slots.length ≤ 2*lim.children ∧
      wire.shares.length ≤ wire.slots.length ∧
      wire.sharedPixels ≤ 2*lim.children*(4*(lim.side*lim.side))

/-- PRIMARY SPEC
S-7. After every finite run of the X11 loop, from every start: the frames that wait for the session hold together
at most `eventQueue` full surfaces of four bytes a pixel. The one frame that the host copies into shared memory
now is counted twice, for the frame and for the plan of its copies, and is at most two such surfaces. After the
connection was lost no copy is left. -/
def x11_frame_pixels_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t →
      t.stagedPixels ≤ lim.eventQueue*(4*(lim.side*lim.side)) ∧
      t.copyingPixels ≤ 2*(4*(lim.side*lim.side)) ∧ (t.halted = true → t.copyingPixels = 0)

/-- PRIMARY SPEC
S-7. After every finite run of the X11 loop, from every start, at most `displayReply` bytes of the server are
kept that were not decoded yet, whether an output waits or not. The array in which they stand has at most as many,
with those that were decoded already. More input than this is refused, and a decoder leaves the rest of the
array that it got. -/
def x11_unread_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.buffered ≤ t.retained ∧ t.retained ≤ lim.displayReply

/-- SECONDARY SPEC
S-7. The bounds of the lists and tables of a session (`display_changes_bounded`, `x11_tables_bounded`) hold also
after the connection was lost, when the session is kept for the last turns of the application. -/
def x11_session_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → ∀ wire, t.session = some wire →
      (wire.pending ≤ lim.eventQueue ∧ wire.awaited ≤ lim.eventQueue ∧ wire.postponed ≤ lim.eventQueue) ∧
      wire.keyBytes ≤ lim.displayReply ∧ wire.answerBytes ≤ 2*lim.displayReply ∧
      wire.monitorBytes ≤ lim.displayReply ∧ wire.OneTable ∧ wire.remembered ≤ lim.eventQueue

end LeanGtk.Spec
