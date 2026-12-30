import LeanGtk.Backend.Wayland.LoopHistory

/-! # What the seat and the next picture keep on Wayland (Plan.md §4.1 S-7, review/PLAN.md §7b)

The compositor sends the keymap as one file, and then keys and buttons. The seat keeps a table made from the
file, and which keys and buttons are down. Everything else that a seat has is of fixed size: its objects, the
two surfaces with the pointer and the keyboard, one repeating key and the group with the modifiers. -/

namespace LeanGtk.Spec
open Wayland Wayland.Loop

/-- PRIMARY SPEC
S-7. At every moment of every run the seat remembers at most `eventQueue` keys and 256 buttons that are down,
no button twice, and one keymap. The keymap has at most 4096 keys with together at most 32768 levels, each of
fixed size, whatever file the compositor sent. -/
def wayland_seat_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    ∀ seat, s.program.session.seat = some seat →
      seat.keysDown ≤ lim.eventQueue ∧ seat.stream.held.Nodup ∧ seat.stream.held.length ≤ 256 ∧
      ∀ map, seat.keymap = some map → map.size ≤ 4096 ∧ map.cells ≤ 32768

/-- PRIMARY SPEC
S-7. At every moment of every run at most one picture waits for the compositor, beside those in shared memory. It
has at most four bytes for each pixel of a square with the largest side, and it is at most half of a pool. -/
def wayland_image_bounded : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    ∀ next, s.program.session.waiting = some next →
      next.image.bytes.size ≤ 4*(lim.side*lim.side) ∧ 2*next.image.bytes.size ≤ 0x7fffffff

end LeanGtk.Spec
