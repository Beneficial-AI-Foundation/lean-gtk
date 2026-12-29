import LeanGtk.Backend.Wayland.LoopHistory

/-! # What the seat keeps on Wayland (Plan.md §4.1 S-7, review/PLAN.md §7b)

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

end LeanGtk.Spec
