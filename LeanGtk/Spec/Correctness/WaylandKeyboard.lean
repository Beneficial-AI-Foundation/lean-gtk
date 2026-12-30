import LeanGtk.Backend.Wayland.Loop

/-! # A held key repeats on Wayland (Plan.md §4.10 B-6, B-7, §4.7 V-9)

The timer alone is the subject of `Spec/Correctness/WaylandKeyRepeat.lean`. Here it is part of the seat,
the session, the backend and the loop. The histories are those of
`Spec/Correctness/WaylandDataDevice.lean`: a new connection, and then any frames and any work of the
backend, in any order. `Session.again` is the work that repeats a key.

Not said here: that `Backend.repeated` is called by nothing but `State.again` of the loop, which is plain
from `Loop.State.idle`, and that the `poll` of the system tells the truth about what is there to read.
-/

namespace LeanGtk.Spec
open Wayland

/-- PRIMARY SPEC
B-6. A repeat reaches the program only while the key is held. If `Session.again` gives the window anything,
then there is a key for which all of this is true:

* Its time has come.
* `wl_keyboard.key` said that it went down. Since then none said that it went up, and neither the focus nor
  the keymap nor the keyboard nor the seat went (`Session.down`).
* The keyboard has the focus of a window that is shown, and the keymap says that the key repeats.
* What the window gets is what this keymap has for a press of this key with the modifiers of now. Each event
  of a key among them names this key, is a press and is marked as a repeat. So it is no action of the user for
  `Activation.genuine`. -/
def wayland_repeat_held : Prop :=
  ∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (s t u : Session lim)
    (xs : List (Session.Turn lim)) (now : Nat),
    Session.start lim e width height = .ok s → Session.Run s xs t → t.again now = .ok u →
    u.events = t.events ∨ ∃ seat code window map due,
      t.repeatAt = some due ∧ due ≤ now ∧ Session.down xs code = true ∧
      t.seat = some seat ∧ seat.focus = some window ∧ (t.client.presentable window).isSome ∧
      seat.keymap = some map ∧ map.repeats code = true ∧
      u.events = t.events ++ (map.events seat.modifiers code true true).map (⟨·,false⟩) ∧
      ∀ key, .key key ∈ map.events seat.modifiers code true true →
        key.physical = code ∧ key.down = true ∧ key.«repeat» = true ∧
        ∀ synthetic, Activation.genuine ⟨.key key,synthetic⟩ = false

/-- PRIMARY SPEC
B-6, C-1. A repeat is nothing to the clipboard.

* In the session it changes neither the serial that a copy would send, nor the clipboard, nor the reads and
  the descriptors that wait.
* A turn of the backend that repeats a key keeps the gate of `wayland_copy_gate`: `set_selection` is sent
  only by a copy, the copies are among those that the ledger of the runtime approves at the end of the turn,
  and the text offered afterwards is one of these or the one from before. -/
def wayland_repeat_quiet : Prop :=
  (∀ {lim : Limits} (s t : Session lim) (now : Nat), s.again now = .ok t →
    t.seat.bind (·.serial) = s.seat.bind (·.serial) ∧ t.clipboard = s.clipboard ∧
    t.operations = s.operations ∧ t.waiting = s.waiting) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (now : Instant)
    (out : LeanGtk.Backend.Output μ ε), Backend.repeated s now = .ok (t,out) →
    (∃ ys : List (DataDevice.Turn lim), Session.Course s.session.desk ys t.session.desk ∧
      (∀ y ∈ ys, ∀ device source serial, .setSelection device source serial ∈ y.requests →
        ∃ payload, y.cause = .copy payload serial) ∧
      (ys.filterMap Session.copied).Sublist (Backend.approvals t out)) ∧
    ∀ a, t.session.clipboard.source = some a → a.payload ∈ Backend.approvals t out ∨
      ∃ b, s.session.clipboard.source = some b ∧ b.payload = a.payload

/-- PRIMARY SPEC
V-9, B-7. When the loop repeats a key.

* It wakes in time: a `poll` that only waits, while no descriptor is missing, sleeps no longer than until
  the next repeat, rounded up to a millisecond.
* What has arrived comes first: the loop repeats next (`State.beats`) only after a `poll` that found nothing
  to read, at a time that is not before the repeat. No other action lets it. So a release that is there is
  read before the repeat.
* It does not spin: after a repeat it does not repeat next, and the time of the following one is later than
  that of the loop. That holds also if the window could not take the event.

The end of the quiet time after a password prompt (`Authentication.Hold.due`) comes in the same way, so all of this
holds for it too. -/
def wayland_repeat_waits : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (s : Loop.State σ μ ε ρ τ δ lim),
    (∀ now a, s.plan now = .ok a → s.Paces now a) ∧
    ∀ t, s.again = .ok t → t.beats = false ∧
      ∀ due, t.program.repeatAt = some due → s.time < due

end LeanGtk.Spec
