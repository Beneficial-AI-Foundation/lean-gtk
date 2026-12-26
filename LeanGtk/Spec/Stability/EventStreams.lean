import LeanGtk.Event.Validate

/-! # Input stream invariants (Plan.md §4.6 H-3) -/

namespace LeanGtk.Spec

open Validator

/-- PRIMARY SPEC
Any stream beginning with distinct held buttons preserves uniqueness. Projecting
onto one button or the window boundary gives strictly alternating transitions,
including across batches, with the correct state at both ends (H-3). -/
def event_alternation : Prop :=
  ∀ lim (s : State) raw, s.held.Nodup →
    let b := run lim s raw
    b.state.held.Nodup ∧ ∀ c : Channel,
      Alternates (c.active s) (b.events.filterMap c.transition) (c.active b.state)

/-- PRIMARY SPEC
At every position in a validated stream the coordinates are bounded, the event
is permitted after the preceding events, and pointer motion requires the pointer
to be inside or at least one button to be held (H-3). -/
def event_validation : Prop :=
  ∀ lim s raw,
    let b := run lim s raw
    Valid lim s b.events b.state ∧
    ∀ pre e post, b.events = pre ++ e :: post →
      ∃ u, Valid lim s pre u ∧ e.raw.InRange lim ∧ u.Allows e.raw ∧
        (∀ pos mods stamp, e.raw = .pointer ⟨.move,pos,mods,stamp⟩ →
          u.inside = true ∨ u.held ≠ [])

/-- PRIMARY SPEC
Before forwarding lost focus, unmap, disconnect or close, synthesize a release
for every outstanding press and a leave exactly when inside. An open pinch gesture
ends first, with a cancellation at its last place. No pending press, enter or pinch
survives the barrier (H-3). -/
def event_reset : Prop :=
  ∀ lim s e, RawEvent.resets e = true →
    let b := step lim s e
    b.events = cancelPinch lim s ++ (s.held.map fun button => repair lim s.last (.up button)) ++
      (if s.inside then [repair lim s.last .leave] else []) ++ [⟨e,false⟩] ∧ b.state.idle

end LeanGtk.Spec
