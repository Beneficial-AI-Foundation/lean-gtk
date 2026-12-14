import LeanGtk.Event.Gesture.Arena

/-! # Exclusive ownership for complete pointer sequences (Plan.md §4.6 H-6) -/

namespace LeanGtk.Spec

open Gesture.Arena

/-- PRIMARY SPEC
Every emitted signal over an arbitrary sequence belongs to the same recogniser,
including after cancellation or explicit stream completion (H-6). -/
def gesture_exclusive : Prop :=
  ∀ (rs : List Recognizer) (xs : List Gesture.Arena.Input),
    let trace := Gesture.Arena.run rs xs
    (∀ a ∈ trace.outputs, ∀ b ∈ trace.outputs, a.slot = b.slot) ∧
    (∀ a ∈ trace.outputs, trace.state.winner = some a.slot)

/-- PRIMARY SPEC
A winning slot survives arbitrary future inputs. End of stream always produces
a terminal outcome that cannot reopen, with that same owner (H-6). -/
def gesture_completion : Prop :=
  ∀ s : Gesture.Arena.State,
    (∀ i, s.winner = some i → ∀ xs : List Gesture.Arena.Input,
      (xs.foldl (fun st x => (step st x).1) s).winner = some i) ∧
    (∃ o, (step s .finish).1 = .done s.winner o ∧
      ∀ x, step (.done s.winner o) x = (.done s.winner o,none))

/-- SECONDARY SPEC
For simultaneous bids, choose exactly the first signal in declaration order (H-6). -/
def gesture_priority : Prop :=
  ∀ (ms : List Machine) (x : Gesture.Arena.Input) (b : Bid),
    choose (bids ms x) = some b ↔ b.signal.isSome ∧
      ∃ before after, bids ms x = before ++ b :: after ∧ ∀ a ∈ before, !a.signal.isSome

end LeanGtk.Spec
