import LeanGtk.Event.Gesture.Press

/-! # Press recogniser obligations (Plan.md §4.6 H-6) -/

namespace LeanGtk.Spec

open Gesture.Press

/-- PRIMARY SPEC
Every prefix terminates on finish. Cancellation closes any open attempt without
an emission. Once a gesture fires, all inputs after any suffix are silent (H-6). -/
def press_terminal : Prop :=
  ∀ (c : Config) (xs : List Input),
    let s := feed c .waiting xs
    (∃ o, step c s .finish = (.done o,none)) ∧
    (step c s .cancel = match s with
      | .done o => (.done o,none)
      | _ => (.done .cancelled,none)) ∧
    ∀ i r, (step c s i).2 = some r →
      ∀ more j, step c (feed c (step c s i).1 more) j = (.done .ended,none)

/-- PRIMARY SPEC
Tap requires a release from held state, within time and displacement limits.
Both strokes of a double tap satisfy those limits and the separation bound.
Long press is impossible before its threshold (H-6). -/
def press_timing : Prop :=
  ∀ (c : Config) (s : State) (i : Input),
    (∀ r, (step c s i).2 = some (.tap r) →
      TapOK c r ∧ ∃ t f a, s = .held t f ∧ observe c i = .up a ∧ r = record t a) ∧
    (∀ a b, (step c s i).2 = some (.doubleTap a b) →
      TapOK c a ∧ TapOK c b ∧ Close c a b) ∧
    (∀ r, (step c s i).2 = some (.longPress r) →
      r.start.time + c.threshold ≤ r.last.time ∧ r.peak ≤ c.slop ^ 2)

/-- PRIMARY SPEC
For any actual down, moves and up, a tap has the supplied endpoints and
respects the radius at every intervening position, even on return (H-6). -/
def press_excursion : Prop :=
  ∀ (c : Config), c.kind = .tap →
    ∀ (a b : Sample) (xs : List Sample) (r : Stroke),
      (step c (feed c .waiting
        (pointer a (.down c.button) :: xs.map (fun x => pointer x .move)))
        (pointer b (.up c.button))).2 = some (.tap r) →
      r.start = a ∧ r.last = b ∧ ∀ x ∈ xs, distSq a.pos x.pos ≤ c.slop ^ 2

end LeanGtk.Spec
