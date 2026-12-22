import LeanGtk.Event.Input

/-!
# Drag and hover recognition (Plan.md §4.6 H-3, H-4, H-6)

One instance handles one routed pointer sequence. The arena starts another instance
for the next sequence. Drag tracks the first physical press through its matching
release, even outside the window. A synthetic release cancels the grab. Hover ends
on a physical leave. Finishing an incomplete stream never fabricates a success.
-/

namespace LeanGtk.Gesture.Drag

/-- Routed input, an explicit cancellation (including removal), or end of stream. -/
inductive Input where
  | event (e : Event)
  | cancel
  | finish
  deriving DecidableEq, Repr, Inhabited

/-- Common machine states. The final three phases are absorbing. -/
inductive Phase where
  | waiting | tracking | ended | cancelled | failed
  deriving DecidableEq, Repr, Inhabited

/-- A terminal phase explicitly records the outcome. -/
def Phase.Terminal (s : Phase) : Prop := s = .ended ∨ s = .cancelled ∨ s = .failed

/-- The active button and the absolute coordinates of the first and latest samples. -/
structure State where
  phase : Phase := .waiting
  button : UInt8 := 0
  start : Point := ⟨0,0⟩
  current : Point := ⟨0,0⟩
  deriving DecidableEq, Repr, Inhabited

/-- The last physical release may contribute a final delta. -/
inductive Output where
  | quiet
  | began (position : Point)
  | changed (delta : Point)
  | ended (delta : Point)
  | cancelled
  | failed
  deriving DecidableEq, Repr, Inhabited

/-- Motion carried by the output, including the last update on release. -/
def Output.delta : Output → Point
  | .changed d | .ended d => d
  | _ => ⟨0,0⟩

private def abort (s : State) : State × Output :=
  if s.phase = .waiting then ({ s with phase := .failed }, .failed)
  else ({ s with phase := .cancelled }, .cancelled)

private def pointer (s : State) (p : PointerEvent) (synthetic : Bool) : State × Output :=
  match s.phase, p.action with
  | .waiting, .down b =>
    if synthetic then (s, .quiet)
    else (⟨.tracking, b, p.position, p.position⟩, .began p.position)
  | .tracking, .move =>
    if synthetic then (s, .quiet)
    else ({ s with current := p.position }, .changed (p.position - s.current))
  | .tracking, .up b =>
    if b != s.button then (s, .quiet)
    else if synthetic then abort s
    else ({ s with phase := .ended, current := p.position }, .ended (p.position - s.current))
  | _, _ => (s, .quiet)

/-- Advance one drag. Other buttons cannot release the active grab. -/
def step (s : State) (i : Input) : State × Output :=
  if s.phase == .waiting || s.phase == .tracking then
    match i with
    | .cancel | .finish => abort s
    | .event e =>
      if e.raw.resets then abort s else
      match e.raw with
      | .pointer p => pointer s p e.synthetic
      | _ => (s, .quiet)
  else (s, .quiet)

/-- The full drag vector, retained after both success and cancellation. -/
def State.displacement (s : State) : Point := s.current - s.start

/-- The machine always has equal endpoints before a press. -/
def State.Valid (s : State) : Prop := s.phase = .waiting → s.current = s.start

/-- A stream's outputs, one per input, and the resulting state. -/
structure Trace where
  state : State := {}
  outputs : Array Output := #[]
  deriving Inhabited, Repr

/-- Append a single machine transition to a trace. -/
def Trace.push (t : Trace) (i : Input) : Trace :=
  let (s, o) := step t.state i
  ⟨s, t.outputs.push o⟩

/-- Fold an arbitrary prefix, leaving a live grab intact. -/
def run (inputs : Array Input) : Trace := inputs.foldl Trace.push {}

/-- Sum only the motion actually delivered to a handler. -/
def Trace.total (t : Trace) : Point :=
  t.outputs.foldl (fun p o => p + o.delta) ⟨0,0⟩

private theorem point_eq {a b : Point} (h : a.x = b.x ∧ a.y = b.y) : a = b := by
  cases a; cases b; simp_all

private theorem add_zero (p : Point) : p + (⟨0,0⟩ : Point) = p := by
  apply point_eq
  simp only [GPoint.add_x, GPoint.add_y, Coord.eq_iff (α := Len)]
  change p.x.units + 0 = p.x.units ∧ p.y.units + 0 = p.y.units
  omega

private theorem self_sub (p : Point) : p - p = ⟨0,0⟩ := by
  apply point_eq
  simp only [GPoint.sub_x, GPoint.sub_y, Coord.eq_iff (α := Len)]
  change p.x.units - p.x.units = 0 ∧ p.y.units - p.y.units = 0
  omega

private theorem telescope (a b c : Point) : b - a + (c - b) = c - a := by
  apply point_eq
  simp only [GPoint.add_x, GPoint.add_y, GPoint.sub_x, GPoint.sub_y]
  coord_omega Len

private def Correct (s : State) (result : State × Output) : Prop :=
  result.1.Valid ∧ s.displacement + result.2.delta = result.1.displacement

private theorem quiet_ok (s : State) (h : s.Valid) : Correct s (s, .quiet) := ⟨h, add_zero _⟩

private theorem abort_ok (s : State) : Correct s (abort s) := by
  unfold abort
  split <;> exact ⟨by simp [State.Valid], add_zero _⟩

private theorem pointer_ok (s : State) (p : PointerEvent) (synthetic : Bool) (h : s.Valid) :
    Correct s (pointer s p synthetic) := by
  unfold pointer
  split
  · rename_i b hw _
    split
    · exact quiet_ok _ h
    · refine ⟨by simp [State.Valid], ?_⟩
      simp [State.displacement, Output.delta, h hw, self_sub, add_zero]
  · rename_i ht _
    split
    · exact quiet_ok _ h
    · exact ⟨by simp [State.Valid, ht], telescope _ _ _⟩
  · split
    · exact quiet_ok _ h
    · split
      · exact abort_ok _
      · exact ⟨by simp [State.Valid], telescope _ _ _⟩
  · exact quiet_ok _ h

private theorem step_ok (s : State) (i : Input) (h : s.Valid) : Correct s (step s i) := by
  unfold step
  split
  · cases i with
    | event e =>
      simp only
      split
      · exact abort_ok _
      · split
        · exact pointer_ok _ _ _ h
        · exact quiet_ok _ h
    | _ => exact abort_ok _
  · exact quiet_ok _ h

/-- For every stream prefix, the emitted deltas sum exactly to current minus start. -/
theorem displacement (inputs : Array Input) :
    (run inputs).total = (run inputs).state.current - (run inputs).state.start := by
  have aux (xs : Array Input) :
      (run xs).state.Valid ∧ (run xs).total = (run xs).state.displacement := by
    unfold run
    refine Array.foldl_induction
      (fun _ (t : Trace) => t.state.Valid ∧ t.total = t.state.displacement)
      ⟨fun _ => rfl, rfl⟩ ?_
    intro i t ih
    have hs := step_ok _ xs[i] ih.1
    refine ⟨hs.1, ?_⟩
    have ht := ih.2
    simp only [Trace.total, Trace.push, Array.foldl_push] at ht ⊢
    rw [ht]
    exact hs.2
  exact (aux inputs).2

/-- End of stream closes every drag, even if there was no press or release. -/
theorem finish (s : State) : (step s .finish).1.phase.Terminal := by
  cases s with
  | mk phase _ _ _ => cases phase <;> simp [step, abort, Phase.Terminal]

/-- No input after a terminal outcome can emit another gesture event. -/
theorem terminal (s : State) (h : s.phase.Terminal) (i : Input) : step s i = (s, .quiet) := by
  rcases h with h | h | h <;> simp [step, h]

/-- Cancelling a live sequence preserves its last sample and signals cancellation. -/
theorem cancel (s : State) (h : s.phase = .tracking) :
    step s .cancel = ({s with phase := .cancelled}, .cancelled) := by
  simp [step, abort, h]

end LeanGtk.Gesture.Drag

namespace LeanGtk.Gesture.Hover

open Drag (Input Phase)

/-- The most recent point on a single hover sequence. -/
structure State where
  phase : Phase := .waiting
  current : Point := ⟨0,0⟩
  deriving Inhabited, Repr, DecidableEq

/-- Crossing and motion messages for one hover target. -/
inductive Output where
  | quiet
  | entered (atPoint : Point)
  | moved (atPoint : Point)
  | ended (atPoint : Point)
  | cancelled
  | failed
  deriving DecidableEq, Inhabited, Repr

private def abort (s : State) : State × Output :=
  if s.phase = .waiting then ({ s with phase := .failed }, .failed)
  else ({ s with phase := .cancelled }, .cancelled)

/-- Follow routed crossings and motion. Ignore button actions and input after
a terminal outcome. A synthetic leave records cancellation. -/
def step (s : State) (i : Input) : State × Output :=
  if s.phase == .waiting || s.phase == .tracking then
    match i with
    | .cancel | .finish => abort s
    | .event e =>
      if e.raw.resets then abort s else
      match e.raw with
      | .pointer p =>
        match s.phase, p.action with
        | .waiting, .enter =>
          if e.synthetic then (s, .quiet)
          else (⟨.tracking, p.position⟩, .entered p.position)
        | .tracking, .move =>
          if e.synthetic then (s, .quiet)
          else (⟨.tracking, p.position⟩, .moved p.position)
        | .tracking, .leave =>
          if e.synthetic then abort s
          else (⟨.ended, p.position⟩, .ended p.position)
        | _, _ => (s, .quiet)
      | _ => (s, .quiet)
  else (s, .quiet)

/-- End of stream always closes a hover sequence. -/
theorem finish (s : State) : (step s .finish).1.phase.Terminal := by
  cases s with
  | mk phase _ => cases phase <;> simp [step, abort, Drag.Phase.Terminal]

/-- Every outcome is final for this sequence. -/
theorem terminal (s : State) (h : s.phase.Terminal) (i : Input) : step s i = (s, .quiet) := by
  rcases h with h | h | h <;> simp [step, h]

/-- Cancelling a live sequence preserves its last sample and signals cancellation. -/
theorem cancel (s : State) (h : s.phase = .tracking) :
    step s .cancel = ({s with phase := .cancelled}, .cancelled) := by
  simp [step, abort, h]

end LeanGtk.Gesture.Hover
