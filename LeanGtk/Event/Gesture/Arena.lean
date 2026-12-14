import LeanGtk.Event.Gesture.Press
import LeanGtk.Event.Gesture.Drag

/-!
# Exclusive gesture arbitration (Plan.md §4.6 H-6, §5.6)

An arena belongs to one routed sequence. Advance every contender until one
claims it, breaking simultaneous claims by declaration order. Discard losing
state immediately. Keep the winning slot even after cancellation or completion.
A positive drag threshold defers the claim so a short tap can still win.
-/

namespace LeanGtk.Gesture.Arena

/-- Recognisers share host timestamps, cancellation and end of stream. -/
abbrev Input := Press.Input

/-- Drag thresholds are in 1/64 pixel units. Zero claims on the initial press. -/
inductive Recognizer where
  | press (config : Press.Config)
  | drag (threshold : Nat := 0)
  | hover
  deriving DecidableEq, Repr

/-- Actual machine state of one contender. -/
inductive Machine where
  | press (config : Press.Config) (state : Press.State)
  | drag (threshold : Nat) (state : Drag.State)
  | hover (state : Hover.State)
  deriving DecidableEq, Repr

/-- The first visible drag output carries its origin. If recognition was
deferred, that first delta includes all movement since the initial press. -/
inductive Signal where
  | press (recognition : Press.Recognition)
  | drag (origin : Option Point) (output : Drag.Output)
  | hover (output : Hover.Output)
  deriving DecidableEq, Repr

/-- Zero-based index in the original recogniser list and its emitted signal. -/
structure Delivery where
  slot : Nat
  signal : Signal
  deriving DecidableEq, Repr

/-- Losing contenders can no longer run once the arena is owned. -/
inductive State where
  | racing (machines : List Machine)
  | owned (slot : Nat) (machine : Machine)
  | done (winner : Option Nat) (result : Press.Outcome)
  deriving DecidableEq, Repr

/-- The winner is recorded for the rest of the sequence. -/
def State.winner : State → Option Nat
  | .racing _ => none
  | .owned i _ => some i
  | .done i _ => i

/-- Start one fresh arena. Equal recogniser configurations still have distinct slots. -/
def start (rs : List Recognizer) : State :=
  .racing (rs.map fun r => match r with
    | .press c => .press c .waiting
    | .drag d => .drag d {}
    | .hover => .hover {})

private def phase : Drag.Phase → Option Press.Outcome
  | .ended => some .ended
  | .failed => some .failed
  | .cancelled => some .cancelled
  | _ => none

/-- Common completion status across all three machine families. -/
def Machine.outcome : Machine → Option Press.Outcome
  | .press _ (.done o) => some o
  | .press _ _ => none
  | .drag _ s => phase s.phase
  | .hover s => phase s.phase

private def motion : Input → Option Drag.Input
  | .event _ e => some (.event e)
  | .tick _ => none
  | .cancel => some .cancel
  | .finish => some .finish

private def dragSignal (owned : Bool) (distance : Nat) (s : Drag.State)
    (o : Drag.Output) : Option Signal :=
  if o = .quiet then none
  else if owned then some (.drag none o)
  else if distance ^ 2 ≤ Press.distSq s.start s.current then
    match o with
    | .began p => some (.drag (some p) o)
    | .changed _ => some (.drag (some s.start) (.changed s.displacement))
    | .ended _ => some (.drag (some s.start) (.ended s.displacement))
    | _ => none
  else none

private def hoverSignal (owned : Bool) (o : Hover.Output) : Option Signal :=
  match o with
  | .quiet => none
  | .entered _ => some (.hover o)
  | _ => if owned then some (.hover o) else none

/-- Advance a contender, suppressing failures and tentative deltas before ownership. -/
def Machine.advance (m : Machine) (owned : Bool) (x : Input) : Machine × Option Signal :=
  match m with
  | .press c s =>
    let (t,r) := Press.step c s x
    (.press c t,r.map Signal.press)
  | .drag d s =>
    match motion x with
    | none => (m,none)
    | some i =>
      let (t,o) := Drag.step s i
      (.drag d t,dragSignal owned d t o)
  | .hover s =>
    match motion x with
    | none => (m,none)
    | some i =>
      let (t,o) := Hover.step s i
      (.hover t,hoverSignal owned o)

/-- The slot is assigned before any failed contender can drop out. -/
structure Bid where
  slot : Nat
  next : Machine
  signal : Option Signal

/-- Pending contenders in fixed declaration order. -/
def bids (ms : List Machine) (x : Input) : List Bid :=
  ms.mapIdx fun i m =>
    let (t,o) := m.advance false x
    ⟨i,t,o⟩

/-- Select at most one claim at the current input. -/
def choose (bs : List Bid) : Option Bid := bs.find? (fun b => b.signal.isSome)

/-- Complete the winner when its machine reaches a terminal phase. -/
def retain (i : Nat) (m : Machine) : State :=
  match m.outcome with
  | none => .owned i m
  | some o => .done (some i) o

private def race (bs : List Bid) : State × Option Delivery :=
  match choose bs with
  | some b => (retain b.slot b.next,b.signal.map (Delivery.mk b.slot))
  | none =>
    if bs.all (fun b => b.next.outcome.isSome) then
      let cancelled := bs.any (fun b => b.next.outcome == some .cancelled)
      (.done none (if cancelled then .cancelled else .failed),none)
    else (.racing (bs.map Bid.next),none)

/-- Explicit termination and window resets also close a waiting arena. -/
private def barrier : Input → Option Press.Outcome
  | .cancel => some .cancelled
  | .finish => some .failed
  | .event _ e => if e.raw.resets then some .cancelled else none
  | .tick _ => none

/-- One arbitration step. A live owner alone receives subsequent input, including
the final cancellation signal on an incomplete drag or hover. -/
def step (s : State) (x : Input) : State × Option Delivery :=
  match s with
  | .done i o => (.done i o,none)
  | .owned i m =>
    let (next,signal) := m.advance true x
    let st := if (barrier x).isSome then State.done (some i) .cancelled else retain i next
    (st,signal.map (Delivery.mk i))
  | .racing ms =>
    match barrier x with
    | some o => (.done none o,none)
    | none => race (bids ms x)

/-- Dispatch results in input order. -/
structure Trace where
  state : State
  outputs : Array Delivery := #[]
  deriving DecidableEq, Repr

/-- Append at most one dispatch to a trace. -/
def Trace.push (t : Trace) (x : Input) : Trace :=
  let (s,out) := step t.state x
  ⟨s,match out with | none => t.outputs | some o => t.outputs.push o⟩

/-- Run the supplied prefix without inserting a synthetic completion. -/
def run (rs : List Recognizer) (xs : List Input) : Trace :=
  xs.foldl Trace.push ⟨start rs,#[]⟩

@[simp] private theorem retain_winner (i : Nat) (m : Machine) :
    (retain i m).winner = some i := by
  unfold retain
  split <;> rfl

/-- No subsequent input can change a winner, including finish and cancellation. -/
theorem stable (s : State) (x : Input) (i : Nat) (h : s.winner = some i) :
    (step s x).1.winner = some i := by
  cases s with
  | racing => contradiction
  | done => exact h
  | owned j m =>
    simp [State.winner] at h
    subst j
    simp only [step]
    split
    · rfl
    · exact retain_winner ..

private theorem race_delivery (bs : List Bid) (d : Delivery)
    (h : (race bs).2 = some d) : (race bs).1.winner = some d.slot := by
  unfold race at *
  split at h
  · simp_all
    grind
  · split at h <;> contradiction

/-- Every visible output is tagged with the actual owner of the resulting state. -/
theorem delivery (s : State) (x : Input) (d : Delivery) (h : (step s x).2 = some d) :
    (step s x).1.winner = some d.slot := by
  cases s with
  | done => contradiction
  | racing ms =>
    simp only [step] at h ⊢
    split at h
    · contradiction
    · simp_all [race_delivery]
  | owned i m =>
    have hs := stable (.owned i m) x i rfl
    rw [hs]
    simp [step] at h
    grind

/-- All contenders terminate at end of stream. -/
theorem finish (s : State) : ∃ o, (step s .finish).1 = .done s.winner o := by
  cases s <;> simp [step,barrier,State.winner]

/-- All previously emitted signals still belong to the final winner. -/
theorem exclusive (rs : List Recognizer) (xs : List Input) :
    ∀ d ∈ (run rs xs).outputs, (run rs xs).state.winner = some d.slot := by
  have aux (t : Trace) (ht : ∀ d ∈ t.outputs, t.state.winner = some d.slot) :
      ∀ d ∈ (xs.foldl Trace.push t).outputs,
        (xs.foldl Trace.push t).state.winner = some d.slot := by
    induction xs generalizing t with
    | nil => exact ht
    | cons x xs ih =>
      apply ih
      intro d hd
      simp only [Trace.push] at hd ⊢
      split at hd
      · exact stable _ _ _ (ht _ hd)
      · rw [Array.mem_push] at hd
        rcases hd with hd | rfl
        · exact stable _ _ _ (ht _ hd)
        · exact delivery _ _ _ (by assumption)
  exact aux _ (by simp)

end LeanGtk.Gesture.Arena
