import LeanGtk.Backend.X11.Multi

/-! # Capacity of X11 window input (Plan.md §4.1 S-7, review/PLAN.md §7a) -/

namespace LeanGtk.Spec
open X11.Multi

/-- PRIMARY SPEC
S-7. Both forms of X11 connection setup start with no waiting application
inputs, including after the driver configures shared memory, frame pacing
and pointer sampling. This measures input count, independent of message size. -/
def multi_input_initial : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : X11.Backend.Config μ lim)
    name data mode now (s : State σ μ ε ρ lim) (out : Output μ ε),
    (start p cfg name data mode now = .ok (s,out) ∨
      ∃ address uid timeout,
        startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) →
    s.waiting = [] ∧ ∀ shared paced latched,
      let t := ((s.share shared).pace paced).latch latched
      t.waiting = [] ∧ t.waiting.length ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7. X11 admission counts each input in a key batch. A closing queue or an
empty offer leaves the state alone. Otherwise it appends all inputs in order
up to and including the event limit, or reports the exact excess request.
Successful admission preserves the limit when the queue was within it. -/
def multi_input_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ)),
    let all := s.waiting ++ xs.flatMap Queued.inputs
    (if xs.isEmpty || s.closing then s.Admission xs (.ok s)
     else if all.length ≤ lim.eventQueue then ∃ t, s.Admission xs (.ok t) ∧ t.waiting = all
     else s.Admission xs (.error (.limitExceeded .eventQueue all.length lim.eventQueue))) ∧
    ∀ t, s.waiting.length ≤ lim.eventQueue → s.Admission xs (.ok t) →
      t.waiting.length ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7. At the end of every finite sequence of successful X11 steps from
ordinary or input-method startup, at most eventQueue application inputs
are waiting across all windows. Each event of a pending key batch counts
separately. This holds with or without the driver's startup switches.
The bound counts inputs and does not constrain their payload sizes. -/
def multi_pending_input_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : X11.Backend.Config μ lim)
    name data mode now (s : State σ μ ε ρ lim) (out : Output μ ε),
    (start p cfg name data mode now = .ok (s,out) ∨
      ∃ address uid timeout,
        startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) →
    ∀ initial reports final,
      (initial = s ∨ ∃ shared paced latched,
        initial = ((s.share shared).pace paced).latch latched) →
      Turns initial reports final → final.waiting.length ≤ lim.eventQueue

end LeanGtk.Spec
