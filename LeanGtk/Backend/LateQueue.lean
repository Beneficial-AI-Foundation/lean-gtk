import LeanGtk.Backend.Jobs

/-! # Answers on their way to a loop (Plan.md §3.4, §4.11 C-2, §4.14 S-7; docs/requests-plan.md §5.6)

The rules of `Driver.Late`, without threads: a FIFO queue with a limit that serves one run. The
driver keeps it under a mutex. It knows nothing of how a loop is woken, so every backend can use it.

One run only: effect ids start again in each run, so an answer meant for the first run could
otherwise reach an effect of the second one.

`LateEar` is the other side, for a loop whose native wait another thread can end but cannot say why.
Such a loop asks for late answers after every wait.
-/

namespace LeanGtk.Backend

/-- Where the queue is in its life. -/
inductive LatePhase where
  | unused | running | ended
  deriving DecidableEq, Repr

/-- Answers of other threads that the loop has not fetched, oldest first in `front`, then newest
first in `back`. -/
structure LateQueue (ρ : Type) (lim : Limits) where
  phase : LatePhase := .unused
  front : List (EffectId × Option ρ) := []
  back : List (EffectId × Option ρ) := []
  size : Nat := 0

namespace LateQueue
variable {ρ : Type} {lim : Limits}

/-- The waiting answers, oldest first. -/
def contents (q : LateQueue ρ lim) : List (EffectId × Option ρ) := q.front ++ q.back.reverse

/-- Begin the only run. -/
def start (q : LateQueue ρ lim) : Result (LateQueue ρ lim) :=
  match q.phase with
  | .unused => .ok {phase := .running}
  | .running | .ended => .error (.invalidArgument "late answers serve one run only")

/-- End the run and drop what waits. -/
def stop (_ : LateQueue ρ lim) : LateQueue ρ lim := {phase := .ended}

/-- Add an answer. Refused outside the run, and at `Limits.eventQueue` waiting answers. -/
def put (q : LateQueue ρ lim) (id : EffectId) (reply : Option ρ) : Result (LateQueue ρ lim) := do
  if q.phase != .running then throw (.notFound "run that takes late answers")
  lim.check .eventQueue (q.size + 1)
  return {q with back := (id,reply) :: q.back,size := q.size + 1}

/-- Take the oldest answer. -/
def take (q : LateQueue ρ lim) : Option (EffectId × Option ρ) × LateQueue ρ lim :=
  match q.front with
  | x :: rest => (some x,{q with front := rest,size := q.size - 1})
  | [] => match q.back.reverse with
    | [] => (none,q)
    | x :: rest => (some x,{q with front := rest,back := [],size := q.size - 1})

end LateQueue

/-- What a loop knows about late answers between two waits. The host puts an answer into its queue
first and ends the wait after that. The loop marks itself with `heard` after a wait, asks once, and
blocks only when it is `asleep`. So an answer after the last question ends the wait that follows. -/
inductive LateEar where
  /-- Nothing to ask. The loop may block. -/
  | asleep
  /-- A wait has ended: ask for one answer before the next one. -/
  | woken
  /-- There was an answer, and there may be more. Only look for input, without blocking, and ask
  again. So many answers do not keep the loop from its other work. -/
  | more
  deriving DecidableEq, Repr

/-- After a wait. `asks` tells whether the host has late answers at all. -/
def LateEar.heard (ear : LateEar) (asks : Bool) : LateEar := if asks then .woken else ear

/-- After a question. `more` tells whether there was an answer, accepted or refused. -/
def LateEar.asked (more : Bool) : LateEar := if more then .more else .asleep

end LeanGtk.Backend
