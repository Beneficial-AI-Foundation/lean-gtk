import LeanGtk.Backend.LateQueue
import Std.Sync.Mutex

/-! # Answers from other threads (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6)

A `Late` carries answers from any thread to the loop of one run. A driver lends it a way to wake
its loop (`Late.serve`), and its loop fetches the answers with `Late.take`. The type does not say
how the loop is woken: X11 writes a byte to a socket pair, other systems call their own function
(`Late.within Win.wake`, `Late.within Mac.wake`).

**No answer is overlooked.** `answer` queues first and wakes after that. A loop must do it the other
way round: note the wake-up first, then `take` until there is nothing, and only then block. An
answer after the last `take` then finds the loop awake or ends its wait. One wake-up can stand
for many answers, so `wake` need not count, and a wake-up that is already pending is enough.

**The end.** `answer` wakes the loop inside the mutex, and `serve` closes the queue under the same
mutex before it returns. So `wake` never runs after `serve`, and what it uses (a descriptor) can be
closed then.
-/

namespace LeanGtk.Driver
open Backend

private structure Late.Shared (ρ : Type) where
  queue : LateQueue ρ .default := {}
  wake : IO Unit := pure ()

/-- Answers to effects from other threads, for one run. Make it before the run, and give it to
`Driver.run` with a handler that may say `.later` (`LateEffects`).

It serves one run, because effect ids start again in the next one. A second run with the same
value, at the same time or afterwards, throws before it opens anything, also if the first one
could not start. -/
structure Late (ρ : Type) where private mk ::
  private shared : Std.Mutex (Late.Shared ρ)

/-- Make the queue for one run. -/
def Late.new {ρ : Type} : BaseIO (Late ρ) := return ⟨← Std.Mutex.new {}⟩

/-- Answer an effect that the handler left with `.later`: with a reply, or with `none` to finish it
without a message. Call it from any thread or task, also before the handler has returned. It does
not wait for the loop and never throws.

`.ok` means that the answer is on its way to the loop. The loop refuses an answer for an id that
does not wait (unknown, answered before, its window closed) and counts it in `Stats.refused`.

`.error` means that the answer was dropped here and nothing was counted:
* `.notFound`: no run is in progress, because it has not begun or has ended.
* `.limitExceeded`: `Limits.eventQueue` (4096) answers already wait for the loop. The effect still
  waits, so the same answer can be given again later. -/
def Late.answer {ρ : Type} (late : Late ρ) (id : EffectId) (reply : Option ρ) :
    BaseIO (Result Unit) := late.shared.atomically do
  let s ← get
  match s.queue.put id reply with
  | .error e => return .error e
  | .ok queue =>
    set {s with queue}
    discard (s.wake.toBaseIO : BaseIO _)
    return .ok ()

/-- For a driver: the oldest answer that waits, once. Returns immediately. -/
def Late.take {ρ : Type} (late : Late ρ) : BaseIO (Option (EffectId × Option ρ)) :=
  late.shared.atomically do
    modifyGet fun s =>
      let (found,queue) := s.queue.take
      (found,{s with queue})

/-- For a driver: accept answers during `use`. `wake` runs on the thread that answers and must end
the present or the next wait of the loop. It must not block and must not use this `Late`; what it
throws is ignored. Throws if this `Late` has served a run. -/
def Late.serve {ρ α : Type} (late : Late ρ) (wake : IO Unit) (use : IO α) : IO α := do
  let begun : Result Unit ← late.shared.atomically do
    match (← get).queue.start with
    | .error e => return .error e
    | .ok queue => set ({queue,wake} : Late.Shared ρ); return .ok ()
  IO.ofExcept begun
  try use finally late.shared.atomically do
    modify fun s => {queue := s.queue.stop}

/-- What a run needs to answer effects later. The handler runs in the loop, like the ordinary effect
handler and in place of it, and must not wait. After `.later` the program gets the message when
`late.answer` is called with the same id. Fill it as `some ⟨late,fun id e => …⟩`. -/
structure LateEffects (ε ρ : Type) where
  late : Late ρ
  handler : EffectId → ε → IO (Jobs.Answer ρ)

/-- For a driver: run its loop, which `wake` wakes for late answers as in `Late.serve`. Without late
effects nothing is added to the loop. -/
def Late.within {ε ρ α : Type} (wake : IO Unit) (late : Option (LateEffects ε ρ)) (use : IO α) : IO α :=
  match late with
  | none => use
  | some l => l.late.serve wake use

end LeanGtk.Driver
