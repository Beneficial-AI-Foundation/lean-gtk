import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.X11.SourceHistory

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

/-! ## What an application can make a connection keep (review/PLAN.md §7b) -/

/-- PRIMARY SPEC
S-4, S-7. What the X11 host asks before it keeps the result of a turn or carries out any of it. The
turn is allowed exactly if the commands that it decided and the commands that still wait are together
at most `commands`, the text in them is at most `commandBytes` bytes, and no window has more than
`activations` live user activations. Otherwise the answer is a limit error that names an exceeded limit
with the size found. Nothing is dropped to make a turn fit. An application effect, a message and what a
function has captured count as one command and no bytes, because their size cannot be measured. -/
def turn_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε),
    (m.allow out = .ok () ↔
      m.waiting.length + out.records.size ≤ lim.commands ∧
      (m.waiting.map fun x => Commands.bytes x.2).sum +
        (out.records.toList.map fun r => Commands.bytes r.2.command).sum ≤ lim.commandBytes ∧
      ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w →
        w.host.route.activation.size ≤ lim.activations) ∧
    ∀ e, m.allow out = .error e → ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧
      lim.get kind < n ∧ (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations)

/-- PRIMARY SPEC
S-7. In every run of a connection, from an ordinary start, a start with an input method or a start with
a restricted profile, the commands of all windows that wait are at most `commands` and have at most
`commandBytes` bytes of text. So a program that issues commands faster than they can be carried out ends
with the error of `turn_admission` and does not fill the memory. The command in the clipboard slot is
one more. The bound is for a connection in use: after the connection is lost and after the last output
no turn is refused, so that the end cannot fail for a limit. -/
def window_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.inUse = true →
    ∀ m, t.runtime = some m → m.waiting.length ≤ lim.commands ∧
      (m.waiting.map fun x => Commands.bytes x.2).sum ≤ lim.commandBytes

/-- PRIMARY SPEC
S-7, V-9. In every such run each window remembers at most `activations` user activations, also if any
number of gestures come at one reading of the clock. `size` is the exact number of records. No
unexpired record is ever dropped for this: at the limit the turn is refused with an error. So the
statements about acceptance and expiry (`live_ledger_replay`, `window_mint_scope`) hold as they are. -/
def activation_ledger_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.inUse = true →
    ∀ m, t.runtime = some m → ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w →
      ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
        ∀ token time, w.host.route.activation.Recorded token time ↔ (token,time) ∈ records

/-- PRIMARY SPEC
S-7, C-0. A command that waits is tried again in order, and each try makes progress. What waits after a
try is the end of what waited before. If anything is left, its first command belongs to a live window
and either needs the clipboard slot, which is taken, or a table of its window that is full: `eventQueue`
jobs, `eventQueue` effects without an answer, or the timers. If the first command was not held up in
this way, at least one command left the queue. -/
def window_backlog_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (profile : Option Windows.Restricted.Profile)
    (m : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε),
    let next := (Windows.History.flushCommands profile m out).1
    next.waiting <:+ m.waiting ∧
    (∀ x, next.waiting.head? = some x → Windows.History.Held next x) ∧
    ∀ x, m.waiting.head? = some x → ¬ Windows.History.Held m x →
      next.waiting.length < m.waiting.length

/-- PRIMARY SPEC
S-7, C-2. The queue of answers from other threads. After any puts and takes in a run it has at most
`eventQueue` answers, and its stored size is exact. An answer that is accepted goes behind all others,
one that is refused leaves the queue as it was, and `take` gives the oldest. -/
def late_queue_bounded : Prop :=
  ∀ (ρ : Type) (lim : Limits) (steps : List (Option (EffectId × Option ρ))),
    let step := fun (q : Backend.LateQueue ρ lim) (x : Option (EffectId × Option ρ)) => match x with
      | some (id,reply) => (q.put id reply).toOption.getD q
      | none => q.take.2
    let q := steps.foldl step {phase := .running}
    q.size = q.contents.length ∧ q.contents.length ≤ lim.eventQueue ∧
    (∀ id reply, if q.contents.length < lim.eventQueue
      then ∃ next, q.put id reply = .ok next ∧ next.contents = q.contents ++ [(id,reply)]
      else q.put id reply = .error (.limitExceeded .eventQueue (q.contents.length + 1) lim.eventQueue)) ∧
    q.take.1 = q.contents.head? ∧ q.take.2.contents = q.contents.tail

/-- PRIMARY SPEC
S-7, C-2. The commands that wait for the bus service of the X11 loop, in every loop state of a run that
begins with an empty queue. While the service is within its budget they are at most `eventQueue`
commands with `displayReply` bytes. A batch that goes over it is still kept whole, because the answers to
its commands are made from the queue when the service ends. Then the queue is longer by at most the commands of that one batch, which
`turn_admission` limits, and no later batch adds to it. The next turn of the service is an error, and
with it the queue is gone. -/
def service_queue_bounded : Prop :=
  ∀ (β σ μ ε ρ : Type) (stop : Option Duration) (initial current : Driver.XHost.Batch β σ μ ε ρ),
    (∀ b, initial.loop.service = some b → b.queue = #[] ∧ b.excess = none ∧ b.cost = 0) →
    Driver.XHost.Batch.Reached stop initial current →
    (∀ host b, Driver.XHost.Source.Held stop current host → host.service = some b →
      (b.excess = none → b.queue.size ≤ Limits.default.eventQueue ∧
        b.cost ≤ Limits.default.displayReply) ∧
      ∀ e x out ready time, b.excess = some e →
        host.work x out ready time = .error e ∧ (host.failed e).service = none) ∧
    ∀ n time sent old,
      current.loop.sent current.out n stop time current.display.critical = .ok sent →
      current.loop.service = some old →
      ∃ next, sent.service = some next ∧ next.queue.size ≤ old.queue.size + if old.excess.isSome then 0
        else (current.out.outputs.toList.flatMap (·.records.toList)).length

end LeanGtk.Spec
