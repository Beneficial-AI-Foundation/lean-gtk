import LeanGtk.Backend.Mac.TransferHistory
import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Win.TransferHistory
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

/-! ## The same for the loops of one window (review/PLAN.md §7b)

Wayland, Win32 and AppKit run `App/Runtime` for one window. `State.deferred` are the commands that wait in it,
`State.inUse` says that the native window or connection is there and the last output has not been made, and
`State.lost` that the window or connection is gone. -/

/-- PRIMARY SPEC
S-4, S-7. What the hosts of one window ask before they keep the result of a turn or carry out any of it. The
turn is allowed exactly if the commands that it decided and the commands that still wait are together
at most `commands`, the text in them is at most `commandBytes` bytes, and the window has at most
`activations` live user activations. Otherwise the answer is a limit error that names an exceeded limit
with the size found. This is `turn_admission` for one window, and what has no size there has none here. The
load that the host carries beside the queue is the load of the queue: there is only one value for it. -/
def native_turn_admission : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (s : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (weight : Runtime.Weight out.retryCommands),
    weight.val = .of out.retryCommands ∧
    (Runtime.allow s out weight = .ok () ↔
      out.retryCommands.length + out.records.length ≤ lim.commands ∧
      (out.retryCommands.map Commands.bytes).sum +
        (out.records.map fun r => Commands.bytes r.command).sum ≤ lim.commandBytes ∧
      s.host.route.activation.size ≤ lim.activations) ∧
    ∀ e, Runtime.allow s out weight = .error e → ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧
      lim.get kind < n ∧ (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations)

/-- PRIMARY SPEC
S-7. Where the three hosts ask. `Turned` is the end of a turn in the code, with any result of the runtime.
`Settled` is the same without the check. A turn over a limit is an error, and nothing of it is kept or handed to
the driver. A turn within the limits goes on as if there were no check, so a program that stays within them never
meets it. Two turns are not checked, so that no end fails for a limit: the one with the last output, and
every turn after the native window or the connection is gone. -/
def native_turn_checked : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε),
    (∀ (s : Wayland.Backend.State σ μ ε ρ lim) result, Wayland.Backend.Turned s rt out result ↔
      if out.exit = none ∧ s.lost = false then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Wayland.Backend.Settled s rt out result
      else Wayland.Backend.Settled s rt out result) ∧
    (∀ (s : Win.Backend.State σ μ ε ρ lim) result, Win.Backend.History.Turned s rt out result ↔
      if out.exit = none ∧ s.lost = false then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Win.Backend.History.Settled s rt out result
      else Win.Backend.History.Settled s rt out result) ∧
    ∀ (s : Mac.Backend.State σ μ ε ρ lim) result, Mac.Backend.Turned s rt out result ↔
      if out.exit = none ∧ s.lost = false then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Mac.Backend.Settled s rt out result
      else Mac.Backend.Settled s rt out result

/-- What the three loops can reach from their real start: the state of the window in the loop, whatever the
system, the jobs and the clock have answered. -/
inductive NativeWindow {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) :
    (inUse : Bool) → Runtime.State σ μ lim → List (Cmd μ ε) → Prop where
  | wayland {τ δ : Type} {cfg mode} {s : Wayland.Loop.State σ μ ε ρ τ δ lim} {desk rt}
      (run : Wayland.Loop.History p cfg mode s desk) (started : s.program.runtime = some rt) :
      NativeWindow p s.program.inUse rt s.program.deferred
  | win {τ ω : Type} {cfg mode} {driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ} {initial past}
      {s : Win.Loop.State σ μ ε ρ τ lim} {w b}
      (run : Win.Loop.Transfer.Steps p cfg mode driver initial past s w) (opened : s.backend? = some b) :
      NativeWindow p b.inUse b.runtime b.deferred
  | mac {τ : Type} {cfg mode services} {s : Mac.Loop.State σ μ ε ρ τ lim} {b}
      (run : Mac.Loop.Dispatch.Reachable p cfg mode services s) (opened : s.program = some b) :
      NativeWindow p b.inUse b.runtime b.deferred

/-- PRIMARY SPEC
S-7. In every state that the loop of Wayland, Win32 or AppKit reaches from its start, the commands that wait are at
most `commands` and have at most `commandBytes` bytes of text, as long as the window is in use. So a program
that issues commands faster than they can be carried out ends with the error of `native_turn_admission` and does
not fill the memory. -/
def native_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting,
    NativeWindow p true rt waiting →
    waiting.length ≤ lim.commands ∧ (waiting.map Commands.bytes).sum ≤ lim.commandBytes

/-- PRIMARY SPEC
S-7, V-9. In every such state the window remembers at most `activations` user activations, also if any number of
gestures come at one reading of the clock. No unexpired record is dropped for this. -/
def native_activation_ledger_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting,
    NativeWindow p true rt waiting →
    ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
      ∀ token time, rt.host.route.activation.Recorded token time ↔ (token,time) ∈ records

/-- PRIMARY SPEC
S-7, C-0. In every run of the three hosts, a turn moves the queue as `Runtime.Native.Feed.Moves` says. What
waited is tried again in order, and then the commands that the program adds. What waits afterwards is the end of
that, and its first command found its table full: `eventQueue` jobs, `eventQueue` effects without an answer,
or the timers. If the first command that waited had a place, at least one was decided. On Wayland a frame
of the protocol without news for the program leaves the queue alone. -/
def native_backlog_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ),
    (∀ cfg time calls (r next : Wayland.Backend.State σ μ ε ρ lim × Backend.Output μ ε) op rt,
      Wayland.Backend.History.Execution p cfg mode time calls (.ok r) → r.1.runtime = some rt →
      Wayland.Backend.History.Call.invoke r.1 op = .ok next →
      (next.2.outputs = #[] ∧ next.1.deferred = r.1.deferred) ∨
      ∃ b : Wayland.Backend.History.Budget μ ρ,
        b.feed.Moves mode p (b.prior rt) r.1.deferred next.1.deferred) ∧
    (∀ cfg epoch bytes ops (r next : Win.Backend.State σ μ ε ρ lim × Backend.Output μ ε) op,
      Win.Backend.History.Execution p cfg mode epoch bytes ops (.ok r) →
      Win.Backend.History.Operation.run r.1 op = .ok next →
      ∃ b i, Win.Backend.History.Admitted r.1 op b i ∧
        (Runtime.Native.Feed.input i).Moves mode p b.runtime r.1.deferred next.1.deferred) ∧
    ∀ cfg now services (s : Mac.Backend.State σ μ ε ρ lim) log (call : Mac.Backend.Call μ ρ) next,
      Mac.Backend.Calls p cfg mode now services s log → call.perform s = .ok next →
      ∃ prior i, call.enters s prior i ∧
        (Runtime.Native.Feed.input i).Moves mode p prior s.deferred next.1.deferred

/-- PRIMARY SPEC
S-7. In every state that the loop of Win32 reaches from its start, at most `eventQueue` messages wait for the
program: the texts of its reads of the clipboard and the ends of its dialogs. A dialog that is shown counts as
one, because its end will need a place. A program that asks for more at every answer ends with a limit error. -/
def win_messages_bounded : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (p : Program σ μ ε ρ) cfg mode
    (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) initial past (s : Win.Loop.State σ μ ε ρ τ lim) w,
    Win.Loop.Transfer.Steps p cfg mode driver initial past s w →
    s.answers.length + (if s.asked.isSome then 1 else 0) ≤ lim.eventQueue

end LeanGtk.Spec
