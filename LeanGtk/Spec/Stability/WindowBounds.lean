import LeanGtk.App.EmbedHistory
import LeanGtk.App.NativeHistory
import LeanGtk.Backend.HeadlessHistory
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
The bound counts inputs and does not constrain their payload sizes. For a
start with a restricted profile, also with a grant for each clipboard transfer,
the same number is a part of `x11_total_bounded`. -/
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
at most `commands`, the text in them is at most `commandBytes` bytes, no window has more than
`activations` live user activations, the messages of all windows that found no room in their queues are at most
`nodes`, and no list of subscriptions has a total over `nodes` (`subscription_total`). Otherwise the answer
is a limit error that names an exceeded limit
with the size found. Nothing is dropped to make a turn fit. An application effect, a message and what a
function has captured count as one command and no bytes, because their size cannot be measured. -/
def turn_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε),
    (m.allow out = .ok () ↔
      m.waiting.length + out.records.size ≤ lim.commands ∧
      (m.waiting.map fun x => Commands.bytes x.2).sum +
        (out.records.toList.map fun r => Commands.bytes r.2.command).sum ≤ lim.commandBytes ∧
      (∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w →
        w.host.route.activation.size ≤ lim.activations) ∧
      (m.todo.map fun x => x.2.unread.length).sum ≤ lim.nodes ∧
      Sub.total m.state.subscriptions ≤ lim.nodes ∧
      ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w → Sub.total w.subscriptions ≤ lim.nodes) ∧
    ∀ e, m.allow out = .error e → ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧
      lim.get kind < n ∧ (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes)

/-- PRIMARY SPEC
S-7. In every run of a connection, from an ordinary start, a start with an input method or a start with
a restricted profile, the commands of all windows that wait are at most `commands` and have at most
`commandBytes` bytes of text. So a program that issues commands faster than they can be carried out ends
with the error of `turn_admission` and does not fill the memory. The command in the clipboard slot is
one more. The bound holds while the program runs, also after the connection is lost. Only the last output is not
refused, so that the end cannot fail for a limit, and no turn follows it. -/
def window_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.running = true →
    ∀ m, t.runtime = some m → m.waiting.length ≤ lim.commands ∧
      (m.waiting.map fun x => Commands.bytes x.2).sum ≤ lim.commandBytes

/-- PRIMARY SPEC
S-7, V-9. In every such run each window remembers at most `activations` user activations, also if any
number of gestures come at one reading of the clock. `size` is the exact number of records. No
unexpired record is ever dropped for this: at the limit the turn is refused with an error. So the
statements about acceptance and expiry (`live_ledger_replay`, `window_mint_scope`) hold as they are. -/
def activation_ledger_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.running = true →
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
its commands are made from the queue when the service ends. Then the queue is longer by at most the commands
of that one batch, which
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
`State.running` says that the last output has not been made. A program whose window or connection is gone still runs,
until its last effects are out. -/

/-- PRIMARY SPEC
S-4, S-7. What the hosts of one window ask before they keep the result of a turn or carry out any of it. The
turn is allowed exactly if the commands that it decided and the commands that still wait are together
at most `commands`, the text in them is at most `commandBytes` bytes, the window has at most
`activations` live user activations, at most `nodes` messages found no room in the queue, and the total of the
subscriptions is at most `nodes`. Otherwise the answer is a limit error that names an exceeded limit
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
      s.host.route.activation.size ≤ lim.activations ∧
      out.retry.length ≤ lim.nodes ∧ Sub.total s.subscriptions ≤ lim.nodes) ∧
    ∀ e, Runtime.allow s out weight = .error e → ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧
      lim.get kind < n ∧ (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes)

/-- PRIMARY SPEC
S-7. Where the three hosts ask. `Turned` is the end of a turn in the code, with any result of the runtime.
`Settled` is the same without the check. A turn over a limit is an error, and nothing of it is kept or handed to
the driver. A turn within the limits goes on as if there were no check, so a program that stays within them never
meets it, and its last effects are carried out also after the window or the connection is gone. One turn is not checked,
so that no end fails for a limit: the one with the last output. -/
def native_turn_checked : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε),
    (∀ (s : Wayland.Backend.State σ μ ε ρ lim) result, Wayland.Backend.Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Wayland.Backend.Settled s rt out result
      else Wayland.Backend.Settled s rt out result) ∧
    (∀ (s : Win.Backend.State σ μ ε ρ lim) result, Win.Backend.History.Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Win.Backend.History.Settled s rt out result
      else Win.Backend.History.Settled s rt out result) ∧
    ∀ (s : Mac.Backend.State σ μ ε ρ lim) result, Mac.Backend.Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Mac.Backend.Settled s rt out result
      else Mac.Backend.Settled s rt out result

/-- PRIMARY SPEC
S-7. Where the host of X11 asks: as `native_turn_checked`, for the machine of all windows. So the last
turns of a program that stays within the limits are what they would be without the question, also after the
connection is
lost. Only the last output is not asked. -/
def x11_turn_checked : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) result, Kept.Turned s rt out result ↔
      if out.exit = none then
        (∃ why, rt.allow out = .error why ∧ result = .error why) ∨ rt.allow out = .ok () ∧ Kept.Settled s rt out result
      else Kept.Settled s rt out result

/-- PRIMARY SPEC
S-7. The last output is the last turn of the program. On X11 every later step only finishes the connection and hands
out no output of the program. On Wayland, Win32 and AppKit a later step is an error. So the one turn that no
limit checks
cannot be followed by another one. -/
def last_output_final : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits),
    (∀ (s t : State σ μ ε ρ lim) i out, s.running = false → step s i = .ok (t,out) →
      t.running = false ∧ out.outputs = #[]) ∧
    (∀ (s : Wayland.Backend.State σ μ ε ρ lim) i, s.running = false → ∃ e, Wayland.Backend.step s i = .error e) ∧
    (∀ (s : Win.Backend.State σ μ ε ρ lim) i, s.running = false → ∃ e, Win.Backend.step s i = .error e) ∧
    ∀ (s : Mac.Backend.State σ μ ε ρ lim) i, s.running = false → ∃ e, Mac.Backend.step s i = .error e

/-- What the three loops can reach from their real start: the state of the window in the loop, the commands that
wait and the messages that found no room in the queue, whatever the system, the jobs and the clock have
answered. -/
inductive NativeWindow {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) :
    (running : Bool) → Runtime.State σ μ lim → List (Cmd μ ε) → List (Host.Pending μ) → Prop where
  | wayland {τ δ : Type} {cfg mode} {s : Wayland.Loop.State σ μ ε ρ τ δ lim} {desk rt}
      (run : Wayland.Loop.History p cfg mode s desk) (started : s.program.runtime = some rt) :
      NativeWindow p s.program.running rt s.program.deferred s.program.leftover
  | win {τ ω : Type} {cfg mode} {driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ} {initial past}
      {s : Win.Loop.State σ μ ε ρ τ lim} {w b}
      (run : Win.Loop.Transfer.Steps p cfg mode driver initial past s w) (opened : s.backend? = some b) :
      NativeWindow p b.running b.runtime b.deferred b.leftover
  | mac {τ : Type} {cfg mode services} {s : Mac.Loop.State σ μ ε ρ τ lim} {b}
      (run : Mac.Loop.Dispatch.Reachable p cfg mode services s) (opened : s.program = some b) :
      NativeWindow p b.running b.runtime b.deferred b.leftover

/-- PRIMARY SPEC
S-7. In every state that the loop of Wayland, Win32 or AppKit reaches from its start, the commands that wait are at
most `commands` and have at most `commandBytes` bytes of text, as long as the program runs. So a program
that issues commands faster than they can be carried out ends with the error of `native_turn_admission` and does
not fill the memory. -/
def native_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p true rt waiting left →
    waiting.length ≤ lim.commands ∧ (waiting.map Commands.bytes).sum ≤ lim.commandBytes

/-- PRIMARY SPEC
S-7, V-9. In every such state the window remembers at most `activations` user activations, also if any number of
gestures come at one reading of the clock. No unexpired record is dropped for this. -/
def native_activation_ledger_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p true rt waiting left →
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

/-- PRIMARY SPEC
S-7. The pastes into text fields that the host does not know yet, in every run of a program with several windows,
ordinary or with a restricted profile, and so in every connection to X11 that has no scope for the clipboard.
Each window has at most one. After a finished turn they all belong to open windows, so there are no more than
open windows, also while a command waits for a long time and windows come and go. On X11 at
most one transfer is under way. The machine has one place for it, and the others wait. -/
def field_pastes_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) entries,
    ((∃ cfg serialize, Windows.History.Run profile p cfg mode serialize m entries) ∨
      ∃ negotiated, X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries) →
    (m.pastes.map (·.1)).Nodup ∧
    (m.busy = false → ∀ x ∈ m.pastes, m.state.roster.live x.1 = true)

/-! ## The hosts that a caller drives -/

/-- The questions of `native_turn_admission` for one window, with the end as the exception: a turn with the exit
code is not refused. -/
def Permitted {σ μ ε : Type} {lim : Limits} (s : Runtime.State σ μ lim) (out : HostOutput μ ε) : Prop :=
  out.exit = none →
    out.retryCommands.length + out.records.length ≤ lim.commands ∧
    (out.retryCommands.map Commands.bytes).sum +
      (out.records.map fun r => Commands.bytes r.command).sum ≤ lim.commandBytes ∧
    s.host.route.activation.size ≤ lim.activations ∧
    out.retry.length ≤ lim.nodes ∧ Sub.total s.subscriptions ≤ lim.nodes

/-- A limit error that names an exceeded limit of the program with the size found. -/
def LimitRefusal (lim : Limits) (e : Error) : Prop :=
  ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧ lim.get kind < n ∧
    (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes)

/-- PRIMARY SPEC
S-4, S-7. What an embedded session asks before it keeps a turn or hands anything to its host. The first clause is
about any session and any input in the right order. The step succeeds exactly if the commands that the turn
decided and those that still wait are at most `commands` with at most `commandBytes` bytes of text, and the
window has at most `activations` live user activations. The messages that found no room and the total of the
subscriptions are at most `nodes` each. Otherwise it is a limit error, and the host has
only the session of before. The turn with the exit code is not refused, and every other turn is asked, also
after the window
is gone. The second
clause is the same for `startChecked`, which otherwise gives the result of `start`. -/
def embed_step_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits),
    (∀ (s : Embed.Session σ μ ε ρ lim) input next, s.select input = .ok next →
      let turn := Runtime.step s.program s.state next s.deferred
      ((∃ result, s.step input = .ok result) ↔ Permitted turn.1 turn.2) ∧
      ∀ e, s.step input = .error e → LimitRefusal lim e) ∧
    ∀ (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) model commands,
      let turn := Runtime.startOwned p cfg model commands
      (Embed.startChecked p cfg model commands = .ok (Embed.start p cfg model commands) ↔
        Permitted turn.1 turn.2) ∧
      ∀ r, Embed.startChecked p cfg model commands = r → match r with
        | .ok result => result = Embed.start p cfg model commands
        | .error e => LimitRefusal lim e

/-- PRIMARY SPEC
S-7, V-9. In every run of an embedded session, whatever its host calls and also with refused calls between, the
session keeps at most `commands` commands with at most `commandBytes` bytes of text and at most `activations`
user activations, until the exit code. The run began with `startChecked`, or at least one step after a plain `start`
was accepted. A plain `start` has no answer to give, so before that step the session has what the start
commands made. -/
def embed_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) model commands
    (s : Embed.Session σ μ ε ρ lim) log,
    Embed.Calls p cfg model commands s log → s.ended = false →
    ((∃ turn, Embed.startChecked p cfg model commands = .ok turn) ∨ ∃ input batch, (some input,.ok batch) ∈ log) →
    s.deferred.length ≤ lim.commands ∧ (s.deferred.map Commands.bytes).sum ≤ lim.commandBytes ∧
    ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
      ∀ token time, s.state.host.route.activation.Recorded token time ↔ (token,time) ∈ records

/-- PRIMARY SPEC
S-7, C-0. A step of an embedded session moves its queue as `Runtime.Native.Feed.Moves` says: what waited is
tried again in order, and then the commands that the program adds. And ordinary runs are not refused. A
step succeeds if the commands that waited and the new ones are together fewer than `commands`, with at most
`commandBytes` bytes of text, and after it the window has at most `activations` live user activations, at most
`nodes` messages that found no room, and subscriptions with a total of at most `nodes`. -/
def embed_backlog_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Embed.Session σ μ ε ρ lim) input next,
    s.select input = .ok next →
    let feed := Runtime.Native.Feed.input next
    let fresh := feed.fresh .ordinary s.program s.state
    (∀ after batch, s.step input = .ok (after,batch) →
      feed.Moves .ordinary s.program s.state s.deferred after.deferred) ∧
    (s.deferred.length + fresh.length < lim.commands →
      ((s.deferred ++ fresh).map Commands.bytes).sum ≤ lim.commandBytes →
      (Runtime.step s.program s.state next s.deferred).1.host.route.activation.size ≤ lim.activations →
      (Runtime.step s.program s.state next s.deferred).2.retry.length ≤ lim.nodes →
      Sub.total (Runtime.step s.program s.state next s.deferred).1.subscriptions ≤ lim.nodes →
      ∃ after batch, s.step input = .ok (after,batch))

/-- PRIMARY SPEC
S-4, S-7. Why a round without a display fails, for one window and for several. The input was not
possible (several windows only), or there was work left after `eventQueue` more budgets, or the limits refused
the turn of a budget of this round, as `native_turn_admission` and `turn_admission` say. So a round whose
budgets all stay within the limits is never refused by them. The caller still has the machine of before. -/
def headless_admission : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (e : Error),
    (∀ (m : Headless.Machine σ μ ε lim) (input : HostInput μ ρ),
      Headless.send p m input mode = .error e →
      ∃ tail final, Headless.Tail p mode (Runtime.stepWith mode p m.state input m.pending) tail final ∧
        tail.length ≤ lim.eventQueue ∧
        (e = Headless.exhausted lim ∧ tail.length = lim.eventQueue ∧
            (Runtime.continuation (ρ := ρ) final.1 final.2).isSome = true ∨
          Runtime.allow final.1 final.2 = .error e ∧ LimitRefusal lim e)) ∧
    ∀ (r : Headless.Multi.Round σ μ ε ρ lim) input, Headless.Multi.send p r input mode = .error e →
      Windows.step p r.machine input mode = .error e ∨
      ∃ first out tail final, Windows.step p r.machine input mode = .ok (first,out) ∧
        Headless.Multi.Tail p mode first tail final ∧ tail.length ≤ lim.eventQueue ∧
        (e = Headless.exhausted lim ∧ tail.length = lim.eventQueue ∧ final.busy = true ∨
          final.allow (Headless.Multi.latest out tail) = .error e ∧ LimitRefusal lim e)

/-- PRIMARY SPEC
S-7, V-9. In every script without a display, for one window and for several, a machine that the script gets
keeps at most `commands` commands with at most `commandBytes` bytes of text, and each window at most
`activations` user activations, until the exit code, also after the loss of the only window or of the
connection. The script uses the public calls and does not edit the machine. -/
def headless_backlog_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ),
    (∀ cfg mode (m : Headless.Machine σ μ ε lim), Headless.Calls p cfg mode (.ok m) → m.ended = false →
      m.pending.length ≤ lim.commands ∧ (m.pending.map Commands.bytes).sum ≤ lim.commandBytes ∧
      ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
        ∀ token time, m.state.host.route.activation.Recorded token time ↔ (token,time) ∈ records) ∧
    ∀ r : Headless.Multi.Round σ μ ε ρ lim, Headless.Multi.Calls p (.ok r) → r.ended = false →
      r.machine.waiting.length ≤ lim.commands ∧
      (r.machine.waiting.map fun x => Commands.bytes x.2).sum ≤ lim.commandBytes ∧
      ∀ (o : WindowRoster.Owner) w, r.machine.state.windows[o]? = some w →
        ∃ records : List (UserActivation × Instant), records.length ≤ lim.activations ∧
          ∀ token time, w.host.route.activation.Recorded token time ↔ (token,time) ∈ records

end LeanGtk.Spec
