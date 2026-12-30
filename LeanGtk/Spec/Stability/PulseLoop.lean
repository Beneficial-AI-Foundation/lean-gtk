import LeanGtk.Backend.Pulse.Loop

/-!
# The session loop of the sound server (Plan.md §4.15 M-10, M-7, M-8, §5.10)

`Pulse.Loop.State` decides for the driver: `State.step` takes one event with a reading of the
driver's clock and gives the operations to carry out, and `State.plan` says what to wait for and
how long. These statements look at it from outside, through its record (`Pulse.Loop.History`):
`ops` is all the driver was told to do, `written` the bytes the socket took since it was last
opened, and `fed` the inputs the playback machine inside got (`Pulse.Playback`).

`Parts.LoopReached lim h` says that `h` is the record of a session that was opened by
`State.start` and then got any events whatever with any clock readings. So the clock may jump or
go back, the server may send anything, and the driver may even report what cannot be, such as a
connection nobody asked for.

`State.step` is a function without partial cases, so every event has an outcome.
-/

namespace LeanGtk.Spec
open Pulse Pulse.Loop
open Audio (StreamId StreamKey)

namespace Parts

/-- `h` is the record of a session loop that was opened and then got any events. -/
def LoopReached (lim : Limits) (h : History lim) : Prop :=
  ∃ (config : Config) (reads : List (Option ByteArray)) (opened : Nat) (s : State lim)
    (events : List (Nat × Event)),
    State.start lim config reads opened = .ok s ∧ h = History.run { state := s } events

/-- The operation to connect. -/
def isConnect : Op → Bool
  | .connect _ => true
  | _ => false

/-- The operation that tells of the loss of the server. -/
def isLost : Op → Bool
  | .lost _ => true
  | _ => false

/-- The operation that tells of the end. -/
def isEnded : Op → Bool
  | .ended => true
  | _ => false

/-- The app's request in an event. -/
def requestOf : Event → Option Audio.Request
  | .request r => some r
  | _ => none

end Parts
open Parts

/-! ## The machine inside -/

/-- PRIMARY SPEC
M-7, M-8: the loop drives the playback machine and adds nothing to it. After any events, the
streams and the client are those of a `Playback.State` that was opened by `Playback.State.start`
and got the inputs `fed`, so everything proved of that machine (`pulse_stream_credit`,
`pulse_stream_lifetime`, `pulse_stream_sends_session_bytes` and the others) holds here. Among
these inputs the app's requests are passed on faithfully: in each turn exactly the request of the
event, if the session is running; for a shutdown only requests to stop a stream; and no request
otherwise. -/
def pulse_loop_drives_playback : Prop :=
  ∀ (lim : Limits) (config : Config) (reads : List (Option ByteArray)) (opened : Nat)
    (s : State lim), State.start lim config reads opened = .ok s →
    ∃ hello, Playback.State.start lim config.playback (Address.chooseCookie reads) =
        .ok (s.play, hello) ∧
      ∀ events : List (Nat × Event), let h := History.run { state := s } events
        h.state.play = (Playback.History.run { state := s.play } h.fed).state ∧
        ∀ (t : Nat) (e : Event),
          let passed := (h.state.step t e).fed.filterMap (·.request?)
          (∀ r, e = .request r →
            (h.state.course = .running → passed = [r]) ∧
            (h.state.course ≠ .running → passed = [])) ∧
          (e = .shutdown → (∀ r ∈ passed, ∃ id drain, r = .stop id drain) ∧
            (h.state.course ≠ .running → passed = [])) ∧
          ((∀ r, e ≠ .request r) → e ≠ .shutdown → passed = [])

/-! ## Writing -/

/-- PRIMARY SPEC
M-8: the bytes reach the socket in order, none lost and none twice, however few the socket takes
at a time. `said` is what the playback machine gave to send on the present connection: its
greeting and what its steps sent, one after the other; a second connection starts anew. While the
socket is open, the bytes it took so far (`written`) followed by those that still wait (`unsent`)
are exactly these. What the driver is offered to write is `unsent`. -/
def pulse_loop_writes_in_order : Prop :=
  ∀ (lim : Limits) (config : Config) (reads : List (Option ByteArray)) (opened : Nat)
    (s : State lim), State.start lim config reads opened = .ok s →
    ∃ hello, Playback.State.start lim config.playback (Address.chooseCookie reads) =
        .ok (s.play, hello) ∧
      ∀ events : List (Nat × Event), let h := History.run { state := s } events
        (h.state.link.isOpen = true →
          h.written ++ h.state.unsent = said s.play hello.data.toList h.fed) ∧
        h.state.offer.1.data.toList.drop h.state.offer.2 = h.state.unsent

/-- PRIMARY SPEC
M-10 (bounded queues): after any events at most `maxUnsent lim` bytes wait to be written (about
16.8 MB with the default limits), whatever the server does. The buffer in which they stand also has
bytes that were written already, but never more than half of it, so it has at most twice as many.
The driver is told to wait for a writable socket exactly while the socket is open, the session has
not ended, and bytes wait. -/
def pulse_loop_queue_bounded : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h →
    h.state.unsent.length ≤ maxUnsent lim ∧ h.state.offer.1.size ≤ 2 * maxUnsent lim ∧
    (h.state.plan.write = true ↔
      h.state.course ≠ .ended ∧ h.state.link.isOpen = true ∧ h.state.unsent ≠ [])

/-! ## Waking up -/

/-- PRIMARY SPEC
M-10 (quiescence): with nothing playing and nothing outstanding the loop asks for no wake-up. Let
the session be running after any events, and let
* every stream be paused, or have ended, or be on the server, which plays without our help, or have
  no frame queued while no gap is to be counted: the app has not written since the stream was opened
  or last flushed, or the gap after its last frame was counted (`dry`). So an open stream that the
  app does not feed wakes nobody, also after the loss of the server;
* there be no connection, or an open one whose handshake is over and for which no byte waits;
* no request wait for the server's answer, and no queued sound wait for more of it or for its first
  credit (`Playback.State.waiting`; with no frame queued none does).

Then the plan has no deadline and does not wait for a writable socket: it waits for the server to
say something if there is a connection, and otherwise for nothing. And if time passes all the
same, whatever the clock shows, only the clock of the machine changes: the driver is told to do
nothing and the playback machine hears nothing. -/
def pulse_loop_quiescent : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h → let s := h.state
    s.course = .running →
    (∀ e ∈ s.play.session.entries,
      e.stream.paused = true ∨ e.stream.isClosed = true ∨ s.play.holds e.key = true ∨
        e.stream.contents = [] ∧ (e.stream.primed = false ∨ e.stream.dry = true)) →
    (s.link = .idle ∨ s.link = .gone ∨
      s.link.isOpen = true ∧ s.play.client.phase.isReady = true ∧ s.unsent = []) →
    s.awaited = [] → s.play.waiting = [] →
    s.plan = { read := s.link.isOpen, write := false, wait := none } ∧
    ∀ t : Nat, (s.step t .tick).ops = [] ∧ (s.step t .tick).fed = [] ∧
      (s.step t .tick).state = { s with now := s.now + (t - s.last), last := t }

/-- PRIMARY SPEC
M-10: no busy loop. After any events the time to wait, if there is one, is not zero: every
deadline that had passed was dealt with in the turn, and the next one is later than the reading of
the clock that the turn was given. -/
def pulse_loop_no_spin : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h →
    ∀ wait, h.state.plan.wait = some wait → 0 < wait

/-! ## Queued sound that waits -/

/-- PRIMARY SPEC
M-10, M-7: queued sound does not wait without end. After any events, unless the session has ended,
the loop has one deadline for each thing in `Playback.State.waiting` (`pulse_stream_waits`) and no
other for queued sound, so none when no frame is queued on the server's streams. Each wait began at
`since`, which is not in the future, and is not over; it ends at `due`, and the driver is told to
call again by then. That is at most the latency target of the stream and a fixed time after
`since`: `holdMargin` (10 ms) for sound held back until there is more, `creditLimit` (5 s) for sound
without its first credit. When it is over, the loop gives `release` or gives the stream up. -/
def pulse_loop_sound_waits_briefly : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h → let s := h.state
    s.course ≠ .ended →
    s.alarms.map (·.what) = s.play.waiting ∧
    ∀ a ∈ s.alarms, a.since ≤ s.now ∧ s.now < a.due ∧
      (∃ wait, s.plan.wait = some wait ∧ s.now + wait ≤ a.due) ∧
      ∃ e ∈ s.play.session.entries, e.key = a.what.1 ∧
        a.due ≤ a.since + ((match a.what.2 with | .more => holdMargin | .credit => creditLimit) +
          Audio.durationOfFrames e.stream.spec.rate e.stream.latency)

/-- PRIMARY SPEC
M-7: a stream is given up for want of credit only when it had none for long enough. Take any turn
after any events. If the loop gives a stream up with the reason `starved`, then the stream had been
waiting for its first credit (`Wait.credit`: `pulse_stream_waits` says what that means, and what is
no reason) already before the turn, for at least `creditLimit` (5 s) in all. And the time counts
without a break: every wait known after the turn began in this turn or is one that was known before
it. -/
def pulse_loop_gives_up_only_without_credit : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h → ∀ (t : Nat) (e : Event),
    let s := h.state
    let now := s.now + (t - s.last)
    (∀ key, .expire key starved ∈ (s.step t e).fed →
      ∃ a ∈ s.alarms, a.what = (key, .credit) ∧ a.since + creditLimit ≤ now) ∧
    ∀ a ∈ (s.step t e).state.alarms, a.since = now ∨
      ∃ b ∈ s.alarms, b.what = a.what ∧ b.since = a.since

/-! ## The end -/

/-- PRIMARY SPEC
M-10 (shutdown): the end comes within `shutdownLimit` (3 s), whatever the server does. Let the
session be running after any events, and let the app ask for the shutdown at the clock reading
`asked`. Any events may follow, with readings that do not go back; `last` is the last of them.
Then the session has ended, or less than `shutdownLimit` has passed and the driver is told to wait
at most until that is up. So a driver that calls again when the wait is over is told `Op.ended` at
the latest at `asked + shutdownLimit`. -/
def pulse_loop_shutdown : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h → h.state.course = .running →
    ∀ (asked : Nat) (events : List (Nat × Event)),
      (asked :: events.map (·.1)).Pairwise (· ≤ ·) →
      let s := ((h.step asked .shutdown).run events).state
      let last := (events.getLast?.map (·.1)).getD asked
      s.course = .ended ∨
        last < asked + shutdownLimit ∧
          ∃ wait, s.plan.wait = some wait ∧ last + wait ≤ asked + shutdownLimit

/-- PRIMARY SPEC
M-10 (shutdown): after the end nothing is left. The end is told at most once (`Op.ended`). Once
the session has ended, there is no connection, the driver waits for nothing, and it stays so: any
further event changes only the clock, and the only operations are the refusal of a request and the
closing of a socket that the driver reports after all. -/
def pulse_loop_ended : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h →
    (h.ops.filter isEnded).length ≤ 1 ∧
    (h.state.course = .ended → h.state.link = .gone ∧ h.state.plan = {} ∧
      ∀ (t : Nat) (e : Event), let r := h.state.step t e
        r.state = { h.state with now := h.state.now + (t - h.state.last), last := t } ∧
        r.fed = [] ∧
        r.ops = match e with
          | .request q => [.answer q.id (.refused shutDown)]
          | .opened => [.close]
          | _ => [])

/-! ## Answers -/

/-- PRIMARY SPEC
M-7 (d): every request of the app is answered exactly once, in order, in the turn it is made.
After any events, the operations of the next turn hold one answer if the event is a request, with
the id of that request, and none otherwise. While the session runs the answer is a status for
`start`, `query` and `stop` and `done` for the others (`Answer.fits`); from the shutdown on it is
the refusal `shutDown`. Over the whole history the answers are for the requests made, one for
each, in their order. -/
def pulse_loop_answers : Prop :=
  ∀ (lim : Limits) (config : Config) (reads : List (Option ByteArray)) (opened : Nat)
    (s : State lim), State.start lim config reads opened = .ok s →
    ∀ events : List (Nat × Event), let h := History.run { state := s } events
      (∀ (t : Nat) (e : Event),
        let answers := (h.state.step t e).ops.filterMap Op.answer?
        (∀ r, e = .request r → ∃ a, answers = [(r.id, a)] ∧
          (h.state.course = .running → a.fits r) ∧
          (h.state.course ≠ .running → a = .refused shutDown)) ∧
        ((∀ r, e ≠ .request r) → answers = [])) ∧
      (h.ops.filterMap Op.answer?).map (·.1) =
        (events.filterMap fun x => requestOf x.2).map (·.id)

/-! ## Falling back -/

/-- PRIMARY SPEC
M-7: no stream is without a device. After any events,
* every stream that has not ended is on the server and has not failed there, or the silent device
  has a line for it that runs at its rate, but not both;
* the silent device has no other lines;
* once the server is lost, no stream is on the server, and every stream that has not ended has a
  reason of failure for its status and counts as started, so it plays on the silent device. -/
def pulse_loop_falls_back : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h → let s := h.state
    (∀ e ∈ s.play.session.entries, e.stream.isClosed = false →
      (s.play.holds e.key = true ∧ s.device.find e.key = none) ∨
      (s.play.holds e.key = false ∧
        ∃ line, s.device.find e.key = some line ∧ line.rate = e.stream.spec.rate)) ∧
    (∀ line ∈ s.device.lines, s.play.holds line.key = false ∧
      ∃ e ∈ s.play.session.entries, e.key = line.key ∧ e.stream.isClosed = false) ∧
    (s.play.over = true → (∀ key, s.play.holds key = false) ∧
      ∀ e ∈ s.play.session.entries, e.stream.isClosed = false →
        e.stream.started = true ∧ e.stream.failure.isSome = true)

/-- PRIMARY SPEC
M-7, M-8: falling back keeps the streams. Whatever happens that is not a request or the shutdown
(the server is lost, a deadline passes, access is denied, time passes), afterwards there are the
same streams in the same order, and for each: the frames in its queue are those before without
some of the oldest, which are counted as delivered; nothing was dropped and nothing accepted; and
its format and whether the app holds it are the same. -/
def pulse_loop_keeps_streams : Prop :=
  ∀ (lim : Limits) (h : History lim), LoopReached lim h →
    ∀ (t : Nat) (e : Event), (∀ r, e ≠ .request r) → e ≠ .shutdown →
      let before := h.state.play.session.entries
      let after := (h.state.step t e).state.play.session.entries
      after.map (fun x => (x.id, x.key)) = before.map (fun x => (x.id, x.key)) ∧
      ∀ x ∈ before, ∃ y ∈ after, y.id = x.id ∧ y.key = x.key ∧
        y.stream.spec = x.stream.spec ∧ y.stream.paused = x.stream.paused ∧
        y.stream.status.accepted = x.stream.status.accepted ∧
        y.stream.status.dropped = x.stream.status.dropped ∧
        ∃ n ≤ x.stream.contents.length, y.stream.contents = x.stream.contents.drop n ∧
          y.stream.status.delivered = x.stream.status.delivered + n

/-! ## Connecting -/

/-- PRIMARY SPEC
M-7, M-10: when the driver is told to connect. In the whole life of a session it is told so at
most twice, only for the configured server, and not at all while the app has started no stream.
The loss of the server is told at most once, and it is told if the device is lost and the session
has not ended. After it, no turn connects again. -/
def pulse_loop_connects : Prop :=
  ∀ (lim : Limits) (config : Config) (reads : List (Option ByteArray)) (opened : Nat)
    (s : State lim), State.start lim config reads opened = .ok s →
    ∀ events : List (Nat × Event), let h := History.run { state := s } events
      (h.ops.filter isConnect).length ≤ 2 ∧
      (∀ server, .connect server ∈ h.ops → config.server = .ok server) ∧
      ((∀ x ∈ events, ∀ id spec cfg, x.2 ≠ .request (.start id spec cfg)) →
        ∀ server, .connect server ∉ h.ops) ∧
      (h.ops.filter isLost).length ≤ 1 ∧
      (h.state.play.over = true → h.state.course ≠ .ended → ∃ reason, .lost reason ∈ h.ops) ∧
      ∀ reason, .lost reason ∈ h.ops →
        ∀ (t : Nat) (e : Event) server, .connect server ∉ (h.state.step t e).ops

end LeanGtk.Spec
