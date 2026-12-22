import LeanGtk.Audio.Session

/-!
# The sound session (Plan.md §4.15 M-5, M-8, M-10, §5.10)

A session (`Audio.Session lim`) takes requests of the app (`Session.handle`) and events of the
device (`Session.event`), one at a time. An entry of a session is one stream, with the app's
name (`id`), the device's name (`key`) and the reason of a refused write that the app has not
been told yet (`fault`). `leaving` lists the keys of streams that have ended and that the
device may still be playing. `Session.deviceStreams` is the number of streams that have not
ended plus the number of leaving ones.

Statements about "every session" are about every value of the type, so about every state that
any requests and events can lead to. The others start from an empty session and run any list
of inputs, with the record kept by `Session.History`.
-/

namespace LeanGtk.Spec

/-! ## Bounds and accounting -/

/-- PRIMARY SPEC
A session is bounded and its names are unique. In every session there are at most
`Lim.audioStreams` entries, no two with the same id and no two with the same key; the streams
that have not ended and those the device may still be playing are together at most
`Lim.audioStreams`; no key is listed twice as leaving, and a leaving key never belongs to a
stream that has not ended (M-5). -/
def audio_session_is_bounded : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    s.entries.length ≤ lim.audioStreams ∧
      s.entries.Pairwise (fun a b => a.id ≠ b.id ∧ a.key ≠ b.key) ∧
      (s.entries.filter fun e => !e.stream.isClosed).length + s.leaving.length
        ≤ lim.audioStreams ∧
      s.leaving.Nodup ∧
      ∀ e ∈ s.entries, e.key ∈ s.leaving → e.stream.isClosed = true

/-- PRIMARY SPEC
Every stream of a session behaves as a stream alone. After any inputs to an empty session,
each entry is a stream that the checked constructor made and that then went through exactly
the operations the inputs meant for it, in order (`ops`); and the bytes the session returned
under its key are exactly the bytes that stream handed out. So what is proved for the history
of one stream holds for every stream of a session: its bytes are the frames written, scaled
and converted (M-8), and its status is accounted for (M-5). -/
def audio_session_streams_follow_their_history : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (inputs : List Audio.Input),
    let h := Audio.Session.History.run
      { session := Audio.Session.empty lim output } inputs
    ∀ e ∈ h.session.entries, ∃ spec cfg st0,
      Audio.Stream.create lim spec cfg (output.getD spec.deviceFormat) = .ok st0 ∧
        let t := Audio.Stream.History.run { stream := st0 } (h.ops e.key)
        t.stream = e.stream ∧ t.sent = h.sent e.key

/-- PRIMARY SPEC
Every status accounts for every frame. After any inputs to an empty session, for every stream
in it, the frames accepted are those delivered, plus those queued, plus those dropped; no more
are queued than the stream's cap, which is within `Lim.audioQueue`. The counters are true: in
the record of the stream since it was opened, accepted is the number of frames written,
delivered the number of queued frames the device got, and underruns the number of gaps in the
sound while the stream expected it. And whatever the app asks next, the answer, if
there is one, accounts for every frame too (M-5). -/
def audio_session_statuses_account_for_every_frame : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (inputs : List Audio.Input),
    let h := Audio.Session.History.run
      { session := Audio.Session.empty lim output } inputs
    (∀ e ∈ h.session.entries,
      let r := e.stream.status
      r.accepted = r.delivered + r.queued + r.dropped ∧
        r.queued ≤ e.stream.cap ∧ e.stream.cap ≤ lim.audioQueue ∧
        ∃ spec cfg st0,
          Audio.Stream.create lim spec cfg (output.getD spec.deviceFormat) = .ok st0 ∧
            let t := Audio.Stream.History.run { stream := st0 } (h.ops e.key)
            r.accepted = t.written.length ∧ r.delivered = t.played.length ∧
              r.underruns = t.short) ∧
    ∀ (r : Audio.Request) (a : Audio.Status), (h.session.handle r).answer = some a →
      a.accepted = a.delivered + a.queued + a.dropped

/-! ## Requests -/

/-- PRIMARY SPEC
`start`, `query` and `stop` are answered, always; the other requests never are. A query of an
id with an entry is answered with the counters of its stream, and with its state or, if a
write was refused and the app has not been told, with `failed` and the reason. The state of an
id without an entry is closed, with all counters 0 (M-5). -/
def audio_session_answers_every_question : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    (∀ r : Audio.Request, (s.handle r).answer.isSome = match r with
      | .start _ _ _ | .query _ | .stop _ _ => true
      | .write _ _ | .pause _ _ | .flush _ | .gain _ _ => false) ∧
    (∀ e ∈ s.entries, (s.handle (.query e.id)).answer = some { e.stream.status with
      state := match e.fault with
        | some reason => .failed reason
        | none => e.stream.state }) ∧
    ∀ id, (∀ e ∈ s.entries, e.id ≠ id) →
      (s.handle (.query id)).answer =
        some { state := .closed, accepted := 0, delivered := 0, queued := 0, dropped := 0
               underruns := 0 }

/-- PRIMARY SPEC
A start opens a stream or says why not. It opens one exactly when the stream of that id, if
there is one, has ended, the device has room for one more stream, and the checked constructor
accepts the format and the configuration. Then the id has a new entry with a key never used
before, no fault, empty counters, and the answer is its status; the first thing the device has
to do is to open it. Otherwise the session does not change at all, in particular a running
stream of that id goes on, and the answer is `failed` with a reason and all counters 0
(M-5). -/
def audio_session_start_opens_or_refuses : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim) (id : Audio.StreamId) (spec : Audio.Spec)
    (cfg : Audio.StreamConfig),
    let r := s.handle (.start id spec cfg)
    let accepted := (∀ e ∈ s.entries, e.id = id → e.stream.isClosed = true) ∧
      s.deviceStreams < lim.audioStreams ∧
      ∃ st, Audio.Stream.create lim spec cfg (s.output.getD spec.deviceFormat) = .ok st
    (accepted → ∃ e ∈ r.session.entries, e.id = id ∧ e.key = s.nextKey ∧
      (∀ x ∈ s.entries, x.key ≠ e.key) ∧ e.key ∉ s.leaving ∧ e.fault = none ∧
      e.stream.spec = spec ∧ e.stream.contents = [] ∧
      r.answer = some { state := match s.lost with
        | some reason => .failed reason
        | none => .starting } ∧
      r.actions.head? =
        some (.open e.key id e.stream.deviceSpec e.stream.latency e.stream.cap)) ∧
    (¬accepted → r.session = s ∧ r.actions = [] ∧
      ∃ reason, r.answer = some { state := .failed reason })

/-- PRIMARY SPEC
A refused write is not lost silently. When the stream of an entry refuses a write (too many
bytes, a partial frame, or a write after a stop), the stream does not change, the driver gets
the error for its log, and the next query of that id is answered with `failed` and the reason
(the first one, if several writes were refused) beside the true counters. The query after that
gives the state of the stream again (M-5). -/
def audio_session_reports_a_refused_write_once : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim), ∀ e ∈ s.entries,
    ∀ (b : ByteArray) (err : Error), e.stream.write b = .error err →
      let r := s.handle (.write e.id b)
      let q := r.session.handle (.query e.id)
      r.log = some err ∧ r.actions = [] ∧
        q.answer = some { e.stream.status with
          state := .failed (e.fault.getD (toString err)) } ∧
        (q.session.handle (.query e.id)).answer = some e.stream.status

/-- PRIMARY SPEC
Streams do not disturb each other. A request leaves every entry of another id exactly as it
is, except that a start may remove an entry whose stream has ended, to make room. An event for
one key leaves every entry of another key exactly as it is. What the device has to do after a
request or an event for one key is about the stream it was for (M-5). -/
def audio_session_streams_are_isolated : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    (∀ (r : Audio.Request), ∀ e ∈ s.entries, e.id ≠ r.id →
      e ∈ (s.handle r).session.entries ∨
        (∃ id spec cfg, r = .start id spec cfg) ∧ e.stream.isClosed = true) ∧
    (∀ (ev : Audio.Event) (k : Audio.StreamKey), ev.key? = some k →
      ∀ e ∈ s.entries, e.key ≠ k → e ∈ (s.event ev).session.entries) ∧
    (∀ (r : Audio.Request), ∀ a ∈ (s.handle r).actions,
      ∃ e ∈ (s.handle r).session.entries, e.id = r.id ∧ a.key = e.key) ∧
    ∀ (ev : Audio.Event) (k : Audio.StreamKey), ev.key? = some k →
      ∀ a ∈ (s.event ev).actions, a.key = k

/-! ## What the device is told -/

/-- PRIMARY SPEC
The device hears of every end and of every new frame to fetch. When a step ends a stream, so
that its key becomes a leaving one, the actions of that step tell the device to drain or to
close it. When a step gives a stream frames for the device that it did not have before (by a
write, a resume, or the start or failure of its device), the actions of that step say that it
is ready. So a device layer that carries out the actions misses nothing (M-7, M-10). -/
def audio_session_tells_the_device : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim) (i : Audio.Input) (k : Audio.StreamKey),
    let r := s.step i
    (k ∈ r.session.leaving → k ∉ s.leaving → .drain k ∈ r.actions ∨ .close k ∈ r.actions) ∧
    (k ∈ r.session.waiting → k ∉ s.waiting → .ready k ∈ r.actions)

/-- PRIMARY SPEC
The loss of the device is silence, not an error. When the whole device fails, every entry
stays, with its names, its queued frames and its counters; a stream that had not ended now has
the state `failed`, with this reason unless it had failed before, and may be fed by the silent
device that takes over; no stream is leaving any more. A stream opened later starts out
`failed` with the first reason of a loss (M-5, §5.10). -/
def audio_session_survives_the_loss_of_the_device : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim) (reason : String),
    let s' := (s.event (.lost reason)).session
    s'.leaving = [] ∧ s'.lost = some (s.lost.getD reason) ∧
      s'.entries.map (fun e => (e.id, e.key)) = s.entries.map (fun e => (e.id, e.key)) ∧
      ∀ e ∈ s.entries, ∃ e' ∈ s'.entries, e'.key = e.key ∧ e'.fault = e.fault ∧
        e'.stream.contents = e.stream.contents ∧
        { e'.stream.status with state := .closed } =
          { e.stream.status with state := .closed } ∧
        (e.stream.isClosed = true → e' = e) ∧
        (e.stream.isClosed = false →
          e'.stream.state = .failed (e.stream.failure.getD reason) ∧
            e'.stream.started = true)

/-! ## Quiescence -/

/-- PRIMARY SPEC
A session where nothing plays is quiet. Take any session in which every stream is paused or
has ended, for example one without streams, and any events of the device after it. It still
has nothing to write and needs no clock and no tick of one. Whatever event comes next, no stream is
announced as ready, a device that grants credit gets no byte, and a device that must be fed
gets silence only; and unless the event says that a stream or the device is gone, the device
has nothing to do (M-10). -/
def audio_session_is_quiet_when_nothing_plays : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    (∀ e ∈ s.entries, e.stream.paused = true ∨ e.stream.isClosed = true) →
    ∀ events : List Audio.Event,
      let s' := events.foldl (fun s ev => (s.event ev).session) s
      s'.waiting = [] ∧ s'.needsClock = false ∧ s'.needsTick = false ∧
        ∀ ev : Audio.Event,
          let r := s'.event ev
          (∀ k, .ready k ∉ r.actions) ∧
            (∀ k credit, ev = .take k credit → ∀ p, r.pcm = some p → p.bytes.size = 0) ∧
            (∀ p, r.pcm = some p → ∃ spec n, p = Audio.Pcm.silence spec n) ∧
            ((∀ k reason, ev ≠ .failed k reason) → (∀ k, ev ≠ .closed k) →
              (∀ reason, ev ≠ .lost reason) → r.actions = [])

/-- PRIMARY SPEC
The session asks to be woken only for sound. It has something to write (`waiting`) exactly for
the streams that are started, not paused, not ended, and have frames queued. It needs a clock
(`needsClock`) exactly when some stream is started, not paused, not ended, and either has
frames queued, or takes writes and was written to since it was opened or last flushed. It asks
for a tick of that clock (`needsTick`) in the same case, except that a stream with nothing queued
whose gap has been counted asks for none: so an open stream that the app does not feed wakes
nobody. When it has nothing to write, no credit gets a byte or changes the session. When it needs
no tick, a demand gives only silence and changes no status and no queue, and neither the need of
a tick nor that of a clock, so a device may stop its clock until the next action (M-10). -/
def audio_session_wakes_only_for_sound : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    (∀ k, k ∈ s.waiting ↔ ∃ e ∈ s.entries, e.key = k ∧ e.stream.started = true ∧
      e.stream.paused = false ∧ e.stream.isClosed = false ∧ e.stream.contents ≠ []) ∧
    (s.needsClock = true ↔ ∃ e ∈ s.entries, e.stream.started = true ∧
      e.stream.paused = false ∧ e.stream.isClosed = false ∧
      (e.stream.contents ≠ [] ∨ e.stream.phase = .live ∧ e.stream.primed = true)) ∧
    (s.needsTick = true ↔ ∃ e ∈ s.entries, e.stream.started = true ∧
      e.stream.paused = false ∧ e.stream.isClosed = false ∧
      (e.stream.contents ≠ [] ∨
        e.stream.phase = .live ∧ e.stream.primed = true ∧ e.stream.dry = false)) ∧
    (∀ k credit, k ∉ s.waiting →
      let r := s.event (.take k credit)
      r.session = s ∧ r.actions = [] ∧ ∀ p, r.pcm = some p → p.bytes.size = 0) ∧
    (s.needsTick = false → ∀ k n,
      let r := s.event (.demand k n)
      r.actions = [] ∧ (∀ p, r.pcm = some p → ∃ spec m, p = Audio.Pcm.silence spec m) ∧
        r.session.needsTick = false ∧ r.session.needsClock = s.needsClock ∧
        r.session.entries.map (fun e => (e.id, e.key, e.stream.contents, e.stream.status)) =
          s.entries.map (fun e => (e.id, e.key, e.stream.contents, e.stream.status)))

end LeanGtk.Spec
