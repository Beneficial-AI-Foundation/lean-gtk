import LeanGtk.Backend.Pulse.Stream

/-!
# Playback streams on the sound server (Plan.md §4.15 M-7 (b)–(d), M-8, M-10, §5.10)

`Pulse.Playback.State` is the sound device on the server together with the app's session, and
`State.step` takes one input: a request of the app, bytes of the server, the loss of the
connection, and so on. These statements look at it from outside, through the record of what passed
on the socket (`History.happened`), in order: `heard event` is one thing the client told about
what the server sent (a reply with the request it answers, an error, a notice, the end of the
connection), and `sent packet` is one request or one packet of sound. The authentication and the
client's name are not in the record: they are the client's own (`Spec/Stability/PulseClient.lean`).

`Parts.Reached lim h` says that `h` is the record of a device that was opened by `State.start` and
then got any inputs whatever in any order. So the server may send anything, also nonsense, and the
app may ask anything.

The words of the statements are defined first, on the record alone: when a channel is open for a
stream (`Parts.OpenFor`), how much credit was granted (`Parts.granted`), and which sound was sent
(`Parts.soundOn`).
-/

namespace LeanGtk.Spec
open Pulse Pulse.Wire Pulse.Playback
open Audio (StreamKey)

namespace Parts

/-- `h` is the record of a device that was opened and then got any inputs. -/
def Reached (lim : Limits) (h : History lim) : Prop :=
  ∃ (config : Config) (cookie : Request.Cookie) (s : State lim) (bytes : ByteArray)
    (inputs : List Input),
    State.start lim config cookie = .ok (s, bytes) ∧ h = History.run { state := s } inputs

/-- What ends the use of a channel by a stream: the server kills the channel; we ask for its
deletion; the server says about a request for the stream that there is no such stream (error 5);
the connection ends; or the server gives the channel to a newly created stream. -/
def Ends (channel : UInt32) (key : StreamKey) : Happened → Prop
  | .heard (.notice (.killed c)) => c = channel
  | .sent (.control _ (.delete c)) => c = channel
  | .heard (.error e code) => code = 5 ∧ e.key = key
  | .heard (.failed _) => True
  | .heard (.reply _ (.created r)) => r.channel = channel
  | _ => False

/-- After `past` the channel is open for the stream `key`: the server answered a creation request
of that stream with this channel (`reply` is that answer), and nothing in `since`, which is all
that happened after it, ended this. -/
def OpenFor (past : List Happened) (channel : UInt32) (key : StreamKey) (reply : CreatedStream)
    (since : List Happened) : Prop :=
  ∃ before request, past = before ++ .heard (.reply request (.created reply)) :: since ∧
    request.key = key ∧ reply.channel = channel ∧ ∀ x ∈ since, ¬ Ends channel key x

/-- The bytes the server asked for on a channel with `request` messages. -/
def granted (channel : UInt32) (l : List Happened) : Nat :=
  (l.map fun
    | .heard (.notice (.request c n)) => if c = channel then n.toNat else 0
    | _ => 0).sum

/-- The initial credit in the creation replies for a channel. -/
def initialCredit (channel : UInt32) (l : List Happened) : Nat :=
  (l.map fun
    | .heard (.reply _ (.created r)) => if r.channel = channel then r.credit.toNat else 0
    | _ => 0).sum

/-- The sound sent on a channel, packet after packet. -/
def soundOn (channel : UInt32) (l : List Happened) : List UInt8 :=
  l.flatMap fun
    | .sent (.audio c data) => if c = channel then data.data.toList else []
    | _ => []

/-- The channel an unsolicited message is about, for the messages that mean something to a
playback stream. -/
def about : ServerMessage → Option UInt32
  | .request c _ | .overflow c | .killed c | .suspended c _ => some c
  | .underflow c => c
  | _ => none

end Parts
open Parts

/-! ## Credit -/

/-- PRIMARY SPEC
M-7 (b): the server never gets more sound than it asked for. Take any moment after a channel was
created, before the server creates another stream with the same number: the bytes of sound sent on
it since its creation are at most the initial credit of the creation reply plus the sum of the
server's requests for it since then. And over the whole life of the device, the bytes sent on a
channel number are at most all initial credits plus all requests for that number. The sums are
natural numbers, so nothing wraps around. -/
def pulse_stream_credit : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h →
    (∀ before request reply during after,
      h.happened = before ++ .heard (.reply request (.created reply)) :: (during ++ after) →
      (∀ request' reply', .heard (.reply request' (.created reply')) ∈ during →
        reply'.channel ≠ reply.channel) →
      (soundOn reply.channel during).length ≤
        reply.credit.toNat + granted reply.channel during) ∧
    ∀ channel, (soundOn channel h.happened).length ≤
      initialCredit channel h.happened + granted channel h.happened

/-- PRIMARY SPEC
M-7 (b), (c): each packet of sound is a whole number of frames, for an open stream, within its
credit. For every packet of sound ever sent, the channel was open at that moment; the creation
reply named the sample spec of a format of ours, and the packet is a whole number of frames of that
format; it is not empty and has at most 65536 bytes and at most `Limits.audioReply`; and together
with the sound sent on the channel since its creation it is within the credit received until
then. -/
def pulse_stream_writes_whole_frames : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h →
    ∀ past channel data after, h.happened = past ++ .sent (.audio channel data) :: after →
      ∃ key reply since format, OpenFor past channel key reply since ∧
        reply.spec = wireSpec format ∧ data.size % format.frameBytes = 0 ∧
        0 < data.size ∧ data.size ≤ 65536 ∧ data.size ≤ lim.audioReply ∧
        (soundOn channel since).length + data.size ≤
          reply.credit.toNat + granted channel since

/-! ## Lifetime -/

/-- PRIMARY SPEC
M-7 (c): nothing is sent for a stream before its creation reply or after its deletion or kill.
"Nothing" is every packet that names a channel: sound, and the requests to cork, flush, drain,
delete or ask for the latency. When such a packet is sent, the channel is open for a stream: the
server created it, and since then it was not killed, its deletion was not asked for, no error 5
came for the stream, the connection did not end, and the number was not given to another stream.
The only other packet a step sends is a creation request, which names no channel. -/
def pulse_stream_lifetime : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h →
    ∀ past packet after, h.happened = past ++ .sent packet :: after →
      (∃ tag stream, packet = .control tag (.create stream)) ∨
      ∃ channel key reply since, OpenFor past channel key reply since ∧
        ((∃ data, packet = .audio channel data) ∨
          ∃ tag request, packet = .control tag request ∧ request.channel? = some channel)

/-! ## What is sent -/

/-- SECONDARY SPEC
The watcher of the socket (`Observer.watch`) knows what the record says, for any record: it has a
stream on a channel exactly when the channel is open for it, with the sample spec of the creation
reply; and the sound it has for a stream (`played`) starts empty and grows by each packet of sound
sent on a channel that is open for that stream, and by nothing else (M-7 (c), M-8). -/
def pulse_stream_watcher : Prop :=
  (∀ (l : List Happened) (channel : UInt32) (key : StreamKey) (spec : SampleSpec),
    (∃ t, (Observer.watch l).tenant channel = some t ∧ t.key = key ∧ t.spec = spec) ↔
      ∃ reply since, OpenFor l channel key reply since ∧ reply.spec = spec) ∧
  (∀ key, (Observer.watch []).played key = []) ∧
  ∀ (l : List Happened) (x : Happened) (key : StreamKey),
    ((∃ channel data reply since, x = .sent (.audio channel data) ∧
        OpenFor l channel key reply since ∧
        (Observer.watch (l ++ [x])).played key =
          (Observer.watch l).played key ++ data.data.toList) ∨
      (¬ ∃ channel data reply since, x = .sent (.audio channel data) ∧
        OpenFor l channel key reply since) ∧
        (Observer.watch (l ++ [x])).played key = (Observer.watch l).played key)

/-- PRIMARY SPEC
M-8: the sound sent for a stream is what the session handed out for it, in order, however it is
cut into packets. The session behind the device went through some inputs from the empty session, in
which the app's requests are exactly those it made of the device, in order. For each stream key,
the bytes this session handed out are the sound sent to the server on the channel of that stream
(`played`, see `pulse_stream_watcher`), followed by the bytes the silent device got for it. The
silent device gets none while the stream is on the server and has not failed, so then all of it
went to the server. What the session hands out is the frames the app wrote, scaled and converted:
`audio_session_streams_follow_their_history`. -/
def pulse_stream_sends_session_bytes : Prop :=
  ∀ (lim : Limits) (config : Config) (cookie : Request.Cookie) (s : State lim)
    (bytes : ByteArray), State.start lim config cookie = .ok (s, bytes) → ∀ inputs : List Input,
      let h := History.run { state := s } inputs
      (∃ sessionInputs : List Audio.Input,
        let past := Audio.Session.History.run { session := .empty lim } sessionInputs
        past.session = h.state.session ∧
        sessionInputs.filterMap (fun | .request r => some r | .device _ => none) =
          inputs.filterMap (fun | .request r => some r | _ => none) ∧
        ∀ key, past.sent key = (Observer.watch h.happened).played key ++ h.hushed key) ∧
      ∀ key, h.state.holds key = true → h.hushed key = []

/-- PRIMARY SPEC
M-8: the bytes a step gives the driver are the encodings of the packets it lists, one after the
other, and each could be encoded. Before them comes only what the client sends for the handshake:
nothing, or its answer to the bytes received, or the first packet of a new connection. -/
def pulse_stream_bytes_are_the_packets : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ i : Input,
    let r := h.state.step i
    (∃ parts : List ByteArray, r.packets.toList.map (·.encode lim) = parts.map .ok ∧
      r.send = parts.foldl (· ++ ·) r.hello) ∧
    (r.hello = .empty ∨
      (∃ input, i = .receive input ∧ r.hello = (h.state.client.receive input).send) ∨
      ∃ (cookie : Request.Cookie) (c : Client.State lim StreamKey), i = .reconnect cookie ∧
        Client.start lim h.state.config.client cookie = .ok (c, r.hello))

/-! ## Every event has an outcome -/

/-- PRIMARY SPEC
M-7 (d): every input gives a new state or the loss of the device with a reason. While the device is
not lost, whatever comes (any bytes of the server, any request) leaves it working and reports no
loss, or loses it: then the step says why, no stream is left on the server, and the session has
been told, so the app sees it. The loss is final: after it, no input sends a byte or reports
another loss. -/
def pulse_stream_total : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ i : Input,
    let r := h.state.step i
    (h.state.over = false →
      (r.state.over = false ∧ r.lost = none) ∨
      (r.state.over = true ∧ (∃ reason, r.lost = some reason) ∧ r.state.slots = [] ∧
        r.state.session.lost.isSome = true)) ∧
    (h.state.over = true →
      r.state.over = true ∧ r.lost = none ∧ r.packets = #[] ∧ r.send = .empty)

/-- PRIMARY SPEC
M-7 (d): what each unsolicited message does. Let the device not be lost, and let the bytes received
be one message `m` that answers no request. `after` is the state before anything is sent (what is
due is sent next), and `s` the state before with only the client moved on.
* If `m` is about no channel, or about a channel on which no stream is open, nothing else changes.
* `request` adds its bytes to the credit of the stream on the channel.
* `suspended` is noted for the stream, and `overflow` is counted.
* `underflow` is told to the session, unless the stream has failed; and the next sound is held back
  until there is enough of it again (`Channel.hold`), because the server has none.
* `killed` takes the stream off the table. Unless it had failed before, the session is told that it
  failed, and the silent device gets what the session answers, which describes the stream to it.
In each case no other stream on the table changes. -/
def pulse_stream_notices : Prop :=
  ∀ (lim : Limits) (before : State lim) (input : ByteArray) (m : ServerMessage),
    before.over = false → (before.client.receive input).events = #[.notice m] →
    let s : State lim := { before with client := (before.client.receive input).state }
    let r := before.takeIn (.receive input)
    let after := r.state
    before.step (.receive input) = r.settle ∧ r.packets = #[] ∧ r.lost = none ∧
    ((∀ c, about m = some c → onChannel s.slots c = none) → after = s ∧ r.silent = []) ∧
    ∀ c x ch, onChannel s.slots c = some (x, ch) →
      (∀ n, m = .request c n → r.silent = [] ∧ after = { s with
        slots := put s.slots { x with phase := .live { ch with credit := ch.credit + n.toNat } } }) ∧
      (∀ on, m = .suspended c on → r.silent = [] ∧ after = { s with
        slots := put s.slots { x with phase := .live { ch with suspended := on } } }) ∧
      (m = .overflow c → r.silent = [] ∧ after = { s with overflows := s.overflows + 1 }) ∧
      (m = .underflow (some c) → r.silent = [] ∧ after = if x.forsaken then s else
        { s with
          slots := put s.slots { x with phase := .live { ch with hold := true } }
          session := (s.session.event (.underflow x.key)).session }) ∧
      (m = .killed c →
        let told := s.session.event (.failed x.key killed)
        after = { s with
          slots := drop s.slots x.key
          session := if x.forsaken then s.session else told.session } ∧
        r.silent = if x.forsaken then [] else told.actions)

/-! ## What is sent when -/

/-- PRIMARY SPEC
M-10, M-8 (progress): what can be sent has been sent. After any history, for each stream on the
table (`Slot.phase` says how far it is):
* a stream that still waits for its creation has not ended, and the client is not ready;
* for a stream that is being created or deleted, that request is outstanding;
* an open stream is not to be deleted. If it is `busy`, a request for it is outstanding. If not,
  no flush, cork, position or drain is waiting to be asked for. And unless a flush is waiting or
  the stream has failed, there is no sound left to send that the credit allows: if the session has
  frames for the stream that may play, not even one frame fits what may be sent at once, which is
  the credit and at most one packet (65536 bytes, `Limits.audioReply`); or the sound is held back
  (`hold`: the server has none of the stream yet, or none any more). Then the stream does not
  drain, and fewer frames are queued than its latency target and than its queue can hold.
  `pulse_loop_sound_waits_briefly` says for how long.
Outstanding means that the client has sent the request and the server has not answered it. -/
def pulse_stream_sends_what_it_can : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ x ∈ h.state.slots,
    let outstanding := h.state.client.phase.pending
    match x.phase with
    | .wanted => x.ending = .no ∧ h.state.client.phase.isReady = false
    | .creating _ => ∃ e ∈ outstanding, e.key = x.key ∧ e.command = .create
    | .deleting => ∃ e ∈ outstanding, e.key = x.key ∧ e.command = .delete
    | .live ch => x.ending ≠ .now ∧
        (ch.busy = true → ∃ e ∈ outstanding, e.key = x.key) ∧
        (ch.busy = false → ch.flush = false ∧ ch.corked = x.paused ∧ ch.measure = false ∧
          x.ending = .no) ∧
        (ch.flush = false → x.forsaken = false → ∀ e ∈ h.state.session.entries, e.key = x.key →
          e.stream.hasFrames = true →
          min ch.credit (min 65536 lim.audioReply) < e.stream.deviceSpec.frameBytes ∨
            ch.hold = true ∧ e.stream.phase ≠ .draining ∧
              e.stream.contents.length < e.stream.latency ∧
              e.stream.contents.length < e.stream.cap)

/-- PRIMARY SPEC
M-10, M-7: when queued sound waits for something that needs a deadline. After any history the list
`State.waiting` has exactly these entries, each for an open stream that has not failed, for which no
flush is wanted, and whose session has frames that may play (it is started, not paused, not ended,
and frames are queued):
* `more`: a frame would fit the credit, but the server has nothing of the stream (`hold`), and fewer
  frames are queued than it takes to begin: the latency target, at most what the queue can hold. A
  stream that drains does not wait, because no more will come.
* `credit`: not one frame fits the credit, although nothing was sent since the stream was created or
  last flushed (`written`), and the stream is neither corked nor on a suspended sink. So a server
  whose buffer is full, a sink that nobody reads, a pause and a suspended sink are no reason.
So with no frame queued nothing waits. -/
def pulse_stream_waits : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ (key : StreamKey),
    let s := h.state
    let Waiting (x : Slot) (ch : Channel) (e : Audio.Session.Entry lim) : Prop :=
      x ∈ s.slots ∧ x.key = key ∧ x.phase = .live ch ∧ ch.flush = false ∧ x.forsaken = false ∧
        e ∈ s.session.entries ∧ e.key = key ∧ e.stream.started = true ∧
        e.stream.paused = false ∧ e.stream.isClosed = false ∧ e.stream.contents ≠ []
    let fits (ch : Channel) := min ch.credit (min 65536 lim.audioReply)
    ((key, .more) ∈ s.waiting ↔ ∃ x ch e, Waiting x ch e ∧
      e.stream.deviceSpec.frameBytes ≤ fits ch ∧ ch.hold = true ∧ e.stream.phase ≠ .draining ∧
      e.stream.contents.length < e.stream.latency ∧
      e.stream.contents.length < e.stream.cap) ∧
    ((key, .credit) ∈ s.waiting ↔ ∃ x ch e, Waiting x ch e ∧
      fits ch < e.stream.deviceSpec.frameBytes ∧ ch.written = false ∧ ch.corked = false ∧
      ch.suspended = false) ∧
    ((∀ e ∈ s.session.entries, e.stream.contents = []) → s.waiting = [])

/-- PRIMARY SPEC
M-8, M-10: a release sends what was held back. After any history, once the input `release` for a
stream was taken, no sound of it waits for more: whatever is still queued and may play does not
fit the credit, or the stream has a flush to wait for or has failed
(`pulse_stream_sends_what_it_can`). -/
def pulse_stream_release : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ key : StreamKey,
    let s := (h.state.step (.release key)).state
    (key, .more) ∉ s.waiting ∧
    ∀ x ∈ s.slots, x.key = key → ∀ ch, x.phase = .live ch → ch.flush = false →
      x.forsaken = false → ∀ e ∈ s.session.entries, e.key = key → e.stream.hasFrames = true →
      min ch.credit (min 65536 lim.audioReply) < e.stream.deviceSpec.frameBytes

/-- PRIMARY SPEC
M-10 (quiescence): with nothing to do the device sends nothing, whatever the input was. After any
history, a step sends no packet
* when no stream has anything due once the input is taken in (`State.Due` lists what can be due);
  such a step does nothing but take the input in;
* for a request of the app that gives the session nothing to tell the device, when no sound of any
  stream was held back for more (`Wait.more`; a write or a stop with a drain may set it free);
* for an event of the silent device, so playing there costs the server nothing;
* for bytes of the server that say nothing yet (a part of a message), or one message without a
  request of ours that is about no channel or about a channel with no open stream;
* for any input that is not a request of the app, when no stream is on the table. -/
def pulse_stream_quiescent : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ i : Input,
    let s := h.state
    ((∀ x ∈ (s.takeIn i).state.slots, ¬ (s.takeIn i).state.Due x) →
      s.step i = s.takeIn i ∧ (s.step i).packets = #[]) ∧
    (∀ r, i = .request r → (s.session.handle r).actions = [] →
      (∀ key, (key, .more) ∉ s.waiting) → (s.step i).packets = #[]) ∧
    (∀ ev, i = .silent ev → (s.step i).packets = #[]) ∧
    (∀ input, i = .receive input →
      ((s.client.receive input).events = #[] ∨
        ∃ m, (s.client.receive input).events = #[.notice m] ∧
          ∀ c, about m = some c → onChannel s.slots c = none) →
      (s.step i).packets = #[]) ∧
    (s.slots = [] → i.request? = none → (s.step i).packets = #[])

/-- PRIMARY SPEC
M-10: the end of a stream is not forgotten. When the app drains or closes a stream, the session
lists it as `leaving` until the device reports `closed` or `failed` for it or is lost. After any
history, for a stream that is on the server and has not failed (`State.holds`):
* while the session waits for its end, a request about the stream is outstanding, so the device
  waits for the server and never for nothing;
* whatever the next input is, afterwards the stream is still there, or the session no longer waits
  for it: the device never drops a stream without the report.
A stream that is not on the server is the silent device's, which reports its end. This does not
say that the server answers; if it does not, the driver loses the device (`Input.lose`) or gives
the stream up (`Input.expire`). -/
def pulse_stream_ends_are_answered : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ key, h.state.holds key = true →
    (key ∈ h.state.session.leaving → ∃ e ∈ h.state.client.phase.pending, e.key = key) ∧
    ∀ i : Input, (h.state.step i).state.holds key = true ∨
      key ∉ (h.state.step i).state.session.leaving

/-- PRIMARY SPEC
M-10: at most two requests are outstanding for a stream, however often the app pauses, resumes,
clears or asks for the position: the client never has more than two unanswered requests that
belong to the same stream key. -/
def pulse_stream_requests_bounded : Prop :=
  ∀ (lim : Limits) (h : History lim), Reached lim h → ∀ key,
    (h.state.client.phase.pending.filter (·.key = key)).length ≤ 2

end LeanGtk.Spec
