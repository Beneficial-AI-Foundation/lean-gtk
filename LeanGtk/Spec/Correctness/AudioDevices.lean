import LeanGtk.Backend.Audio.Null

/-!
# The null device, the capture device and the rig (Plan.md §4.15 M-1, M-5, M-8, M-10, M-11)

`Audio.Null.Device` plays to nobody against a clock, `Audio.Null.Capture` records what it was
given, and `Audio.Null.Rig` joins them with a session. Statements about a rig are about every
rig that comes from a fresh one (`Rig.start`) by any operations: requests of the app, events
from outside such as the loss of a real device, and advances of the time, in any order
(`Rig.run`). Times are nanoseconds, rates are frames per second.
-/

namespace LeanGtk.Spec

open Audio.Null (Device Rig Track wants)

/-- PRIMARY SPEC
The null device does not drift. For any device, any choice of the streams whose time runs, and
any list of durations, letting the time pass piece by piece leaves the device in the same state
as letting the sum pass at once. The clock of a running line then stands at exactly the frames
of the whole time: its position in billionths of a frame has grown by the time multiplied with
the rate. The other clocks stand still (M-1). -/
def audio_null_device_does_not_drift : Prop :=
  ∀ (dev : Device) (runs : Audio.StreamKey → Bool) (d : Nat) (ds : List Nat),
    ds.foldl (fun dev d => dev.advance runs d) (dev.advance runs d) =
        dev.advance runs (d + ds.sum) ∧
      (dev.advance runs d).lines.map (fun l => (l.key, l.clock.frames * 1000000000 + l.clock.rem)) =
        dev.lines.map (fun l => (l.key, l.clock.frames * 1000000000 + l.clock.rem +
          if runs l.key then d * l.rate else 0))

/-- PRIMARY SPEC
Time plays exactly the frames due, however it is cut. Take any reachable rig and a stream in
it that wants time: it is started, not paused and not ended, and has frames queued or expects
sound. There is a part of a frame, `carried` billionths, such that after any list of advances
with the total `t` nanoseconds, the first `n = ⌊(carried + t · rate) / 10⁹⌋` of its queued
frames have been played, in order: they are gone from the queue and counted as delivered, the
others are still queued, and nothing was accepted or dropped. This holds also for an advance
after a long pause of the process, although one advance asks for at most `Lim.audioQueue`
frames: a queue never holds more (M-1, M-5). -/
def audio_null_device_plays_the_frames_due : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (limit : Option Nat)
    (ops : List Rig.Op),
    let r := (Rig.start lim output limit).run ops
    ∀ e ∈ r.session.entries, e.stream.wantsTime = true →
      ∃ carried < 1000000000, ∀ advances : List Nat,
        let r' := advances.foldl Rig.advance r
        let n := (carried + advances.sum * e.stream.spec.rate) / 1000000000
        ∃ e' ∈ r'.session.entries, e'.key = e.key ∧ e'.id = e.id ∧
          e'.stream.contents = e.stream.contents.drop n ∧
          e'.stream.status.delivered =
            e.stream.status.delivered + min n e.stream.contents.length ∧
          e'.stream.status.accepted = e.stream.status.accepted ∧
          e'.stream.status.dropped = e.stream.status.dropped

/-- PRIMARY SPEC
A drain ends, in a stated time. Take any reachable rig and a stream in it that was stopped with
a drain, still has `q` frames queued, and is not paused. After any advances whose total is at
least the time of `q` frames (`total · rate ≥ q · 10⁹`), the stream has ended and every one of
these frames was played: the state is closed, nothing is queued, `q` more frames are delivered
and none dropped. The device then holds no line for it, and the session waits for no stream to
leave (M-5, M-7). -/
def audio_null_device_drains_end : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (limit : Option Nat)
    (ops : List Rig.Op),
    let r := (Rig.start lim output limit).run ops
    ∀ e ∈ r.session.entries, e.stream.phase = .draining → e.stream.started = true →
      e.stream.paused = false →
      ∀ advances : List Nat,
        e.stream.contents.length * 1000000000 ≤ advances.sum * e.stream.spec.rate →
        let r' := advances.foldl Rig.advance r
        ∃ e' ∈ r'.session.entries, e'.key = e.key ∧ e'.stream.phase = .closed true ∧
          e'.stream.status.state = .closed ∧ e'.stream.status.queued = 0 ∧
          e'.stream.status.delivered =
            e.stream.status.delivered + e.stream.contents.length ∧
          e'.stream.status.dropped = e.stream.status.dropped ∧
          (∀ l ∈ r'.device.lines, l.key ≠ e.key) ∧ r'.session.leaving = []

/-- PRIMARY SPEC
The null device answers at once and never fails. It answers an `open` with `started`, and every
`drain` and every `close` with `closed`, for the same key, also when it has no such stream; to
the other actions it has no answer. After an `open` it has exactly one line for the key, at the
rate of the format and with its clock at zero; after a `drain` or a `close` it has none (M-7,
§5.10). -/
def audio_null_device_answers_at_once : Prop :=
  ∀ (dev : Device) (k : Audio.StreamKey),
    (∀ id spec latency cap,
      Device.answer (.open k id spec latency cap) = some (.started k) ∧
        ((dev.act (.open k id spec latency cap)).lines.filter (·.key == k)).map
          (fun l => (l.rate, l.clock)) = [(spec.rate, {})]) ∧
    Device.answer (.drain k) = some (.closed k) ∧
    Device.answer (.close k) = some (.closed k) ∧
    (∀ l ∈ (dev.act (.drain k)).lines, l.key ≠ k) ∧
    (∀ l ∈ (dev.act (.close k)).lines, l.key ≠ k) ∧
    (∀ paused, Device.answer (.cork k paused) = none) ∧
    Device.answer (.flush k) = none ∧ Device.answer (.ready k) = none

/-- PRIMARY SPEC
The loop between session and device ends. After any request or event given to any rig, two
rounds in which the session hears the answers of the device are enough: the device then has
nothing more to say. In every reachable rig the two sides agree: the device has a line exactly
for each stream that has not ended, at the rate of that stream; so it has at most
`Lim.audioStreams` lines; and no ended stream is waiting for the device to report its end
(M-5, M-7). -/
def audio_rig_settles : Prop :=
  ∀ (lim : Limits),
    (∀ (r : Rig lim) (i : Audio.Input),
      let first := (r.input i).1.round (r.input i).2
      let second := first.1.round first.2
      second.2 = [] ∧ Rig.settle (r.input i) = second.1) ∧
    ∀ (output : Option Audio.DeviceFormat) (limit : Option Nat) (ops : List Rig.Op),
      let r := (Rig.start lim output limit).run ops
      (∀ k rate, (∃ l ∈ r.device.lines, l.key = k ∧ l.rate = rate) ↔
        ∃ e ∈ r.session.entries, e.key = k ∧ e.stream.isClosed = false ∧
          e.stream.spec.rate = rate) ∧
      r.device.lines.length ≤ lim.audioStreams ∧ r.session.leaving = []

/-- PRIMARY SPEC
The capture device keeps what the streams sent. Take any reachable rig that records at most
`limit` bytes of each stream. Its session is what the app's requests, in order, and some events
of the device lead to. For every stream in it, all the bytes ever handed to the device are the
encoding of the queued frames it played, scaled and converted, with silence where frames were
missing. If the recorder has a track for the stream, the track has the stream's id and the
format of the device; its bytes are at most `limit` and are the first of those handed over, in
order; and `missed` is the number of the others, so when it is 0 the track is complete. Without
a track, nothing was handed over (M-8). -/
def audio_capture_keeps_what_was_sent : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (limit : Nat) (ops : List Rig.Op),
    let r := (Rig.start lim output (some limit)).run ops
    ∃ (c : Audio.Null.Capture) (inputs : List Audio.Input),
      r.capture = some c ∧
      inputs.filterMap Audio.Input.request? = ops.filterMap Rig.Op.request? ∧
      let h := Audio.Session.History.run
        { session := Audio.Session.empty lim output } inputs
      h.session = r.session ∧
      ∀ e ∈ r.session.entries, ∃ spec cfg st0,
        Audio.Stream.create lim spec cfg (output.getD spec.deviceFormat) = .ok st0 ∧
        let t := Audio.Stream.History.run { stream := st0 } (h.ops e.key)
        t.stream = e.stream ∧
        t.sent = t.slots.flatMap (Audio.Stream.Slot.bytes e.stream.spec e.stream.device) ∧
        match c.find e.key with
        | none => t.sent = []
        | some track => track.id = e.id ∧ track.spec = e.stream.deviceSpec ∧
          track.bytes.size ≤ limit ∧
          ∃ rest, t.sent = track.bytes.data.toList ++ rest ∧ rest.length = track.missed

/-- PRIMARY SPEC
With nothing playing, the null device rests. When time matters to no stream of the session
(`needsClock` is false), letting any time pass changes nothing at all: not the session, not a
clock, not the recording. When no stream has frames queued or a gap to be counted (`needsTick` is
false), which is so in that case too, the rig asks for no tick. Otherwise, in a reachable rig, a
tick is asked for after a positive time `t`, which is the first moment at which some such stream
has as many frames due as its line waits for, at least one (M-10). -/
def audio_null_device_rests : Prop :=
  ∀ (lim : Limits),
    (∀ r : Rig lim, r.session.needsTick = false → r.nextTick = none) ∧
    (∀ r : Rig lim, r.session.needsClock = false →
      r.nextTick = none ∧ ∀ d, r.advance d = r) ∧
    ∀ (output : Option Audio.DeviceFormat) (limit : Option Nat) (ops : List Rig.Op),
      let r := (Rig.start lim output limit).run ops
      r.session.needsTick = true → ∃ t, r.nextTick = some t ∧ 0 < t ∧
        (∃ l ∈ r.device.lines, wants r.session l.key = true ∧ 0 < l.period ∧
          l.period ≤ (l.clock.rem + t * l.rate) / 1000000000) ∧
        ∀ d < t, ∀ l ∈ r.device.lines, wants r.session l.key = true →
          (l.clock.rem + d * l.rate) / 1000000000 < l.period

/-- PRIMARY SPEC
The two kinds of device get the same sound. While a stream has at least `n` frames queued, a
device that grants credit for the bytes of `n` frames and a device that must be fed `n` frames
get exactly the same bytes, and leave the stream with the same frames queued, the same status
and in the same phase. So one schedule of demands gives one sound on both, as long as nothing
is missing (M-11). -/
def audio_credit_and_demand_agree : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (n : Nat),
    st.serving = true → n ≤ st.contents.length →
    ∃ p st', st.demand n = .ok (p, st') ∧
      let taken := st.take (st.deviceSpec.bytesOfFrames n)
      taken.1 = p ∧ taken.2.contents = st'.contents ∧ taken.2.status = st'.status ∧
        taken.2.phase = st'.phase

end LeanGtk.Spec
