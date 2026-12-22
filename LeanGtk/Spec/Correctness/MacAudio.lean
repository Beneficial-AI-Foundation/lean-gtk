import LeanGtk.Backend.Audio.Mac

/-!
# The macOS sound device (Plan.md §4.15 M-7, M-8, M-9, M-10)

`Audio.Mac.State` stands between the sound session and the native ring buffers. Its inputs are
requests of the app, the replies of the native calls, which are not trusted, and the passing of
time; its outputs are commands for the native side. "Reachable" means: from a machine without
streams by any inputs in any order, sensible or not.

Nothing here is about the C code or AudioToolbox: `Tests/Backend/MacAudio.c` tests the shim.
-/

namespace LeanGtk.Spec

open Audio.Mac (Command Input Report State)

/-- PRIMARY SPEC
Nothing is written that does not fit. Whatever state the machine is in and whatever happens,
one step writes at most once, and only in reply to a status that was decoded: the write is for
the same stream, is not empty, is a whole number of frames in the format of that stream, and
is at most the room that the status reports, which is the capacity of the ring less the frames
written and not yet taken (M-7). -/
def audio_mac_writes_fit_the_ring : Prop :=
  ∀ (lim : Limits) (st : State lim) (i : Input),
    ((st.step i).commands.filter fun c => c matches .write _ _).length ≤ 1 ∧
    ∀ k b, .write k b ∈ (st.step i).commands →
      ∃ bytes r l, i = .status k bytes ∧ Report.decode bytes = .ok r ∧ st.find k = some l ∧
        0 < b.size ∧ b.size % l.spec.frameBytes = 0 ∧
        b.size ≤ (r.capacity - (r.written - r.taken)) * l.spec.frameBytes

/-- PRIMARY SPEC
What is written is what the session sent. After any inputs, the session inside the machine is a
session that got exactly the app's requests, in order, with some device events between them. For
every stream, the bytes of all writes to its ring are, one after the other, the first bytes that
this session handed out for the stream; and they are all of them for as long as the stream is on
the device. (After a failure the rest goes to the silent device.) What a session hands out is
the subject of `audio_stream_sends_what_was_queued` (M-8). -/
def audio_mac_writes_what_the_session_sent : Prop :=
  ∀ (lim : Limits) (output : Option Audio.DeviceFormat) (inputs : List Input),
    let h := Audio.Mac.History.run { state := .start lim output } inputs
    ∃ given : List Audio.Input,
      let s := Audio.Session.History.run { session := .empty lim output } given
      s.session = h.state.session ∧
        given.filterMap Audio.Input.request? = inputs.filterMap Input.request? ∧
        ∀ k, Audio.Mac.written k h.commands <+: s.sent k ∧
          ((h.state.find k).isSome = true → Audio.Mac.written k h.commands = s.sent k)

/-- PRIMARY SPEC
A status is believed only when it makes sense. Decoding any bytes gives an error or a report
from exactly 64 bytes whose ring has 1 to 2²⁰ frames, whose positions are in order (finished ≤
taken ≤ written, flushed ≤ written), whose ring holds no more than its capacity, and whose
counts are below 2⁶². When a status comes for a stream on the device, one of two things
happens. Either the stream leaves the device,
and the only command is to close it. Or the bytes decoded, there is no error of
AudioToolbox, the frames written are those the machine wrote, and compared with the report
before, the capacity is the same and no position or counter went backwards; and this report is
the one the next is compared with (M-9). -/
def audio_mac_status_is_checked : Prop :=
  (∀ (bytes : ByteArray) (r : Report), Report.decode bytes = .ok r →
    bytes.size = 64 ∧ 0 < r.capacity ∧ r.capacity ≤ 1048576 ∧
      r.finished ≤ r.taken ∧ r.taken ≤ r.written ∧ r.flushed ≤ r.written ∧
      r.written - r.taken ≤ r.capacity ∧
      r.written < 2 ^ 62 ∧ r.underruns < 2 ^ 62 ∧ r.silence < 2 ^ 62) ∧
  ∀ (lim : Limits) (st : State lim) (k : Audio.StreamKey) (bytes : ByteArray)
    (l : Audio.Mac.Line), st.find k = some l →
    let after := st.step (.status k bytes)
    (after.state.find k = none ∧ after.commands = [.close k]) ∨
      ∃ r l', Report.decode bytes = .ok r ∧ after.state.find k = some l' ∧ l'.last = some r ∧
        r.error = 0 ∧ r.written = l.written ∧ r.capacity ≤ l.ring ∧
        ∀ old, l.last = some old →
          r.capacity = old.capacity ∧ old.written ≤ r.written ∧ old.taken ≤ r.taken ∧
            old.flushed ≤ r.flushed ∧ old.finished ≤ r.finished ∧
            old.underruns ≤ r.underruns ∧ old.silence ≤ r.silence

/-- PRIMARY SPEC
Nothing playing, nothing to do. When the session needs no clock (no stream is started, not
paused and not ended with frames queued or sound expected) and no stream is being drained on
the device, the machine asks for no next look, and letting any time pass gives no command and
changes neither the session nor the silent device (M-10). -/
def audio_mac_rests_when_nothing_plays : Prop :=
  ∀ (lim : Limits) (st : State lim), st.session.needsClock = false →
    (∀ l ∈ st.lines, l.draining = false) →
    st.nextTick = none ∧ ∀ d, (st.step (.advance d)).commands = [] ∧
      (st.step (.advance d)).state.session = st.session ∧
      (st.step (.advance d)).state.silent = st.silent

/-- PRIMARY SPEC
Every end is answered. In every reachable machine, a stream that has ended and that the session
still waits for is being drained on the device, and the machine asks for its next look. Each
status that then comes for it, whatever its bytes, either ends the wait, with the stream off the
device and its place in the session free, or lowers `patience`, a natural number: so a
row of at most that many statuses ends the wait. A failed call ends it at once. The condition is
that the driver lets the time asked for pass and replies to each `status` (M-10). -/
def audio_mac_every_end_is_answered : Prop :=
  (∀ (lim : Limits) (output : Option Audio.DeviceFormat) (inputs : List Input),
    let st := (Audio.Mac.History.run { state := .start lim output } inputs).state
    ∀ k ∈ st.session.leaving,
      (∃ l, st.find k = some l ∧ l.draining = true) ∧ st.nextTick.isSome = true) ∧
  ∀ (lim : Limits) (st : State lim) (k : Audio.StreamKey) (l : Audio.Mac.Line),
    st.find k = some l → l.draining = true →
    (∀ bytes, let after := (st.step (.status k bytes)).state
      (after.find k = none ∧ k ∉ after.session.leaving) ∨
        ∃ l', after.find k = some l' ∧ l'.draining = true ∧ l'.patience < l.patience) ∧
    ∀ reason, let after := (st.step (.failed k reason)).state
      after.find k = none ∧ k ∉ after.session.leaving

/-- SECONDARY SPEC
The replies come to an end. Every command that follows from the reply to a command has a lower
rank, and ranks are 1 to 3. So the three rounds of `Audio.Mac.run` leave no command out
(S-1; Plan.md §5.10). -/
def audio_mac_replies_come_to_an_end : Prop :=
  (∀ c : Command, 1 ≤ c.rank ∧ c.rank ≤ 3) ∧
  ∀ (lim : Limits) (st : State lim) (c : Command) (i : Input), c.Answers i →
    ∀ c' ∈ (st.step i).commands, c'.rank < c.rank

end LeanGtk.Spec
