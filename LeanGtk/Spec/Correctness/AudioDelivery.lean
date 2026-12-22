import LeanGtk.Audio.Stream

/-!
# What a sound stream delivers (Plan.md §4.15 M-5, M-8, M-10, §5.10)

A history starts with a stream made by the checked constructor `Audio.Stream.create` and
applies any list of operations: requests of the app (write, pause, flush, gain, stop) and
events of the device (started, failed, ran dry, takes with credit, demands).
`Audio.Stream.History` records `written` (the frames of the writes that were not refused),
`slots` (what each frame time of the device got: a queued frame with the gain in force, or
silence), `played` (the queued frames among the slots) and `sent` (the bytes the operations
returned for the device). A frame is the list of its bytes in the app's format.

These statements are about the pure path. What a server does with the bytes is not claimed.
-/

namespace LeanGtk.Spec

/-! ## Over every history -/

/-- PRIMARY SPEC
What is sent is what was queued. After any operations on a new stream, the bytes handed to
the device are, one after the other: for each frame that left the queue, that frame scaled by
the gain in force when it left and converted to the device's layout and format; and for each
frame that was missing when a device had to be fed, one frame of silence in the device's
format. The frames that left the queue, followed by those still queued, are frames the app
wrote, in the order written, none twice; when no frame was dropped they are all of them
(M-8). -/
def audio_stream_sends_what_was_queued : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cfg : Audio.StreamConfig) (device : Audio.DeviceFormat)
    (st : Audio.Stream lim), Audio.Stream.create lim s cfg device = .ok st →
    ∀ ops : List Audio.Stream.Op,
      let h := Audio.Stream.History.run { stream := st } ops
      h.sent = h.slots.flatMap (fun
        | .sound gain frame => Audio.deviceFrame s device gain frame
        | .silence => Audio.silentFrame (device.spec s)) ∧
      h.played = h.slots.filterMap (fun
        | .sound _ frame => some frame
        | .silence => none) ∧
      (h.played ++ h.stream.contents).Sublist h.written ∧
      (h.stream.status.dropped = 0 → h.played ++ h.stream.contents = h.written)

/-- PRIMARY SPEC
Sound goes through untouched when nothing asks for a change. When the device takes the app's
own format and grants credit, the gain is never set to anything but unity, and no frame was
dropped, then the bytes sent followed by the bytes still queued are exactly the bytes written.
So the bytes sent are a prefix of the bytes written, and all of them once the stream has
closed (M-8). -/
def audio_stream_passes_bytes_through : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cfg : Audio.StreamConfig) (st : Audio.Stream lim),
    Audio.Stream.create lim s cfg s.deviceFormat = .ok st →
    ∀ ops : List Audio.Stream.Op,
      (∀ g, .gain g ∈ ops → g = 65536) → (∀ n, .demand n ∉ ops) →
      let h := Audio.Stream.History.run { stream := st } ops
      h.stream.status.dropped = 0 →
        h.sent ++ h.stream.contents.flatten = h.written.flatten ∧
          h.sent <+: h.written.flatten ∧
          (h.stream.isClosed = true → h.sent = h.written.flatten)

/-- PRIMARY SPEC
The status of a stream accounts for every frame. After any operations on a new stream, the
frames accepted are the frames delivered, plus those queued, plus those dropped, and no more
are queued than the cap, which is the configured time in whole frames and within the limit for
sound queues. The counters are true: accepted is the number of frames written, delivered the
number of queued frames the device got (silence not counted), queued the number of frames in
the queue, and underruns the number of gaps in the sound while the stream was expecting it: the
reports of a credit device, and the demands that came up short in a gap not yet counted
(`audio_stream_one_underrun_per_gap`, M-5). -/
def audio_stream_status_accounts_for_every_frame : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cfg : Audio.StreamConfig) (device : Audio.DeviceFormat)
    (st : Audio.Stream lim), Audio.Stream.create lim s cfg device = .ok st →
    ∀ ops : List Audio.Stream.Op,
      let h := Audio.Stream.History.run { stream := st } ops
      let r := h.stream.status
      r.accepted = r.delivered + r.queued + r.dropped ∧
        r.queued ≤ h.stream.cap ∧ h.stream.cap = Audio.framesOfDuration s.rate cfg.maxQueue ∧
        h.stream.cap ≤ lim.audioQueue ∧
        r.accepted = h.written.length ∧ r.delivered = h.played.length ∧
        r.queued = h.stream.contents.length ∧ r.underruns = h.short

/-! ## The way of a frame -/

/-- PRIMARY SPEC
A buffer goes to the device frame by frame: the frames of the rendered buffer are the frames
of the buffer, each decoded, scaled sample by sample to `⌊x · gain / 65536⌋` saturated to
`[−32768, 32767]`, laid out for the device's channels (stereo to mono is the floor of the
average of left and right, mono to stereo copies), and encoded in the device's format. The
rate and the number of frames stay. With unity gain and the same format on both sides the
buffer is unchanged, bit for bit; silence stays exact silence (M-8, M-1, M-2). -/
def audio_stream_renders_each_frame : Prop :=
  (∀ (d : Audio.DeviceFormat) (gain : Nat) (p : Audio.Pcm),
    (Audio.render d gain p).spec = ⟨p.spec.rate, d.channels, d.format⟩ ∧
      (Audio.render d gain p).frames = p.frames ∧
      Audio.framesOf (Audio.render d gain p) = (Audio.framesOf p).map fun f =>
        let xs := (p.spec.format.decodeList f).map fun x =>
          max (-32768) (min 32767 (x * (gain : Int) / 65536))
        d.format.encodeList (match p.spec.channels, d.channels, xs with
          | .stereo, .mono, [l, r] => [(l + r) / 2]
          | .mono, .stereo, [x] => [x, x]
          | _, _, xs => xs)) ∧
  (∀ p : Audio.Pcm, Audio.render p.spec.deviceFormat 65536 p = p) ∧
  ∀ (d : Audio.DeviceFormat) (gain : Nat) (s : Audio.Spec) (n : Nat),
    Audio.render d gain (Audio.Pcm.silence s n) = Audio.Pcm.silence (d.spec s) n

/-! ## Devices -/

/-- PRIMARY SPEC
A device that grants credit never gets more than its credit and never a partial frame or
padding. For `credit` bytes a stream that is started, not paused and not closed gives its
oldest queued frames, as many as the credit covers whole or as are queued, scaled and
converted; any other stream gives nothing. The frames given leave the queue and count as
delivered; nothing is dropped and no underrun is counted (M-7, M-8, M-5). -/
def audio_stream_take_stays_within_credit : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (credit : Nat),
    let given := if st.started = true ∧ st.paused = false ∧ st.isClosed = false then
      st.contents.take (credit / st.deviceSpec.frameBytes) else []
    let r := st.take credit
    r.1.spec = st.deviceSpec ∧ r.1.bytes.size ≤ credit ∧
      r.1.bytes.size = given.length * st.deviceSpec.frameBytes ∧
      r.1.bytes.data.toList = given.flatMap (Audio.deviceFrame st.spec st.device st.gain) ∧
      given ++ r.2.contents = st.contents ∧
      r.2.status.accepted = st.status.accepted ∧
      r.2.status.delivered = st.status.delivered + given.length ∧
      r.2.status.dropped = st.status.dropped ∧ r.2.status.underruns = st.status.underruns

/-- PRIMARY SPEC
A device that must be fed gets exactly the frames it asks for. A demand for more frames than
the limit for sound queues is refused. Any other demand gives `n` frames in the device's
format: the oldest queued frames, scaled and converted, when the stream is started, not paused
and not closed, then silence for the missing ones. One underrun is counted when fewer than `n`
frames were queued while the stream was also live, the app had written since it was opened or
last flushed, and the gap had not been counted before (`dry`); so never before the first write,
while paused, while draining or when closed (M-5, M-8). -/
def audio_stream_demand_is_exact : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (n : Nat),
    (lim.audioQueue < n →
      st.demand n = .error (.limitExceeded .audioQueue n lim.audioQueue)) ∧
    (n ≤ lim.audioQueue → ∃ (p : Audio.Pcm) (st' : Audio.Stream lim),
      st.demand n = .ok (p, st') ∧
      let given := if st.started = true ∧ st.paused = false ∧ st.isClosed = false then
        st.contents.take n else []
      p.spec = st.deviceSpec ∧ p.frames = n ∧
        Audio.framesOf p = given.map (Audio.deviceFrame st.spec st.device st.gain) ++
          List.replicate (n - given.length) (Audio.silentFrame st.deviceSpec) ∧
        given ++ st'.contents = st.contents ∧
        st'.status.accepted = st.status.accepted ∧
        st'.status.delivered = st.status.delivered + given.length ∧
        st'.status.dropped = st.status.dropped ∧
        st'.status.underruns = st.status.underruns +
          if (st.started = true ∧ st.paused = false ∧ st.phase = .live ∧ st.primed = true ∧
            st.dry = false) ∧ st.status.queued < n then 1 else 0)

/-- PRIMARY SPEC
One gap in the sound is one underrun, however often the device asks during it.
* Take any stream and any operations among which the app writes no frame and no credit device
  reports that it ran dry. They add at most one underrun, and none if the gap was counted before
  (`dry`).
* A demand that comes up short while sound is expected (the stream is started, not paused, live,
  and was written to since it was opened or last flushed) leaves the gap counted. So does the
  report of a credit device when nothing is queued: the silent device that takes over from it
  counts nothing more.
* A write that is accepted and has a frame ends the gap: the next one counts again.
(M-5) -/
def audio_stream_one_underrun_per_gap : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim),
    (∀ ops : List Audio.Stream.Op,
      (∀ op ∈ ops, op ≠ .underflow ∧ ∀ b, op = .write b → b.size = 0) →
      let st' := (Audio.Stream.History.run { stream := st } ops).stream
      st'.status.underruns ≤ st.status.underruns + 1 ∧
        (st.dry = true → st'.status.underruns = st.status.underruns)) ∧
    ((st.started = true ∧ st.paused = false ∧ st.phase = .live ∧ st.primed = true) →
      (∀ n p st', st.demand n = .ok (p, st') → st.status.queued < n → st'.dry = true) ∧
      (st.status.queued = 0 → st.deviceUnderflow.dry = true)) ∧
    ∀ b st', st.write b = .ok st' → b.size ≠ 0 → st'.dry = false

/-- PRIMARY SPEC
A stream that is paused, closed or empty is quiet: whatever credit a device grants, it gets no
bytes and the stream does not change. The test for this is exact about its three causes
(M-10). -/
def audio_stream_quiescent_sends_nothing : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim),
    (st.quiescent = true ↔
      st.paused = true ∨ st.isClosed = true ∨ st.contents = []) ∧
    (st.quiescent = true → ∀ credit : Nat,
      (st.take credit).1.bytes.size = 0 ∧ (st.take credit).2 = st)

/-! ## Requests -/

/-- PRIMARY SPEC
A write is taken whole or refused whole. It is taken exactly when the stream has not been
stopped, the bytes are within the limit for one write, and they are a whole number of frames.
Then its frames count as accepted, and the queue holds what the overflow policy keeps of the
old frames followed by the new ones; delivered frames, gain and state do not change. A refused
write gives an error and no new stream (M-5). -/
def audio_stream_write_is_checked : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (b : ByteArray),
    ((∃ st', st.write b = .ok st') ↔
      st.phase = .live ∧ b.size ≤ lim.audioWrite ∧ b.size % st.spec.frameBytes = 0) ∧
    ∀ st', st.write b = .ok st' →
      ∃ frames : List (List UInt8), frames.flatten = b.data.toList ∧
        (∀ f ∈ frames, f.length = st.spec.frameBytes) ∧
        st'.contents = Audio.Queue.keep st.policy st.cap st.contents frames ∧
        st'.status.accepted = st.status.accepted + frames.length ∧
        st'.status.delivered = st.status.delivered ∧ st'.gain = st.gain ∧
        st'.status.state = st.status.state

/-- PRIMARY SPEC
Stopping ends a stream as asked. With a drain, a stream that has frames queued keeps them and
goes on; it closes, drained, exactly when a take or a demand hands out its last one. With
nothing queued it closes at once, drained. Without a drain it closes at once, not drained, and
what was queued is dropped and counted. After either, writes are refused; a closed stream has
nothing queued and stopping it again changes nothing (M-5, M-8). -/
def audio_stream_stop_drains_or_drops : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim),
    (st.isClosed = false →
      (st.stop true).contents = st.contents ∧
      (st.stop true).status.dropped = st.status.dropped ∧
      (st.stop true).phase = (if st.contents = [] then .closed true else .draining) ∧
      (st.stop false).phase = .closed false ∧
      (st.stop false).status.dropped = st.status.dropped + st.status.queued) ∧
    (st.isClosed = true → st.contents = [] ∧ ∀ drain, st.stop drain = st) ∧
    (∀ drain b, (st.stop drain).write b = .error Audio.Stream.stopped) ∧
    (st.phase = .draining →
      (∀ credit, (st.take credit).2.phase =
        if (st.take credit).2.contents = [] then .closed true else .draining) ∧
      ∀ n p st', st.demand n = .ok (p, st') →
        st'.phase = if st'.contents = [] then .closed true else .draining)

/-- PRIMARY SPEC
A failed device does not stop the stream. The app sees the state "failed" with the first
reason, unless the stream has closed; the counters, the queue, the gain, the pause and the
stage of a drain do not change; and a stream that is neither paused nor closed goes on giving
its frames to the device that takes the place of the failed one (M-5, M-8). -/
def audio_stream_survives_a_failed_device : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (reason : String),
    let st' := st.deviceFailed reason
    st'.status = { st.status with
        state := if st.isClosed then .closed else .failed (st.failure.getD reason) } ∧
      st'.contents = st.contents ∧ st'.gain = st.gain ∧ st'.paused = st.paused ∧
      st'.phase = st.phase ∧ st'.serving = (!st.paused && !st.isClosed)

/-- PRIMARY SPEC
A stream can be opened exactly when its format is in scope and its latency target and queue
cap, in frames rounded down, are each at least one frame and within the limit for sound
queues; nothing is clamped. A new stream is waiting for its device, is empty, has unity gain
and all counters 0, and has the format, target, cap and policy asked for (M-1, M-5). -/
def audio_stream_creation : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cfg : Audio.StreamConfig) (device : Audio.DeviceFormat),
    ((∃ st, Audio.Stream.create lim s cfg device = .ok st) ↔
      (8000 ≤ s.rate ∧ s.rate ≤ lim.audioRate) ∧
      (0 < cfg.latency * s.rate / 1000000000 ∧
        cfg.latency * s.rate / 1000000000 ≤ lim.audioQueue) ∧
      0 < cfg.maxQueue * s.rate / 1000000000 ∧
        cfg.maxQueue * s.rate / 1000000000 ≤ lim.audioQueue) ∧
    ∀ st, Audio.Stream.create lim s cfg device = .ok st →
      st.spec = s ∧ st.device = device ∧ st.latency = cfg.latency * s.rate / 1000000000 ∧
        st.cap = cfg.maxQueue * s.rate / 1000000000 ∧ st.policy = cfg.overflow ∧
        st.gain = 65536 ∧ st.contents = [] ∧ st.status = { state := .starting }

/-! ## Supporting facts -/

/-- SECONDARY SPEC
The requests that only set something move no frame. A pause, a change of gain and the start
of the device leave the queue and every counter as they were. A flush empties the queue and
counts what it held as dropped, and changes no other counter; it ends a drain, not drained
(M-5). -/
def audio_stream_controls_move_no_frame : Prop :=
  ∀ (lim : Limits) (st : Audio.Stream lim) (p : Bool) (g : Nat),
    (st.setPaused p).contents = st.contents ∧
      (st.setPaused p).status = { st.status with state := (st.setPaused p).state } ∧
      (st.setPaused p).paused = p ∧
      (st.setGain g).contents = st.contents ∧ (st.setGain g).status = st.status ∧
      (st.setGain g).gain = g ∧
      st.deviceStarted.contents = st.contents ∧
      st.deviceStarted.status = { st.status with state := st.deviceStarted.state } ∧
      st.flush.contents = [] ∧
      st.flush.status = { st.status with
        state := st.flush.state, queued := 0
        dropped := st.status.dropped + st.status.queued } ∧
      st.flush.phase = if st.phase = .draining then .closed false else st.phase

end LeanGtk.Spec
