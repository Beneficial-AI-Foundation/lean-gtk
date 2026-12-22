import LeanGtk.Audio.Request
import LeanGtk.Audio.Convert
import LeanGtk.Audio.Gain
import LeanGtk.Audio.Fast.All
import LeanGtk.Audio.Time

/-!
# The stream machine (Plan.md §4.15 M-5, M-8, M-10, §5.10)

`Audio.Stream lim` is one playback stream: the bounded queue of what the app wrote, the
gain, the conversion to the format of the device, and the life of the stream. It is pure.
The session, the null device, the sound-server client and the macOS driver all drive this
machine, so they deliver the same bytes.

**Formats.** The app writes frames of `Stream.spec`; the device takes `Stream.deviceSpec`,
which has the same rate and may have another layout and sample format (`DeviceFormat`).
Nothing is resampled here. `render` is the way of a buffer to the device: widen to signed
16-bit (exact), apply the gain, convert. An unsigned 8-bit stream is therefore scaled at 16
bits and not in steps of 256. `deviceFrame` says the same of one frame, on lists; it is the
reference in M-8 (`framesOf_render`). Compiled code runs `renderFast`, which leaves out the
steps that change nothing.

**Gain** changes at once, at a frame boundary: every frame handed out after `setGain` has the
new gain, whenever it was written; frames the device already has keep the old one. There is
no ramp, so a large step can click; an app that minds changes the gain in small steps.

**Life** (`Phase`). A stream is `live` until `stop`. A stop with a drain refuses further
writes and goes on until its last frame is handed out; then the stream is `closed true`
(drained). A stop without a drain, or a flush during a drain, drops what is queued, counts
it, and gives `closed false`. A stop with a drain when nothing is queued closes at once.
A write to a draining or closed stream is `Error.invalidArgument`; every other operation on a
closed stream is harmless and moves no frame. A pause also holds a drain. "Drained" says that
the queue is empty: the device may still have to play its own buffer.

**The device** first has to start (`deviceStarted`). When it fails (`deviceFailed`), the
stream keeps the first reason, and counts as started from then on: the caller goes on with a
silent device that takes frames in its place, and the app's writes keep draining
(`docs/sound-plan.md` §4.6).

* `take credit` serves a device that grants credit, in bytes of its own format: whole frames
  only, never above the credit, never padded.
* `demand n` serves a device that must be fed: exactly `n` frames, at most `lim.audioQueue`.
  What is missing is silence.

Neither moves a frame unless the stream is `serving`: started, not paused, not closed.

**Underruns** are counted only while the stream is `expecting` sound: it is serving and live,
and the app has written something since it was opened or last flushed. Silence before the
first write, while paused, after a flush, and at and after the end of a drain is no underrun.
One gap is one underrun, however often a device that must be fed asks during it: after the first
demand that came up short the stream is `dry` until the app writes again. A credit device finds
out about underruns itself, also once for each gap, and reports them with `deviceUnderflow`.

**Histories.** `Stream.History` runs any list of operations and records, apart from the
machine's counters, the frames written, what each frame time of the device got (`Slot`) and
the bytes handed out. `Stream.History.faithful` is M-5 and M-8 over every such run.

**Cost.** Every operation is linear in the frames it moves, at most the cap or the size of
the write; loops are the folds and tail calls of the modules below.
-/

namespace LeanGtk.Audio

/-! ## The way of a frame to the device -/

/-- What a device takes: layout and sample encoding. The rate is the stream's. -/
structure DeviceFormat where
  /-- The channel layout of the device. -/
  channels : Channels := .stereo
  /-- The sample encoding of the device. -/
  format : SampleFormat := .s16le
  deriving DecidableEq, Repr

/-- The default device format (`{}`: stereo, signed 16-bit). -/
instance : Inhabited DeviceFormat := ⟨{}⟩

/-- The device format that takes the frames of `s` as they are. -/
def Spec.deviceFormat (s : Spec) : DeviceFormat := ⟨s.channels, s.format⟩

/-- The format of the frames a device gets for a stream of the format `s`. -/
def DeviceFormat.spec (d : DeviceFormat) (s : Spec) : Spec :=
  { rate := s.rate, channels := d.channels, format := d.format }

/-- Lay the samples of one frame out for another channel layout: stereo to mono is
`mixDown`, the floor of the average; mono to stereo copies; the same layout changes
nothing. -/
def layoutFrame : Channels → Channels → List Int → List Int
  | .stereo, .mono, [l, r] => [mixDown l r]
  | .mono, .stereo, [x] => [x, x]
  | _, _, xs => xs

/-- The reference for one frame on its way to the device: decode the bytes `f` of a frame of
`s`, scale every sample by the gain `g` (`applyGain`: `⌊x · g / 65536⌋`, saturated), lay the
frame out for the channels of `d`, and encode it in the format of `d`. -/
def deviceFrame (s : Spec) (d : DeviceFormat) (g : Nat) (f : List UInt8) : List UInt8 :=
  d.format.encodeList
    (layoutFrame s.channels d.channels ((s.format.decodeList f).map (applyGain g)))

/-- A buffer on its way to the device: widened to signed 16-bit, scaled by the gain, and
converted to the layout and format of the device (`framesOf_render`). -/
def render (d : DeviceFormat) (g : Nat) (p : Pcm) : Pcm :=
  ((p.toFormat .s16le).gain g).convert d.channels d.format

/-- `render` without the steps that change nothing: with unity gain and equal formats it
returns the buffer itself. -/
def renderFast (d : DeviceFormat) (g : Nat) (p : Pcm) : Pcm :=
  let q :=
    if g = unityGain then p
    else (if p.spec.format = .s16le then p else p.toFormat .s16le).gain g
  if q.spec.channels = d.channels ∧ q.spec.format = d.format then q
  else q.convert d.channels d.format

/-- Widening to signed 16-bit keeps every sample. -/
theorem sample_toFormat_s16le (p : Pcm) (f c : Nat) :
    (p.toFormat .s16le).sample f c = p.sample f c := by
  unfold Pcm.sample
  rw [Pcm.sampleAt_eq_getD, Pcm.sampleAt_eq_getD, Pcm.samples_toFormat_s16le]
  rfl

/-- Widening before a conversion changes nothing. -/
theorem convert_toFormat_s16le (p : Pcm) (ch : Channels) (fmt : SampleFormat) :
    (p.toFormat .s16le).convert ch fmt = p.convert ch fmt := by
  have hr : (p.toFormat .s16le).remix ch = p.remix ch := by
    funext f c
    unfold Pcm.remix
    simp only [sample_toFormat_s16le, Pcm.spec_toFormat]
  unfold Pcm.convert
  rw [hr, Pcm.frames_toFormat, Pcm.spec_toFormat]

/-- Compiled code runs `renderFast` (Plan.md §3.6). -/
@[csimp] theorem render_eq_renderFast : @render = @renderFast := by
  funext d g p
  have key : ∀ q : Pcm, q.convert d.channels d.format =
      if q.spec.channels = d.channels ∧ q.spec.format = d.format then q
      else q.convert d.channels d.format := by
    intro q
    split
    · rename_i h; rw [← h.1, ← h.2]; exact q.convert_self
    · rfl
  unfold render renderFast
  dsimp only
  rw [← key]
  split
  · rename_i h; rw [h, Pcm.gain_unity, convert_toFormat_s16le]
  · split
    · rename_i h
      have := p.toFormat_self
      rw [h] at this
      rw [this]
    · rfl

/-- A rendered buffer has the device's format. -/
@[simp] theorem spec_render (d : DeviceFormat) (g : Nat) (p : Pcm) :
    (render d g p).spec = d.spec p.spec := rfl

/-- Rendering keeps the frame count. -/
@[simp] theorem frames_render (d : DeviceFormat) (g : Nat) (p : Pcm) :
    (render d g p).frames = p.frames := by
  simp [render]

/-- Silence is rendered as silence, whatever the gain. -/
theorem render_silence (d : DeviceFormat) (g : Nat) (s : Spec) (n : Nat) :
    render d g (Pcm.silence s n) = Pcm.silence (d.spec s) n := by
  unfold render Pcm.toFormat
  rw [Pcm.convert_silence, Pcm.gain_silence, Pcm.convert_silence]
  rfl

/-- Decoding the bytes of frame `i` gives the samples of frame `i`. -/
theorem decodeList_framesOf (p : Pcm) (i : Nat) (h : i < (framesOf p).length) :
    p.spec.format.decodeList (framesOf p)[i] =
      (List.range p.spec.channels.count).map (p.sample i) := by
  have hi : i < p.frames := by rw [length_framesOf] at h; exact h
  have e : (framesOf p)[i] =
      (p.bytes.data.toList.drop (i * p.spec.channels.count * p.spec.format.width)).take
        (p.spec.channels.count * p.spec.format.width) := by
    unfold framesOf cutEvery
    simp [Spec.frameBytes, Nat.mul_assoc]
  rw [e, SampleFormat.decodeList_take, SampleFormat.decodeList_drop, ← Pcm.samples_eq_decodeList]
  have hle : (i + 1) * p.spec.channels.count ≤ p.sampleCount := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hle
  apply List.ext_getElem
  · simp; omega
  · intro c h1 h2
    have hc : c < p.spec.channels.count := by simpa using h2
    have hk : i * p.spec.channels.count + c < p.samples.length := by
      rw [Pcm.length_samples]; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [Pcm.sample_eq_getD _ _ hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl

/-- The bytes of frame `i` are its samples, encoded. -/
theorem getElem_framesOf (p : Pcm) (i : Nat) (h : i < (framesOf p).length) :
    (framesOf p)[i] =
      p.spec.format.encodeList ((List.range p.spec.channels.count).map (p.sample i)) := by
  rw [← decodeList_framesOf p i h, SampleFormat.encodeList_decodeList]
  rw [length_of_mem_framesOf (List.getElem_mem h)]
  exact Nat.mul_mod_left _ _

/-- Encoding quantises by itself. -/
theorem encodeList_map_quantize (f : SampleFormat) (xs : List Int) :
    f.encodeList (xs.map f.quantize) = f.encodeList xs := by
  rw [← SampleFormat.decodeList_encodeList, SampleFormat.encodeList_decodeList]
  rw [SampleFormat.length_encodeList]
  exact Nat.mul_mod_left _ _

/-- M-8 for one buffer: rendering a buffer renders each of its frames, in order. -/
theorem framesOf_render (d : DeviceFormat) (g : Nat) (p : Pcm) :
    framesOf (render d g p) = (framesOf p).map (deviceFrame p.spec d g) := by
  have hg : ∀ f c, ((p.toFormat .s16le).gain g).sample f c = applyGain g (p.sample f c) := by
    intro f c
    rw [Pcm.sample_gain, sample_toFormat_s16le]
    exact SampleFormat.quantize_of_carries
      (SampleFormat.carries_s16le (applyGain_inRange _ _))
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < (framesOf p).length := by simpa using h2
    have hf : i < ((p.toFormat .s16le).gain g).frames := by simpa using hi
    rw [getElem_framesOf, List.getElem_map]
    unfold deviceFrame
    rw [decodeList_framesOf p i hi]
    show d.format.encodeList ((List.range d.channels.count).map _) = _
    have e : (List.range d.channels.count).map ((render d g p).sample i) =
        ((List.range d.channels.count).map
          (((p.toFormat .s16le).gain g).remix d.channels i)).map d.format.quantize := by
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      exact Pcm.sample_convert _ hf (List.mem_range.mp hc)
    rw [e, encodeList_map_quantize]
    congr 1
    unfold Pcm.remix
    simp only [hg, Pcm.spec_gain, Pcm.spec_toFormat]
    cases p.spec.channels <;> cases d.channels <;>
      simp [layoutFrame, Channels.count, List.range_succ]

/-- With unity gain and the device's format equal to the stream's, a frame goes out as it
came in, bit for bit. -/
theorem deviceFrame_unity (s : Spec) {f : List UInt8} (h : f.length = s.frameBytes) :
    deviceFrame s s.deviceFormat unityGain f = f := by
  have e : (s.format.decodeList f).map (applyGain unityGain) = s.format.decodeList f := by
    have h' : ∀ x ∈ s.format.decodeList f, applyGain unityGain x = id x := fun x hx =>
      applyGain_unity (s.format.inRange_of_mem_decodeList f x hx)
    rw [List.map_congr_left h', List.map_id]
  have l : ∀ (c : Channels) (xs : List Int), layoutFrame c c xs = xs := by
    intro c xs; cases c <;> rfl
  unfold deviceFrame Spec.deviceFormat
  dsimp only
  rw [e, l, SampleFormat.encodeList_decodeList]
  rw [h]
  exact Nat.mul_mod_left _ _

/-! ## The machine -/

/-- Where a stream is between `create` and its end. -/
inductive Phase where
  /-- It takes writes. -/
  | live
  /-- Stopped with a drain: no more writes, and frames are still queued. -/
  | draining
  /-- Ended: `true` when every frame queued at the stop was handed to the device, `false`
  when the rest was dropped. -/
  | closed (drained : Bool)
  deriving DecidableEq, Repr

/-- One playback stream (see the module doc). The bounds and the accounting of M-5 are in the
type of `queue`. -/
structure Stream (lim : Limits) where
  /-- The format the app writes. -/
  spec : Spec
  /-- The layout and encoding the device takes. -/
  device : DeviceFormat
  /-- The latency target of the device's buffer, in frames. -/
  latency : Nat
  /-- What the app wrote and the device has not taken. -/
  queue : Queue lim spec
  /-- The gain of the next frame handed out, in units of 1/65536. -/
  gain : Nat
  /-- The app holds the stream. -/
  paused : Bool
  /-- A device is there to take frames: the real one, or the silent one after a failure. -/
  started : Bool
  /-- Why the device failed, if it did; the first reason. -/
  failure : Option String
  /-- The app has written a frame since the stream was opened or last flushed. -/
  primed : Bool
  /-- The gap the stream is in has been counted as an underrun: sound was missing, and the app
  has written no frame since. -/
  dry : Bool
  /-- Underruns the device reported. -/
  deviceUnderruns : Nat
  /-- Where the stream is in its life. -/
  phase : Phase
  /-- The format is in scope. -/
  valid : spec.Valid lim
  /-- The latency target is at least one frame. -/
  latency_pos : 0 < latency
  /-- The latency target is within the limit for queues. -/
  latency_le : latency ≤ lim.audioQueue
  /-- Nothing is queued in a closed stream. -/
  closed_empty : ∀ d, phase = .closed d → queue.queued = 0
  /-- A stream drains only while something is queued. -/
  draining_pos : phase = .draining → 0 < queue.queued

namespace Stream

variable {lim : Limits}

/-! ### Reading the state -/

/-- The queued frames, oldest first, each as its bytes in the app's format. -/
def contents (st : Stream lim) : List (List UInt8) := st.queue.contents

/-- The most frames that may be queued. -/
def cap (st : Stream lim) : Nat := st.queue.cap

/-- What happens to a write that would exceed the cap. -/
def policy (st : Stream lim) : Overflow := st.queue.policy

/-- The format of the frames the device gets. -/
def deviceSpec (st : Stream lim) : Spec := st.device.spec st.spec

/-- The stream has ended. -/
def isClosed (st : Stream lim) : Bool :=
  match st.phase with
  | .closed _ => true
  | _ => false

/-- The stream has ended and handed every frame that was queued at the stop to the device. -/
def isDrained (st : Stream lim) : Bool := st.phase = .closed true

/-- Frames may go to a device now: one has started, the app does not hold the stream, and the
stream is not closed. -/
def serving (st : Stream lim) : Bool := st.started && !st.paused && !st.isClosed

/-- Sound is expected now: the stream is serving, not draining, and the app has written a frame
since it was opened or last flushed. Silence in its place is a gap in the sound. -/
def expecting (st : Stream lim) : Bool := st.serving && st.phase = .live && st.primed

/-- Missing sound is an underrun now: sound is expected, and the gap has not been counted. -/
def alert (st : Stream lim) : Bool := st.expecting && !st.dry

/-- No frame can leave the stream until the app does something: it is paused, closed, or
empty (M-10). -/
def quiescent (st : Stream lim) : Bool := st.paused || st.isClosed || st.queue.queued = 0

/-- The state as the app sees it. Of several that hold, the first in the order closed,
failed, paused, starting, playing. -/
def state (st : Stream lim) : StreamState :=
  if st.isClosed then .closed
  else match st.failure with
    | some reason => .failed reason
    | none => if st.paused then .paused else if st.started then .playing else .starting

/-- The answer to `start`, `query` and `stop`. -/
def status (st : Stream lim) : Status where
  state := st.state
  accepted := st.queue.accepted
  delivered := st.queue.delivered
  queued := st.queue.queued
  dropped := st.queue.dropped
  underruns := st.queue.underruns + st.deviceUnderruns

/-! ### Opening -/

/-- The checked constructor. The format must pass `Spec.check`. The latency target and the
queue cap are turned into whole frames, rounded down; each must be at least 1 frame
(`Error.invalidArgument`) and at most `lim.audioQueue` (`Error.limitExceeded`). Nothing is
clamped. The new stream is live, waits for its device, and has unity gain. -/
def create (lim : Limits) (s : Spec) (cfg : StreamConfig := {})
    (device : DeviceFormat := s.deviceFormat) : Result (Stream lim) :=
  if hv : s.Valid lim then
    let latency := framesOfDuration s.rate cfg.latency
    if h0 : latency = 0 then .error (.invalidArgument "sound latency target is 0 frames")
    else if h1 : latency ≤ lim.audioQueue then
      match Queue.create lim s (framesOfDuration s.rate cfg.maxQueue) cfg.overflow with
      | .error e => .error e
      | .ok queue =>
        .ok { spec := s, device, latency, queue, gain := unityGain, paused := false
              started := false, failure := none, primed := false, dry := false
              deviceUnderruns := 0
              phase := .live, valid := hv, latency_pos := Nat.pos_of_ne_zero h0
              latency_le := h1, closed_empty := by simp, draining_pos := by simp }
    else .error (.limitExceeded .audioQueue latency lim.audioQueue)
  else
    match Spec.check lim s with
    | .error e => .error e
    | .ok _ => .error (.invalidArgument "sound format")

/-! ### Requests of the app -/

/-- The error of a write after `stop`. -/
def stopped : Error := .invalidArgument "write to a sound stream that was stopped"

/-- Queue bytes from the app. The stream must be live (`stopped`), and the bytes at most
`lim.audioWrite` and a whole number of frames (`Pcm.ofBytes`). On an error nothing changes;
otherwise the overflow policy decides what is kept. -/
def write (st : Stream lim) (b : ByteArray) : Result (Stream lim) :=
  if hl : st.phase = .live then
    match hp : Pcm.ofBytes lim .audioWrite st.spec b with
    | .error e => .error e
    | .ok p =>
      .ok { st with
        queue := st.queue.write p ((Pcm.ofBytes_eq_ok_iff ..).mp hp).2.2.1
        primed := st.primed || p.frames != 0
        dry := st.dry && p.frames = 0
        closed_empty := by simp [hl]
        draining_pos := by simp [hl] }
  else .error stopped

/-- Replace the queue by one that holds no more. A draining stream whose queue is then empty
is closed; `drained` says whether its last frames were handed out. -/
def settle (st : Stream lim) (q : Queue lim st.spec) (drained : Bool)
    (h : q.queued ≤ st.queue.queued) : Stream lim :=
  { st with
    queue := q
    phase := if st.phase = .draining ∧ q.queued = 0 then .closed drained else st.phase
    closed_empty := by
      intro d hd
      split at hd
      · rename_i h'; exact h'.2
      · have := st.closed_empty d hd; omega
    draining_pos := by
      intro hd
      split at hd
      · cases hd
      · rename_i h'
        exact Nat.pos_of_ne_zero fun h0 => h' ⟨hd, h0⟩ }

/-- Hold the stream or let it go on. -/
def setPaused (st : Stream lim) (paused : Bool) : Stream lim := { st with paused }

/-- Set the gain of every frame handed out from now on. -/
def setGain (st : Stream lim) (gain : Nat) : Stream lim := { st with gain }

/-- Drop what is queued and count it as dropped. A draining stream is then closed, not
drained. -/
def flush (st : Stream lim) : Stream lim :=
  { st.settle st.queue.flush false (Nat.zero_le _) with primed := false }

/-- End the stream. With `drain` it takes no more writes and closes when its last queued
frame is handed out, or now when there is none. Without, what is queued is dropped and
counted, and the stream closes now, also when it was draining. A closed stream stays as it
is. -/
def stop (st : Stream lim) (drain : Bool) : Stream lim :=
  if st.isClosed then st
  else if drain then
    { st with
      phase := if st.queue.queued = 0 then .closed true else .draining
      closed_empty := by intro d hd; split at hd <;> simp_all
      draining_pos := by
        intro hd
        split at hd
        · cases hd
        · omega }
  else
    { st with
      queue := st.queue.flush
      phase := .closed false
      closed_empty := fun _ _ => rfl
      draining_pos := by simp }

/-! ### Events of the device -/

/-- The device is ready to take frames. -/
def deviceStarted (st : Stream lim) : Stream lim := { st with started := true }

/-- The device failed. The first reason is kept. A silent device takes its place at once, so
the stream counts as started. -/
def deviceFailed (st : Stream lim) (reason : String) : Stream lim :=
  { st with started := true, failure := some (st.failure.getD reason) }

/-- A credit device reports that it ran out of sound. It counts only while the stream is
`expecting` sound. With nothing queued the gap goes on and is counted, so a silent device that
takes over does not count it again. -/
def deviceUnderflow (st : Stream lim) : Stream lim :=
  if st.expecting then
    { st with deviceUnderruns := st.deviceUnderruns + 1, dry := st.dry || st.queue.queued = 0 }
  else st

/-- A take leaves no more queued. -/
theorem queued_take_le (st : Stream lim) (n : Nat) :
    (st.queue.take n).2.queued ≤ st.queue.queued := by
  rw [← Queue.length_contents, Queue.contents_take, List.length_drop, Queue.length_contents]
  omega

/-- A demand leaves no more queued. -/
theorem queued_demand_le (st : Stream lim) (n : Nat) :
    (st.queue.demand n).2.queued ≤ st.queue.queued := by
  rw [← Queue.length_contents, Queue.contents_demand, List.length_drop, Queue.length_contents]
  omega

/-- For a device that grants credit: the frames it may get now, for `credit` bytes in its own
format. They are the oldest queued frames, as many as the credit covers whole, rendered with
the current gain. Nothing, and no change, when the stream is not serving, nothing is queued,
or the credit does not cover one frame. -/
def take (st : Stream lim) (credit : Nat) : Pcm × Stream lim :=
  let n := min (st.deviceSpec.framesOfBytes credit) st.queue.queued
  if st.serving ∧ n ≠ 0 then
    (render st.device st.gain (st.queue.take n).1,
      st.settle (st.queue.take n).2 true (st.queued_take_le n))
  else (Pcm.empty st.deviceSpec, st)

/-- A buffer followed by the silence that is missing to `n` frames. -/
def padTo (p : Pcm) (n : Nat) : Pcm := p.append (Pcm.silence p.spec (n - p.frames)) rfl

/-- The frames of a buffer padded to `n` frames. -/
theorem framesOf_padTo (p : Pcm) (n : Nat) :
    framesOf (padTo p n) = framesOf p ++ List.replicate (n - p.frames) (silentFrame p.spec) :=
  (framesOf_append p (Pcm.silence p.spec (n - p.frames)) rfl).trans
    (by rw [framesOf_silence])

/-- The answer to a demand whose size was checked (`demand`). -/
def feed (st : Stream lim) (n : Nat) : Pcm × Stream lim :=
  if st.serving then
    if st.alert then
      (render st.device st.gain (st.queue.demand n).1,
        { st.settle (st.queue.demand n).2 true (st.queued_demand_le n) with
          dry := decide (st.queue.queued < n) })
    else
      (render st.device st.gain (padTo (st.queue.take n).1 n),
        st.settle (st.queue.take n).2 true (st.queued_take_le n))
  else (Pcm.silence st.deviceSpec n, st)

/-- For a device that must be fed: exactly `n` frames in its own format, the oldest queued
ones rendered with the current gain, then silence. More than `lim.audioQueue` frames is
`Error.limitExceeded .audioQueue`. An underrun is counted when frames are missing while the
stream is `alert`; then it is `dry`. A stream that is not serving gives silence and does not
change. -/
def demand (st : Stream lim) (n : Nat) : Result (Pcm × Stream lim) :=
  if n ≤ lim.audioQueue then .ok (st.feed n)
  else .error (.limitExceeded .audioQueue n lim.audioQueue)

/-! ### Laws -/

/-- What `create` accepts, and the stream it gives. -/
theorem create_eq_ok {s : Spec} {cfg : StreamConfig} {device : DeviceFormat} {st : Stream lim}
    (h : create lim s cfg device = .ok st) :
    s.Valid lim ∧ st.spec = s ∧ st.device = device ∧
      st.latency = framesOfDuration s.rate cfg.latency ∧
      st.queue.cap = framesOfDuration s.rate cfg.maxQueue ∧ st.queue.policy = cfg.overflow ∧
      st.gain = unityGain ∧ st.deviceUnderruns = 0 ∧ st.contents = [] ∧
      st.status = { state := .starting } ∧
      Queue.History.Accounted { queue := st.queue } := by
  unfold create at h
  split at h
  · rename_i hv
    dsimp only at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i q hq
          have h' := Except.ok.inj h
          subst h'
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Queue.create_eq_ok hq
          refine ⟨hv, rfl, rfl, rfl, h1, h2, rfl, rfl, h3, ?_, Queue.History.accounted hq []⟩
          have h8 : q.queued = 0 := by rw [← Queue.length_contents, h3]; rfl
          simp [status, state, isClosed, h4, h5, h6, h7, h8]
      · cases h
  · split at h <;> cases h

/-- `create` succeeds exactly for a format in scope, and a latency target and a queue cap of
at least one frame and within the limit. -/
theorem create_isOk_iff (lim : Limits) (s : Spec) (cfg : StreamConfig) (device : DeviceFormat) :
    (∃ st, create lim s cfg device = .ok st) ↔
      s.Valid lim ∧
      (0 < framesOfDuration s.rate cfg.latency ∧
        framesOfDuration s.rate cfg.latency ≤ lim.audioQueue) ∧
      0 < framesOfDuration s.rate cfg.maxQueue ∧
        framesOfDuration s.rate cfg.maxQueue ≤ lim.audioQueue := by
  constructor
  · rintro ⟨st, h⟩
    obtain ⟨h1, _, _, h4, h5, _⟩ := create_eq_ok h
    exact ⟨h1, h4 ▸ ⟨st.latency_pos, st.latency_le⟩, h5 ▸ ⟨st.queue.cap_pos, st.queue.cap_le⟩⟩
  · rintro ⟨hv, ⟨h1, h2⟩, h3⟩
    obtain ⟨q, hq⟩ := (Queue.create_isOk_iff lim s _ cfg.overflow).mpr h3
    have h0 : framesOfDuration s.rate cfg.latency ≠ 0 := by omega
    unfold create
    simp only [hv, h0, h2, hq, ↓reduceDIte]
    exact ⟨_, rfl⟩

/-- What a write needs, and what it does. -/
theorem write_eq_ok {st st' : Stream lim} {b : ByteArray} (h : st.write b = .ok st') :
    st.phase = .live ∧ ∃ (p : Pcm) (hs : p.spec = st.spec), p.bytes = b ∧
      b.size ≤ lim.audioWrite ∧ st.spec.WholeFrames b.size ∧
      ∃ h1 h2, st' = { st with
        queue := st.queue.write p hs, primed := st.primed || p.frames != 0
        dry := st.dry && p.frames = 0
        closed_empty := h1, draining_pos := h2 } := by
  unfold write at h
  split at h
  · rename_i hl
    split at h
    · cases h
    · rename_i p hp
      have hq := (Pcm.ofBytes_eq_ok_iff ..).mp hp
      exact ⟨hl, p, hq.2.2.1, hq.2.2.2, hq.1, hq.2.1, _, _, (Except.ok.inj h).symm⟩
  · cases h

/-- A write succeeds exactly on a live stream, for whole frames within the limit. -/
theorem write_isOk_iff (st : Stream lim) (b : ByteArray) :
    (∃ st', st.write b = .ok st') ↔
      st.phase = .live ∧ b.size ≤ lim.audioWrite ∧ st.spec.WholeFrames b.size := by
  constructor
  · rintro ⟨st', h⟩
    obtain ⟨h1, p, hs, _, h2, h3, _⟩ := write_eq_ok h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold write
    simp only [h1, ↓reduceDIte]
    split
    · rename_i e he
      rw [Pcm.ofBytes_of_whole h2 h3] at he
      cases he
    · exact ⟨_, rfl⟩

/-- The frames that a take of `n` frames or a demand for `n` frames moves: the first `n`
queued ones when the stream is serving, and none otherwise. -/
def moved (st : Stream lim) (n : Nat) : List (List UInt8) :=
  if st.serving then st.contents.take n else []

/-- A stream moves at most the frames asked for. -/
theorem length_moved_le (st : Stream lim) (n : Nat) : (st.moved n).length ≤ n := by
  unfold moved
  split
  · rw [List.length_take]; omega
  · exact Nat.zero_le _

/-- `take` gives the device's format. -/
@[simp] theorem spec_take (st : Stream lim) (c : Nat) : (st.take c).1.spec = st.deviceSpec := by
  unfold take
  dsimp only
  split <;> rfl

/-- M-8 for one take: the moved frames, each on its way to the device. -/
theorem framesOf_take (st : Stream lim) (c : Nat) :
    framesOf (st.take c).1 =
      (st.moved (st.deviceSpec.framesOfBytes c)).map
        (deviceFrame st.spec st.device st.gain) := by
  have e : st.contents.take (min (st.deviceSpec.framesOfBytes c) st.queue.queued) =
      st.contents.take (st.deviceSpec.framesOfBytes c) := by
    rw [← Queue.length_contents]; exact List.take_eq_take_min.symm
  unfold take moved
  dsimp only
  split
  · rename_i h
    rw [framesOf_render, Queue.framesOf_take]
    simp only [h.1, ↓reduceIte]
    rw [← e]; rfl
  · rename_i h
    rw [framesOf_empty]
    split
    · rename_i hs
      have h0 : min (st.deviceSpec.framesOfBytes c) st.queue.queued = 0 := by
        apply Classical.byContradiction; intro hn; exact h ⟨hs, hn⟩
      rw [← e, h0]; rfl
    · rfl

/-- `demand` gives the device's format. -/
@[simp] theorem spec_feed (st : Stream lim) (n : Nat) : (st.feed n).1.spec = st.deviceSpec := by
  unfold feed
  split
  · split
    · rw [spec_render, Queue.spec_demand]; rfl
    · rfl
  · rfl

/-- M-8 for one demand: the moved frames, each on its way to the device, then silence. -/
theorem framesOf_feed (st : Stream lim) (n : Nat) :
    framesOf (st.feed n).1 =
      (st.moved n).map (deviceFrame st.spec st.device st.gain) ++
        List.replicate (n - (st.moved n).length) (silentFrame st.deviceSpec) := by
  have hs : ∀ k, (List.replicate k (silentFrame st.spec)).map
      (deviceFrame st.spec st.device st.gain) =
        List.replicate k (silentFrame st.deviceSpec) := by
    intro k
    have := framesOf_render st.device st.gain (Pcm.silence st.spec k)
    rw [render_silence, framesOf_silence, framesOf_silence] at this
    exact this.symm
  have hq : n - min n st.queue.queued = n - st.queue.queued := by omega
  unfold feed
  split
  · rename_i h
    simp only [moved, h, ↓reduceIte, List.length_take, contents, Queue.length_contents, hq]
    split
    · rw [framesOf_render, Queue.framesOf_demand, List.map_append, Queue.spec_demand, hs]
    · rw [framesOf_render, framesOf_padTo, List.map_append, Queue.framesOf_take,
        Queue.frames_take, hq]
      exact congrArg _ (hs _)
  · rename_i h
    simp [moved, h, framesOf_silence]

/-- M-10: a quiescent stream gives a credit device nothing and does not change. -/
theorem take_of_quiescent {st : Stream lim} (h : st.quiescent = true) (c : Nat) :
    st.take c = (Pcm.empty st.deviceSpec, st) := by
  unfold take
  dsimp only
  split
  · rename_i h'
    obtain ⟨h1, h2⟩ := h'
    simp only [quiescent, serving, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h h1
    rcases h with (h | h) | h
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · omega
  · rfl

/-- A stream that is not serving gives a credit device nothing and does not change. -/
theorem take_of_not_serving {st : Stream lim} (h : st.serving = false) (c : Nat) :
    st.take c = (Pcm.empty st.deviceSpec, st) := by
  simp [take, h]

/-- The bytes a credit device gets are at most its credit. -/
theorem size_take_le (st : Stream lim) (c : Nat) : (st.take c).1.bytes.size ≤ c := by
  rw [Pcm.size_eq, spec_take, ← length_framesOf, framesOf_take, List.length_map]
  exact Nat.le_trans ((Spec.bytesOfFrames_le_iff _ _ _).mpr (st.length_moved_le _))
    (Spec.bytesOfFrames_framesOfBytes_le _ _)

/-- The bytes a credit device gets are whole frames of its format. -/
theorem whole_take (st : Stream lim) (c : Nat) :
    st.deviceSpec.WholeFrames (st.take c).1.bytes.size := by
  have := (st.take c).1.whole
  rw [spec_take] at this
  exact this

/-- The two cases of a take: nothing moves and nothing changes, or the first queued frames
leave the queue. -/
theorem take_cases (st : Stream lim) (c : Nat) :
    (st.take c = (Pcm.empty st.deviceSpec, st) ∧
        st.moved (st.deviceSpec.framesOfBytes c) = []) ∨
      ∃ n h, st.take c =
          (render st.device st.gain (st.queue.take n).1, st.settle (st.queue.take n).2 true h) ∧
        st.moved (st.deviceSpec.framesOfBytes c) = st.queue.contents.take n := by
  have hf := st.framesOf_take c
  by_cases h : st.serving ∧ min (st.deviceSpec.framesOfBytes c) st.queue.queued ≠ 0
  · refine .inr ⟨min (st.deviceSpec.framesOfBytes c) st.queue.queued, ?_, ?_, ?_⟩
    · exact st.queued_take_le _
    · unfold take
      dsimp only
      split
      · rfl
      · exact absurd h ‹_›
    · simp only [moved, h.1, ↓reduceIte, ← Queue.length_contents]
      exact List.take_eq_take_min
  · have e : st.take c = (Pcm.empty st.deviceSpec, st) := by
      unfold take
      dsimp only
      split
      · exact absurd ‹_› h
      · rfl
    rw [e, framesOf_empty] at hf
    exact .inl ⟨e, List.map_eq_nil_iff.mp hf.symm⟩

/-- The three cases of a demand: the stream is not serving and does not change; it is
alert and the queue counts what is missing; or missing frames do not count. -/
theorem feed_cases (st : Stream lim) (n : Nat) :
    (st.serving = false ∧ st.feed n = (Pcm.silence st.deviceSpec n, st)) ∨
      (st.serving = true ∧ st.alert = true ∧ ∃ h, st.feed n =
        (render st.device st.gain (st.queue.demand n).1,
          { st.settle (st.queue.demand n).2 true h with
            dry := decide (st.queue.queued < n) })) ∨
      (st.serving = true ∧ st.alert = false ∧ ∃ h, st.feed n =
        (render st.device st.gain (padTo (st.queue.take n).1 n),
          st.settle (st.queue.take n).2 true h)) := by
  unfold feed
  split
  · rename_i h1
    split
    · rename_i h2; exact .inr (.inl ⟨h1, h2, st.queued_demand_le n, rfl⟩)
    · rename_i h2; exact .inr (.inr ⟨h1, by simpa using h2, st.queued_take_le n, rfl⟩)
  · rename_i h1; exact .inl ⟨by simpa using h1, rfl⟩

/-- A draining stream has frames queued. -/
theorem not_draining_empty (st : Stream lim) : ¬ (st.phase = .draining ∧ st.contents = []) := by
  rintro ⟨h1, h2⟩
  have h3 := st.draining_pos h1
  rw [← Queue.length_contents, show st.queue.contents = [] from h2] at h3
  exact absurd h3 (Nat.lt_irrefl 0)

/-- The phase after the queue was replaced. -/
theorem phase_settle (st : Stream lim) (q : Queue lim st.spec) (d : Bool)
    (h : q.queued ≤ st.queue.queued) :
    (st.settle q d h).phase =
      if st.phase = .draining ∧ (st.settle q d h).contents = [] then .closed d else st.phase := by
  have : (st.settle q d h).contents = [] ↔ q.queued = 0 := by
    rw [← Queue.length_contents, List.length_eq_zero_iff]; rfl
  simp only [this]
  rfl

/-- What a handover to the device does to a stream: `m` are the frames that leave, `u` the
underruns counted. -/
structure Handed (st st' : Stream lim) (m : List (List UInt8)) (u : Nat) : Prop where
  /-- The formats, the target, the gain and the switches do not change. -/
  config : st'.spec = st.spec ∧ st'.device = st.device ∧ st'.latency = st.latency ∧
    st'.gain = st.gain ∧ st'.paused = st.paused ∧ st'.started = st.started ∧
    st'.failure = st.failure ∧ st'.primed = st.primed
  /-- The frames that leave are the oldest. -/
  contents : m ++ st'.contents = st.contents
  /-- Nothing is accepted. -/
  accepted : st'.status.accepted = st.status.accepted
  /-- The frames that leave are delivered. -/
  delivered : st'.status.delivered = st.status.delivered + m.length
  /-- Nothing is dropped. -/
  dropped : st'.status.dropped = st.status.dropped
  /-- The underruns counted. -/
  underruns : st'.status.underruns = st.status.underruns + u
  /-- A draining stream closes, drained, with its last frame. -/
  phase : st'.phase = if st.phase = .draining ∧ st'.contents = [] then .closed true else st.phase

/-- A handover of nothing. -/
theorem Handed.refl (st : Stream lim) : Handed st st [] 0 where
  config := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  contents := rfl
  accepted := rfl
  delivered := rfl
  dropped := rfl
  underruns := rfl
  phase := by simp only [st.not_draining_empty, ↓reduceIte]

/-- What a take does to the stream. -/
theorem handed_take (st : Stream lim) (c : Nat) :
    Handed st (st.take c).2 (st.moved (st.deviceSpec.framesOfBytes c)) 0 := by
  rcases st.take_cases c with ⟨e, hm⟩ | ⟨n, h, e, hm⟩
  · rw [e, hm]; exact .refl st
  · rw [e, hm]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by
        show _ ++ (st.queue.take n).2.contents = _
        rw [Queue.contents_take, List.take_append_drop]; rfl,
      rfl, by rw [List.length_take, Queue.length_contents]; rfl, rfl, rfl,
      st.phase_settle _ _ h⟩

/-- What a demand does to the stream. -/
theorem handed_feed (st : Stream lim) (n : Nat) :
    Handed st (st.feed n).2 (st.moved n)
      (if st.alert = true ∧ st.queue.queued < n then 1 else 0) := by
  rcases st.feed_cases n with ⟨h1, e⟩ | ⟨h1, h2, h, e⟩ | ⟨h1, h2, h, e⟩
  · have h2 : st.alert = false := by simp [alert, expecting, h1]
    have hm : st.moved n = [] := by simp [moved, h1]
    rw [e, hm, h2]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact .refl st
  · have hm : st.moved n = st.queue.contents.take n := by simp [moved, h1, contents]
    have hp := st.phase_settle (st.queue.demand n).2 true h
    obtain ⟨c1, c2, c3, c4⟩ := st.queue.counters_demand n
    rw [e, hm, h2]
    simp only [true_and]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by
        show _ ++ (st.queue.demand n).2.contents = _
        rw [Queue.contents_demand, List.take_append_drop]; rfl,
      c1, by rw [List.length_take, Queue.length_contents]; exact c2, c3,
      by
        show (st.queue.demand n).2.underruns + st.deviceUnderruns =
          st.queue.underruns + st.deviceUnderruns + _
        rw [c4]; omega,
      hp⟩
  · have hm : st.moved n = st.queue.contents.take n := by simp [moved, h1, contents]
    rw [e, hm, h2]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by
        show _ ++ (st.queue.take n).2.contents = _
        rw [Queue.contents_take, List.take_append_drop]; rfl,
      rfl, by rw [List.length_take, Queue.length_contents]; rfl, rfl, rfl,
      st.phase_settle _ _ h⟩

/-! ## Histories -/

/-- One operation on a stream. -/
inductive Op where
  /-- The app writes bytes. A refused write changes nothing. -/
  | write (b : ByteArray)
  /-- The app holds the stream or lets it go on. -/
  | pause (paused : Bool)
  /-- The app drops what is queued. -/
  | flush
  /-- The app sets the gain. -/
  | gain (g : Nat)
  /-- The app ends the stream. -/
  | stop (drain : Bool)
  /-- The device is ready. -/
  | started
  /-- The device failed. -/
  | failed (reason : String)
  /-- A credit device ran out of sound. -/
  | underflow
  /-- A credit device takes frames for `credit` bytes. -/
  | take (credit : Nat)
  /-- A device that must be fed asks for `n` frames. A refused demand changes nothing. -/
  | demand (n : Nat)

/-- What one frame time of the device got. -/
inductive Slot where
  /-- A queued frame, in the app's format, and the gain in force when it was handed out. -/
  | sound (gain : Nat) (frame : List UInt8)
  /-- Silence put in for a missing frame. -/
  | silence
  deriving DecidableEq, Repr

/-- The queued frame of a slot, if it has one. -/
def Slot.frame? : Slot → Option (List UInt8)
  | .sound _ f => some f
  | .silence => none

/-- The bytes a slot stands for, for a stream of the format `s` and the device `d`. -/
def Slot.bytes (s : Spec) (d : DeviceFormat) : Slot → List UInt8
  | .sound g f => deviceFrame s d g f
  | .silence => silentFrame (d.spec s)

/-- A stream with the record of its past, for the statements of M-5 and M-8. Nothing that
runs keeps one. `sent` is what the operations returned; `written` and `slots` say in terms of
frames what went in and what should have come out. -/
structure History (lim : Limits) where
  /-- The stream now. -/
  stream : Stream lim
  /-- The frames of every write that was not refused, in order. -/
  written : List (List UInt8) := []
  /-- What the device got, one entry for each frame time, in order. -/
  slots : List Slot := []
  /-- Every byte handed to the device, in order. -/
  sent : List UInt8 := []
  /-- How many gaps there were in the sound while the stream was expecting it: the reports of a
  credit device, and the demands that came up short in a gap not yet counted. -/
  short : Nat := 0

namespace History

/-- The queued frames that were handed to the device, in order, silence left out. -/
def played (h : History lim) : List (List UInt8) := h.slots.filterMap Slot.frame?

/-- One operation: run it on the stream and record what went in and came out. -/
def step (h : History lim) : Op → History lim
  | .write b =>
    match h.stream.write b with
    | .ok st => { h with
        stream := st
        written := h.written ++ cutEvery h.stream.spec.frameBytes b.data.toList }
    | .error _ => h
  | .pause p => { h with stream := h.stream.setPaused p }
  | .flush => { h with stream := h.stream.flush }
  | .gain g => { h with stream := h.stream.setGain g }
  | .stop drain => { h with stream := h.stream.stop drain }
  | .started => { h with stream := h.stream.deviceStarted }
  | .failed reason => { h with stream := h.stream.deviceFailed reason }
  | .underflow => { h with
      stream := h.stream.deviceUnderflow
      short := h.short + if h.stream.expecting then 1 else 0 }
  | .take credit => { h with
      stream := (h.stream.take credit).2
      slots := h.slots ++
        (h.stream.moved (h.stream.deviceSpec.framesOfBytes credit)).map (.sound h.stream.gain)
      sent := h.sent ++ (h.stream.take credit).1.bytes.data.toList }
  | .demand n =>
    match h.stream.demand n with
    | .ok (p, st) => { h with
        stream := st
        slots := h.slots ++ (h.stream.moved n).map (.sound h.stream.gain) ++
          List.replicate (n - (h.stream.moved n).length) .silence
        sent := h.sent ++ p.bytes.data.toList
        short := h.short + if h.stream.alert ∧ h.stream.queue.queued < n then 1 else 0 }
    | .error _ => h

/-- Run operations in order. -/
def run (h : History lim) (ops : List Op) : History lim := ops.foldl step h

/-- What M-5 and M-8 say of a history. -/
structure Faithful (h : History lim) : Prop where
  /-- The bytes sent are the bytes of the slots, in order. -/
  sent : h.sent = h.slots.flatMap (Slot.bytes h.stream.spec h.stream.device)
  /-- The queue has the past the records tell, and that past is accounted for. -/
  account : ∃ q : Queue.History lim h.stream.spec, q.queue = h.stream.queue ∧
    q.written = h.written ∧ q.played = h.played ∧
    q.short + h.stream.deviceUnderruns = h.short ∧ q.Accounted

/-- The queued frames among sound slots are their frames. -/
theorem filterMap_sound (g : Nat) (m : List (List UInt8)) :
    (m.map (Slot.sound g)).filterMap Slot.frame? = m := by
  induction m with
  | nil => rfl
  | cons f m ih =>
    rw [List.map_cons, List.filterMap_cons]
    simp only [Slot.frame?]
    rw [ih]

/-- There is no queued frame in silence. -/
theorem filterMap_silence (k : Nat) :
    (List.replicate k Slot.silence).filterMap Slot.frame? = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Slot.frame?]

/-- The bytes of a buffer whose frames are known. -/
theorem bytes_of_framesOf {p : Pcm} {fs : List (List UInt8)} (h : framesOf p = fs) :
    p.bytes.data.toList = fs.flatten := by rw [← flatten_framesOf, h]

/-- A write keeps the history faithful. -/
theorem Faithful.write {h : History lim} (f : Faithful h) (b : ByteArray) :
    Faithful (h.step (.write b)) := by
  unfold step
  dsimp only
  split
  · rename_i st hw
    obtain ⟨_, p, hs, hb, _, _, h1, h2, rfl⟩ := write_eq_ok hw
    obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
    refine ⟨f.sent, q.step (.write p hs), ?_, ?_, a3, a4, a5.step _⟩
    · show q.queue.write p hs = _; rw [a1]
    · show q.written ++ framesOf p = _
      rw [a2, framesOf, hs, hb]
  · exact f

/-- A take keeps the history faithful. -/
theorem Faithful.take {h : History lim} (f : Faithful h) (c : Nat) :
    Faithful (h.step (.take c)) := by
  have hb := bytes_of_framesOf (h.stream.framesOf_take c)
  obtain ⟨⟨c1, c2, _⟩, _⟩ := h.stream.handed_take c
  constructor
  · show h.sent ++ _ = _
    simp only [step]
    rw [hb, c1, c2, List.flatMap_append, ← f.sent, List.flatMap_map, List.flatMap_def]
    rfl
  · obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
    simp only [step, played, List.filterMap_append, filterMap_sound]
    rcases h.stream.take_cases c with ⟨e, hm⟩ | ⟨n, hn, e, hm⟩
    · rw [e, hm]
      exact ⟨q, a1, a2, by rw [List.append_nil]; exact a3, a4, a5⟩
    · rw [e, hm]
      refine ⟨q.step (.take n), ?_, a2, ?_, a4, a5.step _⟩
      · show (q.queue.take n).2 = _; rw [a1]; rfl
      · show q.played ++ framesOf (q.queue.take n).1 = _
        rw [Queue.framesOf_take, a1, a3]; rfl

/-- A demand keeps the history faithful. -/
theorem Faithful.demand {h : History lim} (f : Faithful h) (n : Nat) :
    Faithful (h.step (.demand n)) := by
  unfold step Stream.demand
  dsimp only
  by_cases hn : n ≤ lim.audioQueue
  · simp only [hn, ↓reduceIte]
    have hb := bytes_of_framesOf (h.stream.framesOf_feed n)
    obtain ⟨⟨c1, c2, _⟩, _⟩ := h.stream.handed_feed n
    constructor
    · dsimp only
      rw [hb, c1, c2, List.flatMap_append, List.flatMap_append, ← f.sent, List.flatMap_map,
        List.flatMap_def, List.flatten_append, List.append_assoc]
      congr 2
      rw [List.flatMap_def, List.map_replicate]
      rfl
    · obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
      simp only [played, List.filterMap_append, filterMap_sound, filterMap_silence,
        List.append_nil]
      rcases h.stream.feed_cases n with ⟨h1, e⟩ | ⟨h1, h2, hq, e⟩ | ⟨h1, h2, hq, e⟩
      · have h2 : h.stream.alert = false := by simp [alert, expecting, h1]
        have hm : h.stream.moved n = [] := by simp [moved, h1]
        rw [e, hm, h2]
        exact ⟨q, a1, a2, by rw [List.append_nil]; exact a3, by simpa using a4, a5⟩
      · have hm : h.stream.moved n = h.stream.queue.contents.take n := by
          simp [moved, h1, contents]
        rw [e, hm, h2]
        have hd := h.stream.queue.framesOf_demand n
        refine ⟨q.step (.demand n), ?_, a2, ?_, ?_, a5.step _⟩
        · show (q.queue.demand n).2 = _; rw [a1]; rfl
        · show q.played ++ (framesOf (q.queue.demand n).1).take q.queue.queued = _
          rw [a1, a3, hd]
          congr 1
          by_cases hl : h.stream.queue.queued ≤ n
          · rw [List.take_of_length_le (l := h.stream.queue.contents) (by simpa using hl),
              ← Queue.length_contents, List.take_left]
          · rw [Nat.sub_eq_zero_of_le (by omega), List.replicate_zero, List.append_nil,
              List.take_take, Nat.min_eq_right (by omega)]
        · show q.short + (if q.queue.queued < n then 1 else 0) + h.stream.deviceUnderruns = _
          rw [a1, ← a4]
          simp only [true_and]
          omega
      · have hm : h.stream.moved n = h.stream.queue.contents.take n := by
          simp [moved, h1, contents]
        rw [e, hm, h2]
        refine ⟨q.step (.take n), ?_, a2, ?_, by rw [← a4]; simp; rfl, a5.step _⟩
        · show (q.queue.take n).2 = _; rw [a1]; rfl
        · show q.played ++ framesOf (q.queue.take n).1 = _
          rw [Queue.framesOf_take, a1, a3]; rfl
  · simp only [hn, ↓reduceIte]
    exact f

/-- Every operation keeps the history faithful. -/
theorem Faithful.step {h : History lim} (f : Faithful h) (op : Op) : Faithful (h.step op) := by
  have hflush : ∀ st : Stream lim, ∀ (e : st.spec = h.stream.spec),
      st.device = h.stream.device → HEq st.queue h.stream.queue.flush →
      st.deviceUnderruns = h.stream.deviceUnderruns → Faithful { h with stream := st } := by
    rintro ⟨⟩ e hd hq hu
    dsimp only at e hd hq hu
    subst e hd hu
    cases hq
    obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
    exact ⟨f.sent, q.step .flush, by show q.queue.flush = _; rw [a1], a2, a3, a4, a5.step _⟩
  cases op with
  | write b => exact f.write b
  | take c => exact f.take c
  | demand n => exact f.demand n
  | pause p => exact ⟨f.sent, f.account⟩
  | gain g => exact ⟨f.sent, f.account⟩
  | started => exact ⟨f.sent, f.account⟩
  | failed r => exact ⟨f.sent, f.account⟩
  | flush => exact hflush _ rfl rfl HEq.rfl rfl
  | underflow =>
    simp only [History.step, deviceUnderflow]
    split
    · obtain ⟨q, a1, a2, a3, a4, a5⟩ := f.account
      exact ⟨f.sent, q, a1, a2, a3, by rw [← a4]; rfl, a5⟩
    · exact ⟨f.sent, f.account⟩
  | stop d =>
    simp only [History.step, Stream.stop]
    split
    · exact f
    · split
      · exact ⟨f.sent, f.account⟩
      · exact hflush _ rfl rfl HEq.rfl rfl

/-- M-5 and M-8 over every history: whatever operations follow the creation of a stream. -/
theorem faithful {s : Spec} {cfg : StreamConfig} {device : DeviceFormat} {st : Stream lim}
    (hc : Stream.create lim s cfg device = .ok st) (ops : List Op) :
    Faithful (run { stream := st } ops) := by
  have h0 : Faithful ({ stream := st } : History lim) := by
    obtain ⟨_, _, _, _, _, _, _, hu, _, _, ha⟩ := create_eq_ok hc
    exact ⟨rfl, { queue := st.queue }, rfl, rfl, rfl, by simpa using hu, ha⟩
  unfold run
  generalize ({ stream := st } : History lim) = h at h0
  induction ops generalizing h with
  | nil => exact h0
  | cons op ops ih => exact ih _ (h0.step op)

/-- No operation changes the formats, the latency target, the cap or the policy. -/
theorem step_config (h : History lim) (op : Op) :
    (h.step op).stream.spec = h.stream.spec ∧ (h.step op).stream.device = h.stream.device ∧
      (h.step op).stream.latency = h.stream.latency ∧
      (h.step op).stream.cap = h.stream.cap ∧
      (h.step op).stream.policy = h.stream.policy := by
  cases op with
  | write b =>
    unfold step
    dsimp only
    split
    · rename_i st hw
      obtain ⟨_, p, hs, _, _, _, h1, h2, rfl⟩ := write_eq_ok hw
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | take c =>
    simp only [step]
    rcases h.stream.take_cases c with ⟨e, _⟩ | ⟨n, hn, e, _⟩ <;> rw [e] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | demand n =>
    unfold step Stream.demand
    dsimp only
    by_cases hn : n ≤ lim.audioQueue
    · simp only [hn, ↓reduceIte]
      rcases h.stream.feed_cases n with ⟨_, e⟩ | ⟨_, _, hq, e⟩ | ⟨_, _, hq, e⟩ <;> rw [e]
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · show (h.stream.queue.demand n).2.cap = _
          unfold Queue.demand; split <;> rfl
        · show (h.stream.queue.demand n).2.policy = _
          unfold Queue.demand; split <;> rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hn, ↓reduceIte, and_self]
  | underflow =>
    simp only [step, deviceUnderflow]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | stop d =>
    simp only [step, Stream.stop]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The formats, the latency target, the cap and the policy never change, over any run. -/
theorem run_config (h : History lim) (ops : List Op) :
    (h.run ops).stream.spec = h.stream.spec ∧ (h.run ops).stream.device = h.stream.device ∧
      (h.run ops).stream.latency = h.stream.latency ∧
      (h.run ops).stream.cap = h.stream.cap ∧
      (h.run ops).stream.policy = h.stream.policy := by
  unfold run
  induction ops generalizing h with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.step_config op
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih (h.step op)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

/-- Every slot is a whole frame of sound at unity gain, and so will the next one be. -/
def Plain (h : History lim) : Prop :=
  h.stream.gain = unityGain ∧
    ∀ x ∈ h.slots, ∃ f, x = .sound unityGain f ∧ f.length = h.stream.spec.frameBytes

/-- An operation that is neither a demand nor a change of gain keeps a history plain. -/
theorem Plain.step {h : History lim} (p : Plain h) (op : Op)
    (hg : ∀ g, op = .gain g → g = unityGain) (hd : ∀ n, op ≠ .demand n) : Plain (h.step op) := by
  obtain ⟨p1, p2⟩ := p
  cases op with
  | demand n => exact absurd rfl (hd n)
  | gain g => exact ⟨hg g rfl, p2⟩
  | take c =>
    obtain ⟨⟨c1, _, _, c4, _⟩, _⟩ := h.stream.handed_take c
    refine ⟨c4.trans p1, ?_⟩
    intro x hx
    simp only [History.step] at hx ⊢
    rw [c1]
    rcases List.mem_append.mp hx with hx | hx
    · exact p2 x hx
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      refine ⟨f, by rw [p1], ?_⟩
      unfold moved at hf
      split at hf
      · exact Queue.length_of_mem_contents (List.mem_of_mem_take hf)
      · cases hf
  | write b =>
    unfold History.step
    dsimp only
    split
    · rename_i st hw
      obtain ⟨_, p, hs, _, _, _, h1, h2, rfl⟩ := write_eq_ok hw
      exact ⟨p1, p2⟩
    · exact ⟨p1, p2⟩
  | underflow =>
    simp only [History.step, deviceUnderflow]
    split <;> exact ⟨p1, p2⟩
  | stop d =>
    simp only [History.step, Stream.stop]
    split
    · exact ⟨p1, p2⟩
    · split <;> exact ⟨p1, p2⟩
  | _ => exact ⟨p1, p2⟩

/-- A run without demands and at unity gain stays plain. -/
theorem Plain.run {h : History lim} (p : Plain h) (ops : List Op)
    (hg : ∀ g, .gain g ∈ ops → g = unityGain) (hd : ∀ n, .demand n ∉ ops) :
    Plain (h.run ops) := by
  unfold History.run
  induction ops generalizing h with
  | nil => exact p
  | cons op ops ih =>
    refine ih (p.step op ?_ ?_) (fun g hm => hg g (by simp [hm])) (fun n hm => hd n (by simp [hm]))
    · rintro g rfl; exact hg g (by simp)
    · rintro n rfl; exact hd n (by simp)

/-- The slots of a plain history send their frames unchanged to a device of the same
format. -/
theorem flatMap_plain (s : Spec) (xs : List Slot)
    (h : ∀ x ∈ xs, ∃ f, x = .sound unityGain f ∧ f.length = s.frameBytes) :
    xs.flatMap (Slot.bytes s s.deviceFormat) = (xs.filterMap Slot.frame?).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, rfl, hf⟩ := h x (by simp)
    rw [List.flatMap_cons, ih fun y hy => h y (by simp [hy])]
    simp [Slot.bytes, Slot.frame?, deviceFrame_unity s hf]

end History

end Stream

end LeanGtk.Audio
