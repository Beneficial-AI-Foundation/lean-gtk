import LeanGtk.Audio.Queue

/-!
# The bounded frame queue of a sound stream (Plan.md §4.15 M-5, §5.10)

A history starts with a queue made by the checked constructor `Audio.Queue.create` and applies
any list of operations: writes, takes, demands and flushes. `Audio.Queue.History` records what
went in (`written`), which real frames came out (`played`) and how many demands were short
(`short`), independently of the queue's own counters. A frame is the list of its bytes;
`Audio.framesOf` cuts a buffer into its frames.
-/

namespace LeanGtk.Spec

/-! ## Over every history -/

/-- PRIMARY SPEC
The sound queue is bounded and accounts for every frame. After any operations on a new queue,
the frames accepted are exactly the frames delivered, plus those queued, plus those dropped;
the queue holds at most its cap, which is the cap it was created with and never above the
limit for sound queues. The counters are true: accepted is the number of frames written
(those later dropped included), delivered is the number of real frames that came out, queued
is the number of frames in the queue, and underruns is the number of demands that asked for
more than was queued (M-5). -/
def audio_queue_accounts_for_every_frame : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cap : Nat) (policy : Audio.Overflow)
    (q : Audio.Queue lim s), Audio.Queue.create lim s cap policy = .ok q →
    ∀ ops : List (Audio.Queue.Op s),
      let h := Audio.Queue.History.run { queue := q } ops
      h.queue.accepted = h.queue.delivered + h.queue.queued + h.queue.dropped ∧
        h.queue.queued ≤ h.queue.cap ∧ h.queue.cap = cap ∧ cap ≤ lim.audioQueue ∧
        h.queue.policy = policy ∧
        h.queue.accepted = h.written.length ∧ h.queue.delivered = h.played.length ∧
        h.queue.queued = h.queue.contents.length ∧ h.queue.underruns = h.short

/-- PRIMARY SPEC
Delivered sound frames are accepted frames, in order, none twice. Number the written frames
0, 1, 2 and so on. After any operations on a new queue these positions split into three
parts, delivered, queued and dropped, each position in exactly one of them. The delivered
positions followed by the queued ones are strictly increasing, and the frames delivered and
queued are the written frames at those positions. So the delivered frames, followed by the
queued ones, are what was written with only the dropped frames left out (M-5). -/
def audio_queue_delivers_in_order : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cap : Nat) (policy : Audio.Overflow)
    (q : Audio.Queue lim s), Audio.Queue.create lim s cap policy = .ok q →
    ∀ ops : List (Audio.Queue.Op s),
      let h := Audio.Queue.History.run { queue := q } ops
      (∃ delivered queued dropped : List Nat,
        (delivered ++ queued).Pairwise (· < ·) ∧
          (delivered ++ queued ++ dropped).Perm (List.range h.written.length) ∧
          dropped.length = h.queue.dropped ∧
          h.played.map some = delivered.map (fun i => h.written[i]?) ∧
          h.queue.contents.map some = queued.map (fun i => h.written[i]?)) ∧
        (h.played ++ h.queue.contents).Sublist h.written

/-- PRIMARY SPEC
Without a drop, sound is lossless: as long as the dropped counter is 0, the frames delivered
followed by the frames queued are exactly the frames written, so the delivered frames are a
prefix of the written ones (M-5). -/
def audio_queue_without_drop_is_lossless : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cap : Nat) (policy : Audio.Overflow)
    (q : Audio.Queue lim s), Audio.Queue.create lim s cap policy = .ok q →
    ∀ ops : List (Audio.Queue.Op s),
      let h := Audio.Queue.History.run { queue := q } ops
      h.queue.dropped = 0 →
        h.played ++ h.queue.contents = h.written ∧ h.played <+: h.written

/-! ## Each operation -/

/-- PRIMARY SPEC
Overflow follows the stated policy and is counted. A write that fits under the cap is appended
whole and drops nothing. Otherwise, with "drop newest" the queued frames stay, the write fills
the free space and the rest of it is dropped; with "drop oldest" the write is appended and the
oldest frames above the cap are dropped; with "flush" every queued frame is dropped and the
write is taken, or its newest frames up to the cap when it alone is larger. In every case the
dropped counter grows by exactly the frames lost, the accepted counter by the frames of the
write, and the delivered and underrun counters do not change (M-5). -/
def audio_queue_overflow_policy : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (q : Audio.Queue lim s) (p : Audio.Pcm) (h : p.spec = s),
    ((q.write p h).accepted = q.accepted + p.frames ∧
      (q.write p h).delivered = q.delivered ∧ (q.write p h).underruns = q.underruns) ∧
    (q.queued + p.frames ≤ q.cap →
      (q.write p h).contents = q.contents ++ Audio.framesOf p ∧
        (q.write p h).dropped = q.dropped) ∧
    (q.cap < q.queued + p.frames →
      match q.policy with
      | .dropNewest =>
        (q.write p h).contents = q.contents ++ (Audio.framesOf p).take (q.cap - q.queued) ∧
          (q.write p h).dropped = q.dropped + (p.frames - (q.cap - q.queued))
      | .dropOldest =>
        (q.write p h).contents =
            (q.contents ++ Audio.framesOf p).drop (q.queued + p.frames - q.cap) ∧
          (q.write p h).dropped = q.dropped + (q.queued + p.frames - q.cap)
      | .flush =>
        (q.write p h).contents = (Audio.framesOf p).drop (p.frames - q.cap) ∧
          (q.write p h).dropped = q.dropped + (q.queued + (p.frames - q.cap)))

/-- PRIMARY SPEC
A device that must be fed always gets exactly the frames it asks for. A demand for n frames
returns n frames in the stream's format: the first n queued frames, and when fewer are queued,
silence for all the missing ones, byte for byte (128 for unsigned 8-bit, 0 for signed 16-bit).
Exactly the real frames leave the queue and count as delivered. One underrun is counted when
fewer than n frames were queued, and none otherwise; nothing is dropped (M-5). -/
def audio_queue_demand_pads_with_silence : Prop :=
  Audio.SampleFormat.u8.silenceByte = 128 ∧ Audio.SampleFormat.s16le.silenceByte = 0 ∧
  ∀ (lim : Limits) (s : Audio.Spec) (q : Audio.Queue lim s) (n : Nat),
    (q.demand n).1.spec = s ∧ (q.demand n).1.frames = n ∧
      (q.demand n).1.bytes.data.toList =
        (q.contents.take n).flatten ++
          List.replicate ((n - q.queued) * s.frameBytes) s.format.silenceByte ∧
      (q.demand n).2.contents = q.contents.drop n ∧
      (q.demand n).2.accepted = q.accepted ∧
      (q.demand n).2.delivered = q.delivered + min n q.queued ∧
      (q.demand n).2.dropped = q.dropped ∧
      (q.demand n).2.underruns = q.underruns + (if q.queued < n then 1 else 0)

/-- PRIMARY SPEC
A device that grants credit gets real frames only. A take of n frames returns the first n
queued frames, or all of them when fewer are queued, byte for byte and never padded. What it
returns followed by what stays queued is what was queued. The frames returned count as
delivered; nothing is dropped and no underrun is counted (M-5). -/
def audio_queue_take_is_exact : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (q : Audio.Queue lim s) (n : Nat),
    (q.take n).1.spec = s ∧ (q.take n).1.frames = min n q.queued ∧
      (q.take n).1.bytes.data.toList = (q.contents.take n).flatten ∧
      Audio.framesOf (q.take n).1 ++ (q.take n).2.contents = q.contents ∧
      (q.take n).2.accepted = q.accepted ∧
      (q.take n).2.delivered = q.delivered + min n q.queued ∧
      (q.take n).2.dropped = q.dropped ∧ (q.take n).2.underruns = q.underruns

/-- PRIMARY SPEC
A flush the app asks for empties the queue and counts every frame it held as dropped; the
other counters do not change (M-5). -/
def audio_queue_flush_is_counted : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (q : Audio.Queue lim s),
    q.flush.contents = [] ∧ q.flush.dropped = q.dropped + q.queued ∧
      q.flush.accepted = q.accepted ∧ q.flush.delivered = q.delivered ∧
      q.flush.underruns = q.underruns

/-- PRIMARY SPEC
A sound queue can be created exactly when its cap is positive and within the limit for sound
queues. A cap of 0 is an invalid argument; a larger cap is refused with an error that names
the limit. A new queue is empty and all its counters are 0 (M-5). -/
def audio_queue_creation : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (cap : Nat) (policy : Audio.Overflow),
    ((∃ q, Audio.Queue.create lim s cap policy = .ok q) ↔ 0 < cap ∧ cap ≤ lim.audioQueue) ∧
      (cap = 0 → ∃ why, Audio.Queue.create lim s cap policy = .error (.invalidArgument why)) ∧
      (0 < cap → lim.audioQueue < cap →
        Audio.Queue.create lim s cap policy =
          .error (.limitExceeded .audioQueue cap lim.audioQueue)) ∧
      ∀ q, Audio.Queue.create lim s cap policy = .ok q →
        q.cap = cap ∧ q.policy = policy ∧ q.contents = [] ∧ q.accepted = 0 ∧
          q.delivered = 0 ∧ q.dropped = 0 ∧ q.underruns = 0

/-! ## Supporting facts -/

/-- SECONDARY SPEC
The memory of a sound queue is bounded by its cap. It never stores more buffers than it has
frames queued, so a write of no frames stores nothing, and the bytes of the stored buffers,
counting the used part of the oldest one, are at most the bytes of the queued frames plus one
cap, hence at most twice the cap (M-5). -/
def audio_queue_memory_is_bounded : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (q : Audio.Queue lim s),
    q.chunkCount ≤ q.queued ∧ q.heldBytes ≤ (q.queued + q.cap) * s.frameBytes ∧
      q.heldBytes ≤ 2 * q.cap * s.frameBytes

/-- SECONDARY SPEC
The frames of a buffer are its bytes cut into pieces of one frame each: as many pieces as the
buffer has frames, every piece with the bytes of one frame, and joined they are the bytes of
the buffer. No other list of pieces has these properties (M-5). -/
def audio_frames_of_a_buffer : Prop :=
  ∀ p : Audio.Pcm,
    (Audio.framesOf p).length = p.frames ∧
      (∀ f ∈ Audio.framesOf p, f.length = p.spec.frameBytes) ∧
      (Audio.framesOf p).flatten = p.bytes.data.toList ∧
      ∀ fs : List (List UInt8), (∀ f ∈ fs, f.length = p.spec.frameBytes) →
        fs.flatten = p.bytes.data.toList → fs = Audio.framesOf p

end LeanGtk.Spec
