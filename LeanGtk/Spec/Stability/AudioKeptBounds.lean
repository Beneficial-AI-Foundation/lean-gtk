import LeanGtk.Audio.Session
import LeanGtk.Audio.Voices

/-! # What the sound of a program keeps and copies (Plan.md §4.1 S-7, §4.15 M-3, M-5, review/PLAN.md §7b) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-7, M-5. The sound that waits in all streams of a session, in every state: at most 8 bytes for each frame of
`audioQueue` in each of `audioStreams` streams. That is twice the queue, because the oldest buffer stays whole until
its last frame is played, with at most 4 bytes for a frame. -/
def audio_queues_bounded : Prop :=
  ∀ (lim : Limits) (s : Audio.Session lim),
    (s.entries.map fun e => e.stream.queue.heldBytes).sum ≤ lim.audioStreams * (8 * lim.audioQueue)

/-- PRIMARY SPEC
S-7, M-3, M-5. The copies of a conversion. Another layout or sample format makes a buffer at most four times as large.
Another rate makes one within the limit that the caller names, or none. A voice of a pool copies only what the next
`n` frames need, never its whole clip: at most 64 · `n` frames, which take at most 256 · `n` bytes as they are and
as many after the conversion. Between two calls fewer than 64 frames wait. -/
def audio_copies_bounded : Prop :=
  (∀ (p : Audio.Pcm) (ch : Audio.Channels) (fmt : Audio.SampleFormat),
    (p.convert ch fmt).bytes.size ≤ 4 * p.bytes.size) ∧
  (∀ (lim : Limits) (kind : LimitKind) (rate : Nat) (p q : Audio.Pcm),
    p.resample lim kind rate = .ok q → q.bytes.size ≤ lim.get kind) ∧
  ∀ (lim : Limits) (s : Audio.Spec) (pool : Audio.Voices lim s), ∀ v ∈ pool.list,
    v.ready.frames < 64 ∧ v.clip.bytes.size ≤ lim.audioClip ∧
    ∀ n, let part := v.clip.cycle v.pos (v.reads n)
      part.bytes.size ≤ 256 * n ∧ (part.convert s.channels .s16le).bytes.size ≤ 256 * n

end LeanGtk.Spec
