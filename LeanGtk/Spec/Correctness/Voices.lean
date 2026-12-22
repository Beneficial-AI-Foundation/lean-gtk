import LeanGtk.Audio.Voices

/-!
# Clips and voices (Plan.md §4.15, M-2, M-3, M-4, M-5; §5.10)

What a pool of voices gives: exactly the frames asked for, the same however they are asked
for, the exact mix of what each voice gives by itself, within fixed bounds.

Conventions used below. `p.render n` is the next n frames of the pool p and the pool after
them. `p.play c cfg` starts the clip c and gives a handle and the new pool. `p.list` are the
voices, oldest first. `v.advance n` is what the voice v gives by itself in the next n frames,
before its gain, in signed 16-bit with the rate and the layout of the pool, and the voice
after them. `b.sample f c` is the sample of frame f and channel c of a buffer, and 0 where
the buffer has no such frame. A gain is in units of 1/65536; `/` rounds towards −∞. A buffer
in the format of the pool stores a value x as `s.format.quantize x`: saturated and, for
unsigned 8-bit, rounded down to a multiple of 256. Buffers are equal only when their formats
and all their bytes are.
-/

namespace LeanGtk.Spec

open LeanGtk

/-- The buffer `long` is the buffer `b` again and again: the same format, and frame i is frame
i mod (frames of b). -/
def Parts.Repeats (b long : Audio.Pcm) : Prop :=
  long.spec = b.spec ∧ ∀ i c : Nat, i < long.frames → long.sample i c = b.sample (i % b.frames) c

/-! ## What a pool gives -/

/-- PRIMARY SPEC
Rendering gives exactly the n frames asked for, in the format of the pool, so exactly
n × channels × width bytes. It succeeds exactly when n is within the limit on queued frames;
a larger request is refused with a limit error (M-5). -/
def voices_render_exact_frames : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s) (n : Nat),
    (n ≤ lim.audioQueue → ∃ out q, p.render n = .ok (out, q) ∧ out.spec = s ∧
      out.frames = n ∧ out.bytes.size = n * s.channels.count * s.format.width) ∧
    (lim.audioQueue < n → p.render n = .error (.limitExceeded .audioQueue n lim.audioQueue))

/-- PRIMARY SPEC
Rendering does not depend on how it is cut into chunks: a frames and then b frames are, byte
for byte, the a + b frames rendered at once, and the pool that is left is the same, positions,
resampler states and waiting frames included. This holds for every pool, with looping voices
and at every ratio (M-3, M-5). -/
def voices_render_chunks_equal_whole : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s) (a b : Nat),
    a + b ≤ lim.audioQueue →
      ∃ x q y r, ∃ h : y.spec = x.spec,
        p.render a = .ok (x, q) ∧ q.render b = .ok (y, r) ∧
        p.render (a + b) = .ok (x.append y h, r)

/-- PRIMARY SPEC
A pool without voices gives exact silence, and stays as it is (M-2). -/
def voices_empty_pool_is_silent : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s) (n : Nat),
    p.count = 0 → n ≤ lim.audioQueue → p.render n = .ok (Audio.Pcm.silence s n, p)

/-- PRIMARY SPEC
The output is the mix of what each voice gives by itself: each output sample is the exact sum
of sample × gain over the voices, divided once by 65536, rounded down, saturated once to
−32768 … 32767, and stored in the format of the pool. No voice changes what another one
gives (M-2). -/
def voices_render_is_mix_of_voices : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q : Audio.Voices lim s) (n : Nat) (out : Audio.Pcm),
    p.render n = .ok (out, q) → ∀ f c : Nat, f < n → c < s.channels.count →
      out.sample f c = s.format.quantize (max (-32768) (min 32767
        ((p.list.map fun v => (v.advance n).1.sample f c * (v.gain : Int)).sum / 65536)))

/-! ## What a voice gives -/

/-- PRIMARY SPEC
A clip in the pool's own format, played once at unity gain and normal speed with no other
voice, comes out byte for byte and is followed by silence: the first n frames of the clip
with silence after it (M-2, M-3). -/
def voices_single_voice_is_clip : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q r : Audio.Voices lim s) (c : Audio.Clip lim)
    (h : Audio.VoiceId) (n : Nat) (out : Audio.Pcm)
    (hs : (Audio.Pcm.silence s n).spec = c.pcm.spec),
    p.count = 0 → p.play c {} = .ok (h, q) → q.render n = .ok (out, r) →
      out = (c.pcm.append (Audio.Pcm.silence s n) hs).take n

/-- PRIMARY SPEC
The same clip played in a loop comes out again and again without a seam: frame f of the
output is frame f mod L of the clip, where L is the number of frames of the clip, for every
L ≥ 1 (M-2, M-3). -/
def voices_single_loop_is_clip_repeated : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q r : Audio.Voices lim s) (c : Audio.Clip lim)
    (h : Audio.VoiceId) (n : Nat) (out : Audio.Pcm),
    p.count = 0 → c.pcm.spec = s → 0 < c.pcm.frames →
      p.play c { looping := true } = .ok (h, q) → q.render n = .ok (out, r) →
      ∀ f k : Nat, f < n → out.sample f k = c.pcm.sample (f % c.pcm.frames) k

/-- PRIMARY SPEC
In any pool, a new voice gives its clip converted and resampled as one buffer. The ratio r,
output frames over input frames, is exactly (pool rate / clip rate) / speed in lowest terms.
A voice that plays once gives the whole clip in signed 16-bit and the pool's layout, resampled
at r from the start, and then nothing. A looping voice gives the same as any buffer that holds
the clip again and again, for as many frames as that buffer gives; so the end of the clip is
no seam, whatever the length of the clip and the ratio (M-3). -/
def voices_voice_is_resampled_clip : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q : Audio.Voices lim s) (c : Audio.Clip lim)
    (cfg : Audio.PlayConfig) (h : Audio.VoiceId), p.play c cfg = .ok (h, q) →
    ∃ (v : Audio.Voice s) (r : Audio.Ratio),
      q.list = p.list ++ [v] ∧ v.id = h.id ∧ v.gain = cfg.gain ∧
      r.num * (c.pcm.spec.rate * cfg.speed.num) = s.rate * cfg.speed.den * r.den ∧
      Nat.gcd r.num r.den = 1 ∧
      (cfg.looping = false → ∀ n f k : Nat, f < n → (v.advance n).1.sample f k =
        ((c.pcm.convert s.channels .s16le).resampleChunk r s.rate {}).2.sample f k) ∧
      (cfg.looping = true → 0 < c.pcm.frames → ∀ long : Audio.Pcm, Parts.Repeats c.pcm long →
        ∀ n f k : Nat, f < n → n ≤ long.frames * r.num / r.den → (v.advance n).1.sample f k =
          ((long.convert s.channels .s16le).resampleChunk r s.rate {}).2.sample f k)

/-- PRIMARY SPEC
At normal speed a voice that plays once agrees with the conversions of whole buffers: when the
clip, converted to signed 16-bit in the pool's layout, can be resampled to the pool's rate
with `Pcm.resample`, the voice alone at unity gain gives that buffer, stored in the format of
the pool, followed by silence (M-3). -/
def voices_voice_matches_whole_resample : Prop :=
  ∀ (lim : Limits) (kind : LimitKind) (s : Audio.Spec) (p q r : Audio.Voices lim s)
    (c : Audio.Clip lim) (h : Audio.VoiceId) (n : Nat) (out whole : Audio.Pcm),
    p.count = 0 → p.play c {} = .ok (h, q) → q.render n = .ok (out, r) →
      (c.pcm.convert s.channels .s16le).resample lim kind s.rate = .ok whole →
      ∀ f k : Nat, f < n → k < s.channels.count →
        out.sample f k = s.format.quantize (whole.sample f k)

/-! ## Bounds -/

/-- PRIMARY SPEC
The pool and its work are bounded. A pool never holds more voices than the limit. A clip is
accepted exactly when there is a place, the gain is at most 256 times unity, and the ratio of
the voice is in range; a full pool refuses with a limit error and no voice is stolen. The
ratio of every voice lies between 1/64 and 64, fewer than 64 resampled frames wait in it, and
n output frames read at most 64 × n frames of its clip, however short the clip is (M-5). -/
def voices_pool_bounded : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s),
    p.count ≤ lim.audioVoices ∧
    (∀ (c : Audio.Clip lim) (cfg : Audio.PlayConfig), (∃ o, p.play c cfg = .ok o) ↔
      p.count < lim.audioVoices ∧ cfg.gain ≤ 256 * 65536 ∧
        ∃ r, Audio.voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok r) ∧
    (p.count = lim.audioVoices → ∀ (c : Audio.Clip lim) (cfg : Audio.PlayConfig),
      p.play c cfg =
        .error (.limitExceeded .audioVoices (lim.audioVoices + 1) lim.audioVoices)) ∧
    ∀ v ∈ p.list, v.step.num ≤ 64 * v.step.den ∧ v.step.den ≤ 64 * v.step.num ∧
      v.ready.frames < 64 ∧ ∀ n : Nat, v.reads n ≤ 64 * n

/-- SECONDARY SPEC
The ratio of a voice, output frames over input frames, is (pool rate / clip rate) / speed in
lowest terms. It is accepted exactly when it lies between 1/64 and 64 and neither part is
above 2^31 (M-3). -/
def voices_ratio_checked : Prop :=
  ∀ (rate own : Nat) (speed : Audio.Ratio), 0 < rate → 0 < own →
    ∃ r : Audio.Ratio, r.num * (own * speed.num) = rate * speed.den * r.den ∧
      Nat.gcd r.num r.den = 1 ∧
      ((r.num ≤ 64 * r.den ∧ r.den ≤ 64 * r.num ∧ r.num ≤ 2147483648 ∧ r.den ≤ 2147483648) →
        Audio.voiceStep rate own speed = .ok r) ∧
      (¬ (r.num ≤ 64 * r.den ∧ r.den ≤ 64 * r.num ∧ r.num ≤ 2147483648 ∧ r.den ≤ 2147483648) →
        ∃ what, Audio.voiceStep rate own speed = .error (.invalidArgument what))

/-! ## Stopping, ending and handles -/

/-- PRIMARY SPEC
A stopped voice adds nothing from the next frame on: it is no longer playing, the output is
the mix of the other voices, and a clip that is started and stopped before the next render
leaves every later output as if it had never been started. After stopping all voices the pool
gives silence (M-2, M-5). -/
def voices_stopped_voice_is_silent : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s),
    (∀ h : Audio.VoiceId, (p.stop h).isPlaying h = false ∧
      (p.stop h).list = p.list.filter (fun v => v.id != h.id) ∧
      ∀ (n : Nat) (out : Audio.Pcm) (q : Audio.Voices lim s), (p.stop h).render n = .ok (out, q) →
        ∀ f c : Nat, f < n → c < s.channels.count →
          out.sample f c = s.format.quantize (max (-32768) (min 32767
            (((p.list.filter fun v => v.id != h.id).map fun v =>
              (v.advance n).1.sample f c * (v.gain : Int)).sum / 65536)))) ∧
    (∀ (c : Audio.Clip lim) (cfg : Audio.PlayConfig) (h : Audio.VoiceId) (q : Audio.Voices lim s),
      p.play c cfg = .ok (h, q) → ∀ n : Nat,
        ((q.stop h).render n).map Prod.fst = (p.render n).map Prod.fst) ∧
    ∀ n : Nat, n ≤ lim.audioQueue → p.stopAll.render n = .ok (Audio.Pcm.silence s n, p.stopAll)

/-- PRIMARY SPEC
A voice that plays once leaves the pool by itself, exactly when its clip is used up: after n
frames it is still playing exactly when the clip gives more than n frames,
⌊clip frames × r⌋ > n, at the ratio r of the voice. An empty clip is gone after the first
render (M-3, M-5). -/
def voices_ended_voice_leaves : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q r : Audio.Voices lim s) (c : Audio.Clip lim)
    (cfg : Audio.PlayConfig) (h : Audio.VoiceId) (n : Nat) (out : Audio.Pcm) (step : Audio.Ratio),
    cfg.looping = false → p.play c cfg = .ok (h, q) →
      Audio.voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok step →
      q.render n = .ok (out, r) →
      (r.isPlaying h = true ↔ n < c.pcm.frames * step.num / step.den)

/-- PRIMARY SPEC
Handles are unique for the life of a pool. The voices of a pool have different numbers; a
handle that `play` gave is playing, is never given again by a later `play`, whatever happened
in between, and once its voice has left the pool it never plays again (M-5). -/
def voices_handles_unique : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p q : Audio.Voices lim s) (c : Audio.Clip lim)
    (cfg : Audio.PlayConfig) (h : Audio.VoiceId), p.play c cfg = .ok (h, q) →
      (q.list.map fun v => v.id).Nodup ∧ p.isPlaying h = false ∧ q.isPlaying h = true ∧
      ∀ r : Audio.Voices lim s, Audio.Voices.Later q r →
        (∀ (c' : Audio.Clip lim) (cfg' : Audio.PlayConfig) (h' : Audio.VoiceId)
            (t : Audio.Voices lim s), r.play c' cfg' = .ok (h', t) → h' ≠ h) ∧
        (r.isPlaying h = false → ∀ t : Audio.Voices lim s, Audio.Voices.Later r t →
          t.isPlaying h = false)

/-- SECONDARY SPEC
Setting a gain is refused exactly above 256 times unity. Setting a gain or looping changes
that one field of the named voice and nothing else, and nothing at all when the voice has
left the pool (M-2). -/
def voices_changes_touch_one_voice : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s) (h : Audio.VoiceId),
    (∀ g : Nat, g ≤ 256 * 65536 → ∃ q, p.setGain h g = .ok q ∧
      q.list = p.list.map fun v => if v.id = h.id then { v with gain := g } else v) ∧
    (∀ g : Nat, 256 * 65536 < g → ∃ what, p.setGain h g = .error (.invalidArgument what)) ∧
    (∀ b : Bool, (p.setLooping h b).list =
      p.list.map fun v => if v.id = h.id then { v with looping := b } else v) ∧
    (p.isPlaying h = false → (∀ g q, p.setGain h g = .ok q → q = p) ∧
      ∀ b : Bool, p.setLooping h b = p)

/-! ## Clips and kernels -/

/-- SECONDARY SPEC
A clip from a file is exactly what the bounded WAV decoder accepts, with the same buffer, and
a file it refuses gives the same error. A clip from a buffer is that buffer, accepted exactly
when its format is in scope and its bytes are within the limit for clips (M-4). -/
def clip_sources_checked : Prop :=
  ∀ (lim : Limits),
    (∀ (b : ByteArray) (c : Audio.Clip lim),
      Audio.Clip.ofWav lim b = .ok c ↔ Audio.Wav.decode lim b = .ok c.pcm) ∧
    (∀ (b : ByteArray) (e : Error),
      Audio.Clip.ofWav lim b = .error e ↔ Audio.Wav.decode lim b = .error e) ∧
    ∀ (p : Audio.Pcm) (c : Audio.Clip lim), Audio.Clip.ofPcm lim p = .ok c ↔
      (8000 ≤ p.spec.rate ∧ p.spec.rate ≤ lim.audioRate) ∧ p.bytes.size ≤ lim.audioClip ∧
        c.pcm = p

/-- SECONDARY SPEC
Reading a buffer again and again by copying slices, which compiled code does, gives the bytes
of the reference that picks frame (pos + f) mod length for each frame f (P-1). -/
def voices_repeat_fast_is_reference : Prop :=
  (∀ (p : Audio.Pcm) (pos n : Nat), p.cycle pos n = p.cycleFast pos n) ∧
    ∀ (p : Audio.Pcm) (pos n f c : Nat), f < n →
      (p.cycle pos n).sample f c = p.sample ((pos + f) % p.frames) c

end LeanGtk.Spec
