import LeanGtk.Audio.Clip
import LeanGtk.Audio.Fast.All

/-!
# Voices: playing clips together (Plan.md §4.15 M-2, M-3, M-5, §5.10)

`Voices lim s` is a pool of at most `lim.audioVoices` voices. Each voice plays one clip, once
or in a loop, with its own gain and speed. Each frame the app asks for `n` frames
(`Voices.render`) and writes them to a stream of the format `s`.

**One voice.** A voice reads its clip as an endless repetition (`Pcm.cycle`). What it reads is
converted to the layout of the pool in signed 16-bit and resampled at one exact ratio
(`Voice.step`, output frames over input frames). `Voice.advance n` gives the next `n` frames
and the voice after them. A voice that plays once has only the outputs that the frames up to
the end of its clip give (`Voice.serve`); it never reads past the end. A loop goes on with the
same resampler state, so there is no seam: it sounds like one long buffer that holds the clip
again and again.

**Surplus.** Going up, one input frame gives several output frames. A voice reads the fewest
input frames that give what is asked (`Ratio.inputsFor`) and keeps the rest (`Voice.ready`),
fewer than `maxStep` frames. Because it reads the fewest, its state depends only on how many
frames it has given in all, not on how they were asked for (`Voice.advance_add`).

**The mix.** `Voices.render` mixes the voices once with their gains (`Pcm.mixFrames`: one exact
sum, one rounding, one saturation) and stores the result in the format of `s`. Voices that
have nothing left leave the pool.

**Bounded work.** The ratio of a voice is at most `maxStep` = 64 either way and is refused
outside that range, so `n` output frames read at most `64 · n` input frames for each voice
(`Voice.reads_le`), whatever the length of the clip. `render` refuses more than
`lim.audioQueue` frames. Gains are at most `maxVoiceGain`.

**A full pool refuses.** `play` on a full pool is `Error.limitExceeded .audioVoices`; no voice
is stolen. An app that prefers to replace a sound stops one first, for example
`Voices.oldest`. Handles are numbered from a counter and never used again.

**Changes** (`stop`, `setGain`, `setLooping`) apply from the next rendered frame, with no ramp.
A handle whose voice has left the pool is not an error: voices leave by themselves, so an app
cannot know in time. The speed of a voice is fixed when it starts, because the state of a
resampler belongs to its ratio.
-/

namespace LeanGtk.Audio

/-! ## Reading a clip again and again -/

namespace Pcm

/-- `n` frames of the endless repetition of `p`, from frame `pos` on: frame `f` is frame
`(pos + f) mod p.frames` of `p`. The repetition of an empty buffer is silence. This is the
reference; compiled code copies slices (`cycleFast`). -/
def cycle (p : Pcm) (pos n : Nat) : Pcm :=
  ofFn p.spec n fun f c => p.sample ((pos + f) % p.frames) c

/-- Repetition keeps the format. -/
@[simp] theorem spec_cycle (p : Pcm) (pos n : Nat) : (p.cycle pos n).spec = p.spec := rfl

/-- The repetition has as many frames as asked. -/
@[simp] theorem frames_cycle (p : Pcm) (pos n : Nat) : (p.cycle pos n).frames = n :=
  frames_ofFn _ _ _

/-- Each frame of the repetition is a frame of the buffer. -/
theorem sample_cycle (p : Pcm) (pos : Nat) {n f : Nat} (hf : f < n) (c : Nat) :
    (p.cycle pos n).sample f c = p.sample ((pos + f) % p.frames) c := by
  by_cases hc : c < p.spec.channels.count
  · exact (sample_ofFn _ hf hc).trans (SampleFormat.quantize_of_carries (p.carries_sample _ c))
  · rw [sample_of_channel_ge _ (Nat.le_of_not_lt hc),
      sample_of_channel_ge _ (by exact Nat.le_of_not_lt hc)]

/-- Reading on from where a first read ended is one read. -/
theorem cycle_add (p : Pcm) (pos a b : Nat)
    (h : (p.cycle (pos + a) b).spec = (p.cycle pos a).spec) :
    p.cycle pos (a + b) = (p.cycle pos a).append (p.cycle (pos + a) b) h := by
  refine ext_sample rfl (by simp) fun f c hf _ => ?_
  rw [frames_cycle] at hf
  rw [sample_cycle p pos hf, sample_append, frames_cycle]
  by_cases ha : f < a
  · simp only [ha, ↓reduceIte]; rw [sample_cycle p pos ha]
  · simp only [ha, ↓reduceIte]
    rw [sample_cycle p _ (by omega), show pos + a + (f - a) = pos + f by omega]

/-- The position counts modulo the length. -/
theorem cycle_mod (p : Pcm) (pos n : Nat) : p.cycle (pos % p.frames) n = p.cycle pos n := by
  refine ext_sample rfl (by simp) fun f c hf _ => ?_
  rw [frames_cycle] at hf
  rw [sample_cycle p _ hf, sample_cycle p _ hf, Nat.mod_add_mod]

/-- A read that stays inside the buffer is a slice of it. -/
theorem cycle_eq_extract (p : Pcm) {pos n : Nat} (h : pos + n ≤ p.frames) :
    p.cycle pos n = p.extract pos (pos + n) := by
  refine ext_sample rfl (by rw [frames_cycle, frames_extract]; omega) fun f c hf _ => ?_
  rw [frames_cycle] at hf
  have e : p.extract pos (pos + n) = (p.take (pos + n)).drop pos :=
    ext_samples rfl (by
      rw [samples_extract, samples_drop, samples_take, List.drop_take, Nat.sub_mul]; rfl)
  rw [sample_cycle p _ hf, e, Gain.sample_drop, Gain.sample_take _ (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The first pass is the buffer. -/
theorem cycle_self (p : Pcm) : p.cycle 0 p.frames = p := by
  refine ext_sample rfl (by simp) fun f c hf _ => ?_
  rw [frames_cycle] at hf
  rw [sample_cycle p _ hf, Nat.zero_add, Nat.mod_eq_of_lt hf]

/-- The loop of `cycleFast`: append `n` frames from frame `q` on, one slice for each pass. -/
def cycleGo (p : Pcm) (hp : 0 < p.frames) (q n : Nat) (_hq : q < p.frames)
    (acc : Pcm) (h : acc.spec = p.spec) : Pcm :=
  if n = 0 then acc
  else
    cycleGo p hp 0 (n - min n (p.frames - q)) hp
      (acc.append (p.extract q (q + min n (p.frames - q)))
        (show (p.extract q (q + min n (p.frames - q))).spec = acc.spec from h.symm))
      ((spec_append _ _ _).trans h)
termination_by n
decreasing_by omega

/-- The loop appends the repetition. -/
theorem cycleGo_eq (p : Pcm) (hp : 0 < p.frames) (q n : Nat) (hq : q < p.frames) (acc : Pcm)
    (h : acc.spec = p.spec) :
    (cycleGo p hp q n hq acc h).spec = p.spec ∧
      (cycleGo p hp q n hq acc h).samples = acc.samples ++ (p.cycle q n).samples := by
  induction n using Nat.strongRecOn generalizing q acc with
  | ind n ih =>
    unfold cycleGo
    by_cases hn : n = 0
    · subst hn
      have e : (p.cycle q 0).samples = [] := List.eq_nil_of_length_eq_zero (by
        rw [length_samples, sampleCount, frames_cycle, Nat.zero_mul])
      simp only [↓reduceIte, e, List.append_nil, h, and_self]
    · simp only [hn, ↓reduceIte]
      have hm : 0 < min n (p.frames - q) ∧ min n (p.frames - q) ≤ n ∧
          q + min n (p.frames - q) ≤ p.frames := by omega
      have hw : n - min n (p.frames - q) = 0 ∨ q + min n (p.frames - q) = p.frames := by omega
      generalize min n (p.frames - q) = m at *
      obtain ⟨i1, i2⟩ := ih (n - m) (by omega) 0 hp
        (acc.append (p.extract q (q + m))
          (show (p.extract q (q + m)).spec = acc.spec from h.symm)) ((spec_append _ _ _).trans h)
      refine ⟨i1, i2.trans ?_⟩
      have e : p.cycle 0 (n - m) = p.cycle (q + m) (n - m) := by
        rcases hw with hw | hw
        · rw [hw]
          exact ext_sample rfl (by simp) fun f c hf _ => by simp at hf
        · rw [hw, ← cycle_mod p p.frames, Nat.mod_self]
      have hs : (p.cycle (q + m) (n - m)).spec = (p.cycle q m).spec := rfl
      have e2 := congrArg samples (cycle_add p q m (n - m) hs)
      rw [show m + (n - m) = n by omega, samples_append] at e2
      rw [samples_append, ← cycle_eq_extract p hm.2.2, e, e2, List.append_assoc]

/-- `cycle` by copying slices: one for each pass over the buffer. -/
def cycleFast (p : Pcm) (pos n : Nat) : Pcm :=
  if hp : 0 < p.frames then
    cycleGo p hp (pos % p.frames) n (Nat.mod_lt _ hp) (empty p.spec) (spec_empty _)
  else silence p.spec n

/-- P-1: copying slices gives the repetition; compiled code copies slices. -/
@[csimp] theorem cycle_eq_cycleFast : @cycle = @cycleFast := by
  funext p pos n
  unfold cycleFast
  by_cases hp : 0 < p.frames
  · simp only [hp, ↓reduceDIte]
    have h := cycleGo_eq p hp (pos % p.frames) n (Nat.mod_lt _ hp) (empty p.spec) (spec_empty _)
    refine ext_samples h.1.symm ?_
    rw [h.2, samples_empty, List.nil_append, cycle_mod]
  · simp only [hp, ↓reduceDIte]
    refine ext_sample rfl (by simp) fun f c hf _ => ?_
    rw [frames_cycle] at hf
    rw [sample_cycle p _ hf, sample_silence, sample_of_frame_ge c (by omega)]

/-- Appending after dropping frames that the first buffer has. -/
theorem drop_append_of_le (p q : Pcm) {m : Nat} (hm : m ≤ p.frames) (h : q.spec = p.spec)
    (h' : q.spec = (p.drop m).spec) : (p.drop m).append q h' = (p.append q h).drop m := by
  refine ext_sample rfl (by simp only [frames_append, frames_drop]; omega) fun f c _ _ => ?_
  rw [sample_append, Gain.sample_drop, Gain.sample_drop, sample_append, frames_drop]
  by_cases hf : m + f < p.frames
  · have hf' : f < p.frames - m := by omega
    simp only [hf, hf', ↓reduceIte]
  · have hf' : ¬ f < p.frames - m := by omega
    simp only [hf, hf', ↓reduceIte]
    rw [show f - (p.frames - m) = m + f - p.frames by omega]

/-- Taking frames that the first buffer has. -/
theorem take_append_of_le (p q : Pcm) {m : Nat} (hm : m ≤ p.frames) (h : q.spec = p.spec) :
    (p.append q h).take m = p.take m := by
  refine ext_sample rfl (by simp only [frames_append, frames_take]; omega) fun f c hf _ => ?_
  have hf' : f < m := by rw [frames_take] at hf; omega
  rw [Gain.sample_take _ hf', Gain.sample_take _ hf', sample_append]
  have : f < p.frames := by omega
  simp only [this, ↓reduceIte]

/-- Dropping twice. -/
theorem drop_drop (p : Pcm) (a b : Nat) : (p.drop a).drop b = p.drop (a + b) :=
  ext_samples rfl (by
    simp only [samples_drop, spec_drop, List.drop_drop, Nat.add_mul])

/-- The first `a + b` frames are the first `a` and the next `b`. -/
theorem samples_take_add (p : Pcm) (a b : Nat) :
    (p.take (a + b)).samples = (p.take a).samples ++ ((p.drop a).take b).samples := by
  simp only [samples_take, samples_drop, spec_drop, Nat.add_mul, List.take_add]

end Pcm

/-! ## Ratios of voices -/

/-- The most output frames for one input frame, and the most input frames for one output
frame, of a voice: 64, six octaves at equal rates. -/
def maxStep : Nat := 64

/-- The largest part of the reduced ratio of a voice, 2^31: the range of the fast
resampler. -/
def maxStepPart : Nat := 2147483648

/-- The largest gain of a voice, 256 times unity. 64 voices at this gain still go through the
fast mixer. -/
def maxVoiceGain : Nat := 16777216

/-- The ratio is within `maxStep` either way and its parts are within `maxStepPart`. -/
def StepInRange (r : Ratio) : Prop :=
  r.num ≤ maxStep * r.den ∧ r.den ≤ maxStep * r.num ∧ r.num ≤ maxStepPart ∧
    r.den ≤ maxStepPart

instance (r : Ratio) : Decidable (StepInRange r) := by unfold StepInRange; infer_instance

/-- Reading the fewest input frames for `d` more outputs gives fewer than `maxStep` outputs
too many. -/
theorem outputs_inputsFor_lt {r : Ratio} (hr : StepInRange r) {phase : Nat}
    (h : phase < r.den) (d : Nat) : r.outputs phase (r.inputsFor phase d) < d + maxStep := by
  have hs : 0 < maxStep := by decide
  cases hk : r.inputsFor phase d with
  | zero => rw [r.outputs_zero h]; omega
  | succ k =>
    have h1 : r.outputs phase k < d := by
      have h0 : ¬ r.inputsFor phase d ≤ k := by omega
      rw [r.inputsFor_le_iff] at h0
      omega
    have h2 : r.outputs (r.phaseAfter phase k) 1 < maxStep + 1 := by
      have hp := r.phaseAfter_lt phase k
      unfold Ratio.outputs
      rw [Nat.div_lt_iff_lt_mul r.den_pos, Nat.add_mul maxStep 1]
      have := hr.1
      omega
    rw [r.outputs_add]
    omega

/-- `d` outputs need at most `maxStep · d` input frames. -/
theorem inputsFor_le {r : Ratio} (hr : StepInRange r) (phase d : Nat) :
    r.inputsFor phase d ≤ maxStep * d := by
  rw [r.inputsFor_le_iff]
  unfold Ratio.outputs
  rw [Nat.le_div_iff_mul_le r.den_pos]
  have := Nat.mul_le_mul_left d hr.2.1
  have e : maxStep * d * r.num = d * (maxStep * r.num) := by
    rw [Nat.mul_comm maxStep, Nat.mul_assoc]
  omega

/-! ## One voice -/

/-- The format voices are mixed in: the rate and the layout of the pool in signed 16-bit, so
that an unsigned 8-bit pool rounds only once, after the mix. -/
def workSpec (s : Spec) : Spec := { s with format := .s16le }

/-- One playing clip in a pool of the format `s`. -/
@[ext] structure Voice (s : Spec) where
  /-- The number of the voice; its handle. -/
  id : Nat
  /-- The clip it plays. -/
  clip : Pcm
  /-- The gain in units of 1/65536. -/
  gain : Nat
  /-- Output frames over input frames: the rate of the pool over the rate of the clip times
  the speed of the voice. -/
  step : Ratio
  /-- Does it start again at the end of the clip? -/
  looping : Bool
  /-- The next frame of the clip to read. -/
  pos : Nat := 0
  /-- The state of the resampler. -/
  state : Resample.State := {}
  /-- Resampled frames that were not asked for yet. -/
  ready : Pcm := Pcm.empty (workSpec s)
  /-- They have the format voices are mixed in. -/
  ready_spec : ready.spec = workSpec s := by rfl

namespace Voice

variable {s : Spec}

/-- The next `k` input frames, converted and resampled: the state of the resampler after them,
and the outputs. -/
def chunk (v : Voice s) (k : Nat) : Resample.State × Pcm :=
  ((v.clip.cycle v.pos k).convert s.channels .s16le).resampleChunk v.step s.rate v.state

/-- The outputs have the format voices are mixed in. -/
theorem spec_chunk (v : Voice s) (k : Nat) : (v.chunk k).2.spec = v.ready.spec :=
  v.ready_spec.symm

/-- The voice resampled `k` more input frames; the outputs wait in `ready`. -/
def feed (v : Voice s) (k : Nat) : Voice s :=
  let o := v.chunk k
  { v with
    pos := if v.looping then (v.pos + k) % v.clip.frames else v.pos + k
    state := o.1
    ready := v.ready.append o.2 (v.spec_chunk k)
    ready_spec := v.ready_spec }

/-- The voice without the first `m` waiting frames. -/
def cut (v : Voice s) (m : Nat) : Voice s :=
  { v with ready := v.ready.drop m, ready_spec := v.ready_spec }

/-- The outputs left to a voice that plays its clip to the end and stops: those that wait and
those that the rest of the clip gives. -/
def left (v : Voice s) : Nat :=
  v.ready.frames + v.step.outputs v.state.phase (v.clip.frames - v.pos)

/-- Does the voice go on for ever? A loop does, unless its clip is empty. -/
def endless (v : Voice s) : Bool := v.looping && decide (0 < v.clip.frames)

/-- How many of the next `n` frames the voice sounds in: all of them in a loop, and otherwise
no more than are left. -/
def serve (v : Voice s) (n : Nat) : Nat := if v.endless then n else min n v.left

/-- The input frames to read so that `m` frames are ready: the fewest that are enough. -/
def need (v : Voice s) (m : Nat) : Nat := v.step.inputsFor v.state.phase (m - v.ready.frames)

/-- The input frames that the next `n` frames read from the clip. -/
def reads (v : Voice s) (n : Nat) : Nat := v.need (v.serve n)

/-- The next `n` frames of the voice alone, before its gain, and the voice after them. When
the voice ends first, the buffer is shorter (`serve`). -/
def advance (v : Voice s) (n : Nat) : Pcm × Voice s :=
  let m := v.serve n
  let w := v.feed (v.need m)
  (w.ready.take m, w.cut m)

/-- Has the voice nothing left to play? -/
def ended (v : Voice s) : Bool := v.serve 1 == 0

/-- What holds of every voice of a pool. -/
structure Good (lim : Limits) (v : Voice s) : Prop where
  /-- The clip is in scope. -/
  valid : v.clip.spec.Valid lim
  /-- The clip is within the limit. -/
  size_le : v.clip.bytes.size ≤ lim.audioClip
  /-- The gain is bounded. -/
  gain_le : v.gain ≤ maxVoiceGain
  /-- The ratio is bounded. -/
  step_ok : StepInRange v.step
  /-- The state belongs to the ratio. -/
  phase_lt : v.state.phase < v.step.den
  /-- Few frames wait. -/
  ready_lt : v.ready.frames < maxStep

/-! ### Feeding -/

/-- Feeding gives the outputs the ratio says. -/
theorem frames_feed {v : Voice s} (h : v.state.phase < v.step.den) (k : Nat) :
    (v.feed k).ready.frames = v.ready.frames + v.step.outputs v.state.phase k ∧
      (v.feed k).state.phase = v.step.phaseAfter v.state.phase k := by
  have := Pcm.frames_resampleChunk v.step s.rate h
    ((v.clip.cycle v.pos k).convert s.channels .s16le)
  rw [Pcm.frames_convert, Pcm.frames_cycle] at this
  refine ⟨?_, this.2⟩
  show (v.ready.append (v.chunk k).2 (v.spec_chunk k)).frames = _
  rw [Pcm.frames_append]
  exact congrArg _ this.1

/-- `chunk` as a call of the resampler. -/
theorem chunk_eq (v : Voice s) (k : Nat) :
    v.chunk k = ((v.clip.cycle v.pos k).convert s.channels .s16le).resampleChunk v.step s.rate
      v.state := rfl

/-- The outputs of a chunk are appended to those that wait. -/
theorem samples_feed (v : Voice s) (k : Nat) :
    (v.feed k).ready.samples = v.ready.samples ++ (v.chunk k).2.samples :=
  Pcm.samples_append _ _ (v.spec_chunk k)

/-- After feeding, the voice reads on from where it stopped. -/
theorem cycle_feed (v : Voice s) (i j : Nat) :
    v.clip.cycle (v.feed i).pos j = v.clip.cycle (v.pos + i) j := by
  show v.clip.cycle (if v.looping then (v.pos + i) % v.clip.frames else v.pos + i) j = _
  split
  · exact Pcm.cycle_mod _ _ _
  · rfl

/-- The chunk after a chunk, from the state the first one left. -/
theorem chunk_feed (v : Voice s) (i j : Nat) :
    (v.feed i).chunk j = ((v.clip.cycle (v.pos + i) j).convert s.channels .s16le).resampleChunk
      v.step s.rate (v.chunk i).1 := by
  rw [← cycle_feed]
  exact chunk_eq (v.feed i) j

/-- Two chunks are one. -/
theorem chunk_add {v : Voice s} (h : v.state.phase < v.step.den) (i j : Nat) :
    (v.chunk (i + j)).1 = ((v.feed i).chunk j).1 ∧
      (v.chunk (i + j)).2.samples =
        (v.chunk i).2.samples ++ ((v.feed i).chunk j).2.samples := by
  have hsp : (v.clip.cycle (v.pos + i) j).spec = (v.clip.cycle v.pos i).spec := rfl
  have hsc : ((v.clip.cycle (v.pos + i) j).convert s.channels .s16le).spec =
      ((v.clip.cycle v.pos i).convert s.channels .s16le).spec := rfl
  obtain ⟨hs, h2⟩ := Pcm.resampleChunk_append v.step s.rate h
    ((v.clip.cycle v.pos i).convert s.channels .s16le)
    ((v.clip.cycle (v.pos + i) j).convert s.channels .s16le) hsc
  rw [← Pcm.convert_append _ _ _ _ hsp hsc, ← Pcm.cycle_add] at h2
  rw [chunk_feed, chunk_eq v (i + j), chunk_eq v i, h2]
  exact ⟨rfl, Pcm.samples_append _ _ hs⟩

/-- Feeding `i` and then `j` frames is feeding `i + j`. -/
theorem feed_add {v : Voice s} (h : v.state.phase < v.step.den) (i j : Nat) :
    v.feed (i + j) = (v.feed i).feed j := by
  have hc := chunk_add h i j
  refine Voice.ext rfl rfl rfl rfl rfl ?_ hc.1 (Pcm.ext_samples ?_ ?_)
  · show (if v.looping then (v.pos + (i + j)) % v.clip.frames else v.pos + (i + j)) =
      if v.looping then ((if v.looping then (v.pos + i) % v.clip.frames else v.pos + i) + j) %
        v.clip.frames
      else (if v.looping then (v.pos + i) % v.clip.frames else v.pos + i) + j
    cases v.looping <;> simp [Nat.add_assoc]
  · exact (v.feed (i + j)).ready_spec.trans ((v.feed i).feed j).ready_spec.symm
  · rw [samples_feed, samples_feed, samples_feed, hc.2, List.append_assoc]

/-- Waiting frames that were given away make no difference to feeding. -/
theorem feed_cut {v : Voice s} {m : Nat} (hm : m ≤ v.ready.frames) (k : Nat) :
    (v.cut m).feed k = (v.feed k).cut m :=
  Voice.ext rfl rfl rfl rfl rfl rfl rfl (Pcm.drop_append_of_le _ (v.chunk k).2 hm
    (v.spec_chunk k) (v.spec_chunk k))

/-- Cutting twice. -/
theorem cut_cut (v : Voice s) (a b : Nat) : (v.cut a).cut b = v.cut (a + b) :=
  Voice.ext rfl rfl rfl rfl rfl rfl rfl (Pcm.drop_drop _ _ _)

/-- `k` input frames are enough for `m` outputs exactly when `need` says so. -/
theorem need_le_iff (v : Voice s) (m k : Nat) :
    v.need m ≤ k ↔ m ≤ v.ready.frames + v.step.outputs v.state.phase k := by
  unfold need
  rw [Ratio.inputsFor_le_iff]
  omega

/-- After feeding what is needed, enough frames are ready. -/
theorem le_ready {v : Voice s} (h : v.state.phase < v.step.den) (m : Nat) :
    m ≤ (v.feed (v.need m)).ready.frames := by
  rw [(frames_feed h _).1]
  exact (need_le_iff v m _).mp (Nat.le_refl _)

/-- The need for `a + b` frames is the need for `a` and then for `b`. -/
theorem need_add {v : Voice s} (h : v.state.phase < v.step.den) (a b : Nat) :
    v.need (a + b) = v.need a + ((v.feed (v.need a)).cut a).need b := by
  have hr := le_ready h a
  have hf := frames_feed h (v.need a)
  have key : ∀ k, v.need (a + b) ≤ k ↔ v.need a + ((v.feed (v.need a)).cut a).need b ≤ k := by
    intro k
    rw [need_le_iff]
    by_cases hk : v.need a ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_le_add_iff_left, need_le_iff, Ratio.outputs_add]
      show _ ↔ b ≤ ((v.feed (v.need a)).ready.drop a).frames +
        v.step.outputs (v.feed (v.need a)).state.phase j
      rw [Pcm.frames_drop, hf.2]
      rw [hf.1] at hr ⊢
      omega
    · have hk' : ¬ a ≤ v.ready.frames + v.step.outputs v.state.phase k :=
        fun x => hk ((need_le_iff v a k).mpr x)
      constructor <;> intro <;> omega
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))

/-! ### Advancing -/

/-- The voice gives as many frames as `serve` says. -/
theorem frames_advance {v : Voice s} (h : v.state.phase < v.step.den) (n : Nat) :
    (v.advance n).1.frames = v.serve n := by
  show ((v.feed _).ready.take _).frames = _
  rw [Pcm.frames_take]
  exact Nat.min_eq_left (le_ready h _)

/-- What a voice gives has the format voices are mixed in. -/
theorem spec_advance (v : Voice s) (n : Nat) : (v.advance n).1.spec = workSpec s := v.ready_spec

/-- The state still belongs to the ratio. -/
theorem phase_advance {v : Voice s} (h : v.state.phase < v.step.den) (n : Nat) :
    (v.advance n).2.state.phase < (v.advance n).2.step.den := by
  show (v.feed _).state.phase < v.step.den
  rw [(frames_feed h _).2]
  exact v.step.phaseAfter_lt _ _

/-- A voice that plays once has as many frames less as it gave. -/
theorem left_advance {v : Voice s} (h : v.state.phase < v.step.den) (he : v.endless = false)
    (hl : v.looping = false ∨ v.clip.frames = 0) (n : Nat) :
    (v.advance n).2.left = v.left - v.serve n := by
  have hs : v.serve n ≤ v.left := by unfold serve; rw [he]; simp; omega
  have hf := frames_feed h (v.need (v.serve n))
  have hr := le_ready h (v.serve n)
  have hn := (need_le_iff v (v.serve n) (v.clip.frames - v.pos)).mpr hs
  show ((v.feed (v.need (v.serve n))).ready.drop (v.serve n)).frames + v.step.outputs
      (v.feed (v.need (v.serve n))).state.phase
      (v.clip.frames - (v.feed (v.need (v.serve n))).pos) = _
  have hp : v.clip.frames - (v.feed (v.need (v.serve n))).pos =
      v.clip.frames - v.pos - v.need (v.serve n) := by
    show v.clip.frames - (if v.looping then (v.pos + v.need (v.serve n)) % v.clip.frames
      else v.pos + v.need (v.serve n)) = _
    rcases hl with hl | hl
    · simp [hl]; omega
    · omega
  rw [Pcm.frames_drop, hp, hf.2]
  rw [hf.1] at hr ⊢
  unfold left
  have := v.step.outputs_add v.state.phase (v.need (v.serve n))
    (v.clip.frames - v.pos - v.need (v.serve n))
  rw [Nat.add_sub_cancel' hn] at this
  omega

/-- A voice that is not endless plays once or has an empty clip. -/
theorem of_not_endless {v : Voice s} (h : v.endless = false) :
    v.looping = false ∨ v.clip.frames = 0 := by
  unfold endless at h
  cases hl : v.looping
  · exact .inl rfl
  · right; simp [hl] at h; exact h

/-- What a voice sounds in, asked for in two parts. -/
theorem serve_add {v : Voice s} (h : v.state.phase < v.step.den) (a b : Nat) :
    v.serve (a + b) = v.serve a + (v.advance a).2.serve b := by
  cases he : v.endless
  · have hl := left_advance h he (of_not_endless he) a
    have he' : (v.advance a).2.endless = false := he
    unfold serve at hl ⊢
    simp only [he, he', Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [hl]
    omega
  · have he' : (v.advance a).2.endless = true := he
    unfold serve
    simp only [he, he', ↓reduceIte]

/-- M-3: a voice asked for `a` and then for `b` frames gives the bytes, and ends in the state,
of the voice asked for `a + b` frames. -/
theorem advance_add {v : Voice s} (h : v.state.phase < v.step.den) (a b : Nat)
    (hs : ((v.advance a).2.advance b).1.spec = (v.advance a).1.spec) :
    v.advance (a + b) =
      ((v.advance a).1.append ((v.advance a).2.advance b).1 hs, ((v.advance a).2.advance b).2) := by
  have e1 := serve_add h a b
  have hm := le_ready h (v.serve a)
  have hw : v.feed (v.need (v.serve (a + b))) =
      (v.feed (v.need (v.serve a))).feed ((v.advance a).2.need ((v.advance a).2.serve b)) := by
    rw [e1, need_add h, feed_add h]
    rfl
  have hc : (v.advance a).2.feed ((v.advance a).2.need ((v.advance a).2.serve b)) =
      (v.feed (v.need (v.serve (a + b)))).cut (v.serve a) := by
    rw [hw]; exact feed_cut hm _
  apply Prod.ext
  · show (v.feed (v.need (v.serve (a + b)))).ready.take (v.serve (a + b)) = _
    have ht : (v.feed (v.need (v.serve (a + b)))).ready.take (v.serve a) = (v.advance a).1 := by
      rw [hw]; exact Pcm.take_append_of_le _ _ hm (spec_chunk _ _)
    have hd : ((v.feed (v.need (v.serve (a + b)))).ready.drop (v.serve a)).take
        ((v.advance a).2.serve b) = ((v.advance a).2.advance b).1 :=
      congrArg (fun w : Voice s => w.ready.take ((v.advance a).2.serve b)) hc.symm
    refine Pcm.ext_samples ?_ ?_
    · exact (v.feed (v.need (v.serve (a + b)))).ready_spec.trans (spec_advance v a).symm
    · rw [Pcm.samples_append, ← ht, ← hd, e1, Pcm.samples_take_add]
  · show (v.feed (v.need (v.serve (a + b)))).cut (v.serve (a + b)) =
      ((v.advance a).2.feed ((v.advance a).2.need ((v.advance a).2.serve b))).cut
        ((v.advance a).2.serve b)
    rw [hc, cut_cut, e1]

/-- A voice stays good. -/
theorem Good.advance {lim : Limits} {v : Voice s} (g : v.Good lim) (n : Nat) :
    (v.advance n).2.Good lim where
  valid := g.valid
  size_le := g.size_le
  gain_le := g.gain_le
  step_ok := g.step_ok
  phase_lt := phase_advance g.phase_lt n
  ready_lt := by
    show ((v.feed (v.need (v.serve n))).ready.drop (v.serve n)).frames < maxStep
    rw [Pcm.frames_drop, (frames_feed g.phase_lt _).1]
    have h1 := outputs_inputsFor_lt g.step_ok g.phase_lt (v.serve n - v.ready.frames)
    have h2 := g.ready_lt
    have h3 : v.serve n - v.ready.frames = 0 → v.step.outputs v.state.phase
        (v.step.inputsFor v.state.phase (v.serve n - v.ready.frames)) = 0 := fun h0 => by
      rw [h0, Nat.le_zero.mp ((v.step.inputsFor_le_iff _ 0 0).mpr (Nat.zero_le _)),
        v.step.outputs_zero g.phase_lt]
    unfold need
    generalize v.step.outputs v.state.phase
      (v.step.inputsFor v.state.phase (v.serve n - v.ready.frames)) = o at *
    omega

/-- The bound on the work of a voice: `n` frames read at most `64 · n` input frames. -/
theorem reads_le {lim : Limits} {v : Voice s} (g : v.Good lim) (n : Nat) :
    v.reads n ≤ maxStep * n := by
  refine Nat.le_trans (inputsFor_le g.step_ok _ _) (Nat.mul_le_mul_left _ ?_)
  unfold serve
  split <;> omega

/-- An ended voice sounds in no frame. -/
theorem serve_of_ended {v : Voice s} (h : v.ended = true) (n : Nat) : v.serve n = 0 := by
  unfold ended serve at *
  cases he : v.endless <;> simp [he] at h ⊢
  omega

/-- An ended voice stays ended. -/
theorem ended_advance {v : Voice s} (hp : v.state.phase < v.step.den) (h : v.ended = true)
    (n : Nat) : (v.advance n).2.ended = true := by
  have h1 := serve_add hp n 1
  rw [serve_of_ended h, serve_of_ended h] at h1
  unfold ended
  simp; omega

/-- A voice that sounded in fewer frames than asked has ended. -/
theorem ended_of_serve_lt {v : Voice s} (hp : v.state.phase < v.step.den) {n : Nat}
    (h : v.serve n < n) : (v.advance n).2.ended = true := by
  have h1 := serve_add hp n 1
  unfold ended
  have : v.serve (n + 1) = v.serve n := by
    unfold serve at h ⊢
    cases he : v.endless <;> simp [he] at h ⊢
    omega
  simp; omega

/-- The sample of a longer request, from either part. -/
theorem sample_advance_add {v : Voice s} (h : v.state.phase < v.step.den) (a b f c : Nat) :
    (v.advance (a + b)).1.sample f c =
      if f < a then (v.advance a).1.sample f c
      else ((v.advance a).2.advance b).1.sample (f - a) c := by
  rw [advance_add h a b ((spec_advance _ _).trans (spec_advance _ _).symm), Pcm.sample_append,
    frames_advance h]
  have hle : v.serve a ≤ a := by unfold serve; split <;> omega
  by_cases hf : f < a
  · simp only [hf, ↓reduceIte]
    split
    · rfl
    · next hn =>
      have hend := ended_of_serve_lt h (n := a) (by omega)
      have h0 : ((v.advance a).2.advance b).1.frames = 0 := by
        rw [frames_advance (phase_advance h a), serve_of_ended hend]
      have h1 := frames_advance h a
      rw [Pcm.sample_of_frame_ge (p := ((v.advance a).2.advance b).1) c (by omega),
        Pcm.sample_of_frame_ge (p := (v.advance a).1) c (by omega)]
  · have hn : ¬ f < v.serve a := by omega
    simp only [hf, hn, ↓reduceIte]
    by_cases he : v.serve a = a
    · rw [he]
    · have hend := ended_of_serve_lt h (n := a) (by omega)
      have h0 : ((v.advance a).2.advance b).1.frames = 0 := by
        rw [frames_advance (phase_advance h a), serve_of_ended hend]
      rw [Pcm.sample_of_frame_ge c (by omega), Pcm.sample_of_frame_ge c (by omega)]

/-! ### A voice from its start -/

/-- With at least the needed input, the first frames are the same. -/
theorem advance_eq_take {v : Voice s} (h : v.state.phase < v.step.den) {n k : Nat}
    (hk : v.need (v.serve n) ≤ k) : (v.advance n).1 = (v.feed k).ready.take (v.serve n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [feed_add h]
  exact (Pcm.take_append_of_le _ _ (le_ready h _) (spec_chunk _ _)).symm

/-- A voice at its start. -/
def Fresh (v : Voice s) : Prop :=
  v.pos = 0 ∧ v.state = {} ∧ v.ready = Pcm.empty (workSpec s)

/-- From the start, `k` input frames give the first `k` frames of the repeated clip,
converted and resampled as one buffer. -/
theorem ready_feed_of_fresh {v : Voice s} (h : v.Fresh) (k : Nat) :
    (v.feed k).ready =
      (((v.clip.cycle 0 k).convert s.channels .s16le).resampleChunk v.step s.rate {}).2 := by
  refine Pcm.ext_samples v.ready_spec ?_
  show (v.ready.append (v.chunk k).2 (v.spec_chunk k)).samples = _
  rw [Pcm.samples_append]
  unfold chunk
  rw [h.1, h.2.1, h.2.2, Pcm.samples_empty, List.nil_append]

/-- A fresh voice has a valid state. -/
theorem Fresh.phase_lt {v : Voice s} (h : v.Fresh) : v.state.phase < v.step.den := by
  rw [h.2.1]; exact v.step.den_pos

/-- The outputs of a fresh voice that plays once. -/
theorem Fresh.left {v : Voice s} (h : v.Fresh) :
    v.left = v.step.outputs 0 v.clip.frames := by
  unfold Voice.left
  rw [h.1, h.2.1, h.2.2]
  simp

/-- M-3: a voice that plays once gives the whole clip, converted and resampled, frame by
frame. -/
theorem advance_once {v : Voice s} (h : v.Fresh) (hl : v.looping = false) (n : Nat) :
    (v.advance n).1 =
      ((v.clip.convert s.channels .s16le).resampleChunk v.step s.rate {}).2.take n := by
  have hs : v.serve n = min n v.left := by unfold serve endless; simp [hl]
  have hk : v.need (v.serve n) ≤ v.clip.frames := by
    rw [need_le_iff, hs, h.2.1, h.2.2, h.left]; simp; omega
  rw [advance_eq_take h.phase_lt hk, ready_feed_of_fresh h, Pcm.cycle_self]
  have hf := (Pcm.frames_resampleChunk v.step s.rate (s := {}) v.step.den_pos
    (v.clip.convert s.channels .s16le)).1
  rw [Pcm.frames_convert] at hf
  have hf : _ = v.left := hf.trans h.left.symm
  rw [hs]
  generalize ((v.clip.convert s.channels .s16le).resampleChunk v.step s.rate {}).2 = q at *
  refine Pcm.ext_sample rfl (by simp only [Pcm.frames_take]; omega) fun f c hf' _ => ?_
  rw [Pcm.frames_take] at hf'
  rw [Gain.sample_take _ (by omega), Gain.sample_take _ (by omega)]

/-- M-3: a looping voice gives the repeated clip, converted and resampled as one buffer. -/
theorem advance_loop {v : Voice s} (h : v.Fresh) (hl : v.looping = true)
    (hc : 0 < v.clip.frames) {n k : Nat} (hk : n ≤ v.step.outputs 0 k) :
    (v.advance n).1 =
      (((v.clip.cycle 0 k).convert s.channels .s16le).resampleChunk v.step s.rate {}).2.take n := by
  have hs : v.serve n = n := by unfold serve endless; simp [hl, hc]
  have hk' : v.need (v.serve n) ≤ k := by
    rw [need_le_iff, hs, h.2.1, h.2.2]; simpa using hk
  rw [advance_eq_take h.phase_lt hk', ready_feed_of_fresh h, hs]

end Voice

/-! ## The pool -/

/-- The handle of a voice, given by `Voices.play`. It belongs to the pool that gave it, and
that pool never gives it again. -/
structure VoiceId where
  /-- The number of the voice. -/
  id : Nat
  deriving DecidableEq, Repr

/-- How a clip is played. -/
structure PlayConfig where
  /-- The gain in units of 1/65536; 65536 is unity. At most `maxVoiceGain`. -/
  gain : Nat := unityGain
  /-- How fast the clip is read: 2/1 is twice as fast and an octave higher. -/
  speed : Ratio := ⟨1, 1, by decide, by decide⟩
  /-- Start again at the end of the clip, without a gap, until stopped? -/
  looping : Bool := false
  deriving DecidableEq, Repr

/-- A pool of voices that gives sound of the format `s`. Its bounds are part of the type. -/
@[ext] structure Voices (lim : Limits) (s : Spec) where
  /-- The voices, oldest first. -/
  list : List (Voice s)
  /-- The number of the next voice. -/
  next : Nat
  /-- The format is in scope. -/
  spec_ok : s.Valid lim
  /-- Every voice is within its bounds. -/
  good : ∀ v ∈ list, v.Good lim
  /-- The number of voices is within the limit. -/
  length_le : list.length ≤ lim.audioVoices
  /-- The numbers go up, so no two voices have the same. -/
  sorted : list.Pairwise fun v w => v.id < w.id
  /-- Every number was given out before. -/
  id_lt : ∀ v ∈ list, v.id < next

/-- The refusal of a gain above `maxVoiceGain`. -/
def gainTooLarge (gain : Nat) : Error :=
  .invalidArgument s!"voice gain {gain} is above {maxVoiceGain}"

/-- The refusal of a ratio outside `StepInRange`. -/
def stepOutOfRange (r : Ratio) : Error :=
  .invalidArgument s!"voice ratio {r.num}/{r.den} (output frames per input frame) is outside \
    1/{maxStep} to {maxStep}, or a part is above {maxStepPart}"

/-- The exact ratio, output frames over input frames, of a clip with the rate `own` played at
`speed` in a pool with the rate `rate`: `(rate / own) / speed` in lowest terms. Refused
outside `StepInRange`. -/
def voiceStep (rate own : Nat) (speed : Ratio) : Result Ratio :=
  match Ratio.ofRates (rate * speed.den) (own * speed.num) with
  | .error e => .error e
  | .ok r => if StepInRange r then .ok r else .error (stepOutOfRange r)

/-- What an accepted ratio is. -/
theorem voiceStep_ok {rate own : Nat} {speed r : Ratio} (hr : 0 < rate) (ho : 0 < own)
    (h : voiceStep rate own speed = .ok r) :
    StepInRange r ∧ Ratio.ofRates (rate * speed.den) (own * speed.num) = .ok r ∧
      r.num * (own * speed.num) = rate * speed.den * r.den ∧ Nat.gcd r.num r.den = 1 := by
  obtain ⟨r', h', hg, e1, e2⟩ := Ratio.ofRates_of_pos (Nat.mul_pos hr speed.den_pos)
    (Nat.mul_pos ho speed.num_pos)
  unfold voiceStep at h
  rw [h'] at h
  simp only at h
  split at h
  · next hs =>
    have e := Except.ok.inj h
    subst e
    refine ⟨hs, h', ?_, hg⟩
    generalize Nat.gcd (rate * speed.den) (own * speed.num) = g at e1 e2
    rw [e1, e2, Nat.mul_left_comm, Nat.mul_assoc]
  · cases h

namespace Voices

variable {lim : Limits} {s : Spec}

/-- An empty pool that gives sound of the format `s`; a format out of scope is refused as in
`Spec.check`. -/
def create (lim : Limits) (s : Spec) : Result (Voices lim s) :=
  if h : s.Valid lim then
    .ok ⟨[], 0, h, by simp, Nat.zero_le _, .nil, by simp⟩
  else
    match Spec.check lim s with
    | .error e => .error e
    | .ok _ => .error (Spec.rateTooLow s.rate)

/-- The number of voices in the pool. -/
def count (p : Voices lim s) : Nat := p.list.length

/-- Is the voice still in the pool? A voice leaves when it is stopped, or at the end of the
`render` that gave its last frame. -/
def isPlaying (p : Voices lim s) (h : VoiceId) : Bool := p.list.any fun v => v.id == h.id

/-- The voice that was started first among those in the pool. -/
def oldest (p : Voices lim s) : Option VoiceId := p.list.head?.map fun v => ⟨v.id⟩

/-- Keep the voices that satisfy `f`. -/
def keep (p : Voices lim s) (f : Voice s → Bool) : Voices lim s where
  list := p.list.filter f
  next := p.next
  spec_ok := p.spec_ok
  good := fun v hv => p.good v (List.mem_filter.mp hv).1
  length_le := Nat.le_trans (List.length_filter_le _ _) p.length_le
  sorted := p.sorted.filter _
  id_lt := fun v hv => p.id_lt v (List.mem_filter.mp hv).1

/-- Change every voice, leaving its number and its bounds as they are. -/
def change (p : Voices lim s) (f : Voice s → Voice s) (hid : ∀ v, (f v).id = v.id)
    (hg : ∀ v, v.Good lim → (f v).Good lim) : Voices lim s where
  list := p.list.map f
  next := p.next
  spec_ok := p.spec_ok
  good := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact hg w (p.good w hw)
  length_le := by rw [List.length_map]; exact p.length_le
  sorted := List.pairwise_map.mpr (p.sorted.imp fun h => by rw [hid, hid]; exact h)
  id_lt := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [hid]; exact p.id_lt w hw

/-! ### Playing and changing -/

/-- The voice that `play` adds. -/
def newVoice (p : Voices lim s) (c : Clip lim) (cfg : PlayConfig) (step : Ratio) : Voice s :=
  { id := p.next, clip := c.pcm, gain := cfg.gain, step, looping := cfg.looping }

/-- Start a clip and return the handle of its voice. The voice sounds from the next rendered
frame on. Refused, with the pool unchanged: a voice more than `lim.audioVoices`
(`Error.limitExceeded .audioVoices`; no voice is stolen), a gain above `maxVoiceGain`, and a
ratio outside `StepInRange`. -/
def play (p : Voices lim s) (c : Clip lim) (cfg : PlayConfig := {}) :
    Result (VoiceId × Voices lim s) :=
  if hn : p.list.length + 1 ≤ lim.audioVoices then
    if hg : cfg.gain ≤ maxVoiceGain then
      match hs : voiceStep s.rate c.pcm.spec.rate cfg.speed with
      | .error e => .error e
      | .ok step =>
        .ok (⟨p.next⟩, {
          list := p.list ++ [p.newVoice c cfg step]
          next := p.next + 1
          spec_ok := p.spec_ok
          good := fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact p.good v hv
            · rw [List.mem_singleton.mp hv]
              exact ⟨c.valid, c.size_le, hg,
                (voiceStep_ok p.spec_ok.rate_pos c.valid.rate_pos hs).1, step.den_pos,
                by show (Pcm.empty _).frames < maxStep; rw [Pcm.frames_empty]; decide⟩
          length_le := by rw [List.length_append]; exact hn
          sorted := List.pairwise_append.mpr ⟨p.sorted, List.pairwise_singleton _ _,
            fun v hv w hw => by rw [List.mem_singleton.mp hw]; exact p.id_lt v hv⟩
          id_lt := fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact Nat.lt_succ_of_lt (p.id_lt v hv)
            · rw [List.mem_singleton.mp hv]; exact Nat.lt_succ_self _ })
    else .error (gainTooLarge cfg.gain)
  else .error (.limitExceeded .audioVoices (p.list.length + 1) lim.audioVoices)

/-- Take a voice out of the pool: it is silent from the next rendered frame on. A handle that
is not in the pool changes nothing. -/
def stop (p : Voices lim s) (h : VoiceId) : Voices lim s := p.keep fun v => v.id != h.id

/-- Take every voice out of the pool. -/
def stopAll (p : Voices lim s) : Voices lim s := p.keep fun _ => false

/-- Set the gain of a voice, from the next rendered frame on. A gain above `maxVoiceGain` is
refused. A handle that is not in the pool changes nothing. -/
def setGain (p : Voices lim s) (h : VoiceId) (gain : Nat) : Result (Voices lim s) :=
  if hg : gain ≤ maxVoiceGain then
    .ok (p.change (fun v => if v.id == h.id then { v with gain } else v)
      (fun v => by split <;> rfl)
      (fun v g => by
        split
        · exact ⟨g.valid, g.size_le, hg, g.step_ok, g.phase_lt, g.ready_lt⟩
        · exact g))
  else .error (gainTooLarge gain)

/-- Set whether a voice starts again at the end of its clip. A voice that stops looping plays
the pass it has begun to its end; a pass has begun when its first frame was read, up to one
frame of the clip before it is heard in full. A handle that is not in the pool changes
nothing. -/
def setLooping (p : Voices lim s) (h : VoiceId) (looping : Bool) : Voices lim s :=
  p.change (fun v => if v.id == h.id then { v with looping } else v)
    (fun v => by split <;> rfl)
    (fun v g => by
      split
      · exact ⟨g.valid, g.size_le, g.gain_le, g.step_ok, g.phase_lt, g.ready_lt⟩
      · exact g)

/-! ### Rendering -/

/-- What the voices give for the mixer in the next `n` frames. -/
def inputs (vs : List (Voice s)) (n : Nat) : List MixVoice :=
  vs.map fun v => ⟨(v.advance n).1, v.gain⟩

/-- They have the format voices are mixed in. -/
theorem spec_inputs (vs : List (Voice s)) (n : Nat) :
    ∀ m ∈ inputs vs n, m.pcm.spec = workSpec s := by
  intro m hm
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
  exact v.spec_advance n

/-- The voices after `n` frames: those that have something left. -/
def remaining (vs : List (Voice s)) (n : Nat) : List (Voice s) :=
  (vs.map fun v => (v.advance n).2).filter fun v => !v.ended

/-- The next `n` frames of the pool and the pool after them, without the bound on `n`; the
reference that `render` runs. -/
def renderFrames (p : Voices lim s) (n : Nat) : Pcm × Voices lim s :=
  let ran := p.list.map fun v => v.advance n
  ((Pcm.mixFrames (workSpec s) n (ran.map fun r => ⟨r.1, r.2.gain⟩) (by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact v.spec_advance n)).convert s.channels s.format,
    { list := (ran.map fun r => r.2).filter fun v => !v.ended
      next := p.next
      spec_ok := p.spec_ok
      good := fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        exact (p.good w hw).advance n
      length_le := Nat.le_trans (List.length_filter_le _ _) (by
        rw [List.length_map, List.length_map]; exact p.length_le)
      sorted := by
        refine List.Pairwise.filter _ ?_
        rw [List.map_map]
        exact List.pairwise_map.mpr p.sorted
      id_lt := fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        exact p.id_lt w hw })

/-- The next `n` frames of the pool, exactly `n` in the format `s`, and the pool after them.
All voices are mixed once with their gains; where no voice sounds there is silence. More than
`lim.audioQueue` frames are refused, before any work. Each voice reads at most
`maxStep · n` frames of its clip (`Voice.reads_le`). -/
def render (p : Voices lim s) (n : Nat) : Result (Pcm × Voices lim s) :=
  match lim.check .audioQueue n with
  | .error e => .error e
  | .ok () => .ok (p.renderFrames n)

/-- `render` in closed form. -/
theorem render_eq (p : Voices lim s) (n : Nat) :
    p.render n = if n ≤ lim.audioQueue then .ok (p.renderFrames n)
      else .error (.limitExceeded .audioQueue n lim.audioQueue) := by
  unfold render
  by_cases h : n ≤ lim.audioQueue
  · rw [(lim.check_eq_ok_iff .audioQueue n).mpr h]
    simp only [h, ↓reduceIte]
  · have hc : lim.check .audioQueue n = .error (.limitExceeded .audioQueue n lim.audioQueue) := by
      have h' : ¬ n ≤ lim.get .audioQueue := h
      unfold Limits.check
      simp only [h', ↓reduceIte]
      rfl
    rw [hc]
    simp only [h, ↓reduceIte]

/-- `render` succeeds exactly within the limit. -/
theorem render_eq_ok_iff (p : Voices lim s) (n : Nat) (o : Pcm × Voices lim s) :
    p.render n = .ok o ↔ n ≤ lim.audioQueue ∧ o = p.renderFrames n := by
  rw [render_eq]
  by_cases h : n ≤ lim.audioQueue
  · simp only [h, ↓reduceIte, Except.ok.injEq, true_and, eq_comm]
  · simp [h]

/-- The voices after a render. -/
theorem list_renderFrames (p : Voices lim s) (n : Nat) :
    (p.renderFrames n).2.list = remaining p.list n := by
  show ((p.list.map fun v => v.advance n).map fun r => r.2).filter _ = _
  rw [List.map_map]
  rfl

/-- Rendering gives out no handle. -/
theorem next_renderFrames (p : Voices lim s) (n : Nat) : (p.renderFrames n).2.next = p.next := rfl

/-- The output has the format of the pool. -/
theorem spec_renderFrames (p : Voices lim s) (n : Nat) : (p.renderFrames n).1.spec = s := rfl

/-- The output has exactly the frames asked for. -/
theorem frames_renderFrames (p : Voices lim s) (n : Nat) : (p.renderFrames n).1.frames = n :=
  (Pcm.frames_convert _ _ _).trans (Pcm.frames_mixFrames _ _ _ _)

/-- Each output sample is the mix of the voices there, stored once in the format of the
pool. -/
theorem sample_renderFrames (p : Voices lim s) {n f c : Nat} (hf : f < n)
    (hc : c < s.channels.count) :
    (p.renderFrames n).1.sample f c = s.format.quantize (mixLevel (inputs p.list n) f c) := by
  have e : ((p.list.map fun v => v.advance n).map fun r => (⟨r.1, r.2.gain⟩ : MixVoice)) =
      inputs p.list n := by rw [List.map_map]; rfl
  unfold renderFrames
  simp only [e]
  rw [Pcm.sample_convert _ (by rw [Pcm.frames_mixFrames]; exact hf) hc,
    Pcm.remix_same (ch := s.channels) rfl, Pcm.sample_mixFrames (s := workSpec s) _ hf hc]
  exact congrArg _ (SampleFormat.quantize_of_carries
    (SampleFormat.carries_s16le (mixLevel_inRange _ _ _)))

/-- The sound depends on the voices only. -/
theorem renderFrames_congr {p q : Voices lim s} (h : p.list = q.list) (n : Nat) :
    (p.renderFrames n).1 = (q.renderFrames n).1 ∧
      (p.renderFrames n).2.list = (q.renderFrames n).2.list := by
  constructor
  · refine Pcm.ext_sample ?_ ?_ ?_
    · rfl
    · rw [frames_renderFrames, frames_renderFrames]
    · intro f c hf hc
      rw [frames_renderFrames] at hf
      rw [sample_renderFrames p hf hc, sample_renderFrames q hf hc, h]
  · rw [list_renderFrames, list_renderFrames, h]

/-! ### Chunks -/

/-- Voices that have ended add nothing to a mix. -/
theorem mixLevel_not_ended {vs : List (Voice s)}
    (hv : ∀ v ∈ vs, v.state.phase < v.step.den) (n f c : Nat) :
    mixLevel (inputs (vs.filter fun v => !v.ended) n) f c = mixLevel (inputs vs n) f c := by
  unfold mixLevel
  rw [mixTotal_eq, mixTotal_eq]
  congr 2
  unfold inputs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ih := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    cases he : v.ended
    · simp only [List.filter_cons, he, Bool.not_false, ↓reduceIte, List.map_cons,
        List.sum_cons, ih]
    · have h0 : (v.advance n).1.sample f c = 0 := Pcm.sample_of_frame_ge c (by
        rw [Voice.frames_advance (hv v List.mem_cons_self), Voice.serve_of_ended he]; omega)
      simp only [List.filter_cons, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, h0, Int.zero_mul, Int.zero_add, ih]

/-- The mix of a longer request, from either part. -/
theorem mixLevel_add {vs : List (Voice s)} (hv : ∀ v ∈ vs, v.state.phase < v.step.den)
    (a b f c : Nat) :
    mixLevel (inputs vs (a + b)) f c =
      if f < a then mixLevel (inputs vs a) f c
      else mixLevel (inputs (remaining vs a) b) (f - a) c := by
  unfold remaining
  rw [mixLevel_not_ended (vs := vs.map fun v => (v.advance a).2) (by
    intro w hw
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hw
    exact Voice.phase_advance (hv v hm) a)]
  have hl : ∀ (F : Voice s → Int),
      (vs.map fun v => (v.advance (a + b)).1.sample f c * (v.gain : Int)) = vs.map F →
      mixLevel (inputs vs (a + b)) f c = Sample.clamp ((vs.map F).sum / 65536) := by
    intro F h
    unfold mixLevel inputs
    rw [mixTotal_eq, List.map_map, ← h]
    rfl
  by_cases hf : f < a
  · simp only [hf, ↓reduceIte]
    rw [hl (fun v => (v.advance a).1.sample f c * (v.gain : Int)) (List.map_congr_left
      fun v hm => by
        rw [Voice.sample_advance_add (hv v hm)]; simp only [hf, ↓reduceIte])]
    unfold mixLevel inputs
    rw [mixTotal_eq, List.map_map]
    rfl
  · simp only [hf, ↓reduceIte]
    rw [hl (fun v => ((v.advance a).2.advance b).1.sample (f - a) c * (v.gain : Int))
      (List.map_congr_left fun v hm => by
        rw [Voice.sample_advance_add (hv v hm)]; simp only [hf, ↓reduceIte])]
    unfold mixLevel inputs
    rw [mixTotal_eq, List.map_map, List.map_map]
    rfl

/-- The voices left after `a` and then `b` frames are those left after `a + b`. -/
theorem remaining_add {vs : List (Voice s)} (hv : ∀ v ∈ vs, v.state.phase < v.step.den)
    (a b : Nat) : remaining (remaining vs a) b = remaining vs (a + b) := by
  unfold remaining
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ih := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    have hp := hv v List.mem_cons_self
    have e : (v.advance (a + b)).2 = ((v.advance a).2.advance b).2 := by
      rw [Voice.advance_add hp a b
        ((Voice.spec_advance _ _).trans (Voice.spec_advance _ _).symm)]
    cases he : (v.advance a).2.ended
    · simp only [List.map_cons, List.filter_cons, he, Bool.not_false, ↓reduceIte, ih, e]
    · have he2 := Voice.ended_advance (Voice.phase_advance hp a) he b
      simp only [List.map_cons, List.filter_cons, he, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ih, e, he2]

/-- The states of all voices belong to their ratios. -/
theorem phases (p : Voices lim s) : ∀ v ∈ p.list, v.state.phase < v.step.den :=
  fun v hv => (p.good v hv).phase_lt

/-- M-3, M-5: `a` frames and then `b` frames are the `a + b` frames, in the bytes and in the
pool that is left. -/
theorem renderFrames_add (p : Voices lim s) (a b : Nat)
    (h : ((p.renderFrames a).2.renderFrames b).1.spec = (p.renderFrames a).1.spec) :
    p.renderFrames (a + b) =
      ((p.renderFrames a).1.append ((p.renderFrames a).2.renderFrames b).1 h,
        ((p.renderFrames a).2.renderFrames b).2) := by
  have h1 : (p.renderFrames (a + b)).1 =
      (p.renderFrames a).1.append ((p.renderFrames a).2.renderFrames b).1 h := by
    refine Pcm.ext_sample ?_ ?_ ?_
    · rw [Pcm.spec_append, spec_renderFrames, spec_renderFrames]
    · simp only [Pcm.frames_append, frames_renderFrames]
    · intro f c hf hc
      rw [frames_renderFrames] at hf
      rw [spec_renderFrames] at hc
      rw [sample_renderFrames p hf hc, mixLevel_add p.phases, Pcm.sample_append,
        frames_renderFrames]
      by_cases ha : f < a
      · simp only [ha, ↓reduceIte]
        rw [sample_renderFrames p ha hc]
      · simp only [ha, ↓reduceIte]
        rw [sample_renderFrames _ (by omega) hc, list_renderFrames]
  have h2 : (p.renderFrames (a + b)).2 = ((p.renderFrames a).2.renderFrames b).2 := by
    refine Voices.ext ?_ ?_
    · rw [list_renderFrames, list_renderFrames, list_renderFrames, remaining_add p.phases]
    · rw [next_renderFrames, next_renderFrames, next_renderFrames]
  exact Prod.ext h1 h2

/-- M-2: a pool without voices gives silence and stays as it is. -/
theorem renderFrames_nil {p : Voices lim s} (h : p.list = []) (n : Nat) :
    p.renderFrames n = (Pcm.silence s n, p) := by
  apply Prod.ext
  · refine Pcm.ext_sample ?_ ?_ ?_
    · rfl
    · rw [frames_renderFrames, Pcm.frames_silence]
    · intro f c hf hc
      rw [frames_renderFrames] at hf
      rw [sample_renderFrames p hf hc, h, Pcm.sample_silence]
      show s.format.quantize (mixLevel [] f c) = 0
      rw [mixLevel_nil, SampleFormat.quantize_zero]
  · refine Voices.ext ?_ rfl
    rw [list_renderFrames, h]; rfl

/-! ### One voice alone -/

/-- What `play` does when it accepts. -/
theorem play_eq_ok {p q : Voices lim s} {c : Clip lim} {cfg : PlayConfig} {h : VoiceId}
    (hp : p.play c cfg = .ok (h, q)) :
    p.list.length + 1 ≤ lim.audioVoices ∧ cfg.gain ≤ maxVoiceGain ∧ h = ⟨p.next⟩ ∧
      q.next = p.next + 1 ∧ ∃ step, voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok step ∧
        q.list = p.list ++ [p.newVoice c cfg step] := by
  unfold play at hp
  split at hp
  · next hn =>
    split at hp
    · next hg =>
      split at hp
      · cases hp
      · next step hs =>
        have e := Except.ok.inj hp
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        subst e1 e2
        exact ⟨hn, hg, rfl, rfl, step, hs, rfl⟩
    · cases hp
  · cases hp

/-- `play` accepts exactly a place in the pool, a gain and a ratio within their bounds. -/
theorem play_isOk_iff (p : Voices lim s) (c : Clip lim) (cfg : PlayConfig) :
    (∃ o, p.play c cfg = .ok o) ↔
      p.list.length < lim.audioVoices ∧ cfg.gain ≤ maxVoiceGain ∧
        ∃ step, voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok step := by
  constructor
  · rintro ⟨⟨h, q⟩, hp⟩
    obtain ⟨h1, h2, _, _, step, h3, _⟩ := play_eq_ok hp
    exact ⟨h1, h2, step, h3⟩
  · rintro ⟨h1, h2, step, h3⟩
    unfold play
    have h1' : p.list.length + 1 ≤ lim.audioVoices := h1
    simp only [h1', h2, ↓reduceDIte]
    split
    · next e he => rw [he] at h3; cases h3
    · exact ⟨_, rfl⟩

/-- A full pool refuses, whatever is played. -/
theorem play_full {p : Voices lim s} (h : p.list.length = lim.audioVoices) (c : Clip lim)
    (cfg : PlayConfig) :
    p.play c cfg = .error (.limitExceeded .audioVoices (lim.audioVoices + 1) lim.audioVoices) := by
  have hn : ¬ lim.audioVoices + 1 ≤ lim.audioVoices := by omega
  unfold play
  simp only [h, hn, ↓reduceDIte]

/-- The voice that `play` adds is at its start. -/
theorem fresh_newVoice (p : Voices lim s) (c : Clip lim) (cfg : PlayConfig) (step : Ratio) :
    (p.newVoice c cfg step).Fresh := ⟨rfl, rfl, rfl⟩

/-- A voice that is alone in the pool at unity gain: the output is what the voice gives,
followed by silence, in the format of the pool. -/
theorem sample_renderFrames_single {p : Voices lim s} {v : Voice s} (h : p.list = [v])
    (hg : v.gain = 65536) {n f c : Nat} (hf : f < n) (hc : c < s.channels.count) :
    (p.renderFrames n).1.sample f c = s.format.quantize ((v.advance n).1.sample f c) := by
  rw [sample_renderFrames p hf hc, h]
  show s.format.quantize (mixLevel [⟨(v.advance n).1, v.gain⟩] f c) = _
  rw [mixLevel_singleton, hg]
  congr 1
  show Sample.clamp ((v.advance n).1.sample f c * 65536 / 65536) = _
  rw [Int.mul_ediv_cancel _ (by decide)]
  exact Sample.clamp_of_inRange (Pcm.sample_inRange _ _ _)

/-- A handle is playing exactly when a voice has its number. -/
theorem isPlaying_iff (p : Voices lim s) (h : VoiceId) :
    p.isPlaying h = true ↔ ∃ v ∈ p.list, v.id = h.id := by
  simp [isPlaying]

/-- A voice that plays once is in the pool as long as it has output left: a voice started now
is still there after `n` frames exactly when its clip gives more than `n`. -/
theorem isPlaying_renderFrames {p q : Voices lim s} {c : Clip lim} {cfg : PlayConfig}
    {h : VoiceId} (hp : p.play c cfg = .ok (h, q)) (hl : cfg.looping = false) {step : Ratio}
    (hs : voiceStep s.rate c.pcm.spec.rate cfg.speed = .ok step) (n : Nat) :
    (q.renderFrames n).2.isPlaying h = true ↔ n < step.outputs 0 c.pcm.frames := by
  obtain ⟨_, _, rfl, _, step', hs', hq⟩ := play_eq_ok hp
  have e : step' = step := Except.ok.inj (hs'.symm.trans hs)
  subst e
  have hf := p.fresh_newVoice c cfg step'
  have hend : (p.newVoice c cfg step').endless = false := by
    unfold Voice.endless newVoice; simp [hl]
  have hle := Voice.left_advance hf.phase_lt hend (.inl hl) n
  have hsv : (p.newVoice c cfg step').serve n = min n (p.newVoice c cfg step').left := by
    unfold Voice.serve; simp [hend]
  have hee : ((p.newVoice c cfg step').advance n).2.ended = false ↔
      n < step'.outputs 0 c.pcm.frames := by
    have hend' : ((p.newVoice c cfg step').advance n).2.endless = false := hend
    have hleft : (p.newVoice c cfg step').left = step'.outputs 0 c.pcm.frames := hf.left
    unfold Voice.ended
    rw [show ((p.newVoice c cfg step').advance n).2.serve 1 =
      min 1 ((p.newVoice c cfg step').advance n).2.left by unfold Voice.serve; simp [hend'],
      hle, hsv, hleft]
    simp; omega
  rw [isPlaying_iff, list_renderFrames, hq]
  unfold remaining
  constructor
  · rintro ⟨v, hv, hid⟩
    obtain ⟨hv, he⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hid : w.id = p.next := hid
    rcases List.mem_append.mp hw with hw | hw
    · have := p.id_lt w hw; omega
    · rw [List.mem_singleton.mp hw] at he
      exact hee.mp (by simpa using he)
  · intro hn
    refine ⟨((p.newVoice c cfg step').advance n).2, List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩, ?_⟩, rfl⟩
    simp [hee.mpr hn]

/-! ### Histories -/

/-- `Later p q`: the pool `q` comes from `p` by any number of operations. -/
inductive Later : Voices lim s → Voices lim s → Prop
  /-- Nothing happened. -/
  | refl (p : Voices lim s) : Later p p
  /-- A clip was started. -/
  | play {p q r : Voices lim s} {c : Clip lim} {cfg : PlayConfig} {h : VoiceId} :
      Later p q → q.play c cfg = .ok (h, r) → Later p r
  /-- A voice was stopped. -/
  | stop {p q : Voices lim s} (h : VoiceId) : Later p q → Later p (q.stop h)
  /-- All voices were stopped. -/
  | stopAll {p q : Voices lim s} : Later p q → Later p q.stopAll
  /-- A gain was set. -/
  | setGain {p q r : Voices lim s} {h : VoiceId} {g : Nat} :
      Later p q → q.setGain h g = .ok r → Later p r
  /-- Looping was set. -/
  | setLooping {p q : Voices lim s} (h : VoiceId) (b : Bool) :
      Later p q → Later p (q.setLooping h b)
  /-- Frames were rendered. -/
  | render {p q r : Voices lim s} {n : Nat} {out : Pcm} :
      Later p q → q.render n = .ok (out, r) → Later p r

/-- The voices of `q` with a number below `n` are voices of `p`, and `p.next ≤ q.next`. -/
def Follows (p q : Voices lim s) : Prop :=
  p.next ≤ q.next ∧ ∀ v ∈ q.list, v.id < p.next → ∃ w ∈ p.list, w.id = v.id

/-- One more change that adds no voice. -/
theorem Follows.trans_sub {p q r : Voices lim s} (h : Follows p q) (hn : r.next = q.next)
    (hr : ∀ v ∈ r.list, ∃ w ∈ q.list, w.id = v.id) : Follows p r :=
  ⟨hn ▸ h.1, fun v hv hlt => by
    obtain ⟨w, hw, e⟩ := hr v hv
    obtain ⟨u, hu, e'⟩ := h.2 w hw (e ▸ hlt)
    exact ⟨u, hu, e'.trans e⟩⟩

/-- No operation brings back a voice, and the counter never goes down. -/
theorem Later.follows {p q : Voices lim s} (h : Later p q) : Follows p q := by
  have hch : ∀ (q : Voices lim s) (f : Voice s → Voice s) (hid : ∀ v, (f v).id = v.id)
      (hg : ∀ v, v.Good lim → (f v).Good lim), ∀ v ∈ (q.change f hid hg).list,
        ∃ w ∈ q.list, w.id = v.id := by
    intro q f hid hg v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨w, hw, (hid w).symm⟩
  have hk : ∀ (q : Voices lim s) (f : Voice s → Bool), ∀ v ∈ (q.keep f).list,
      ∃ w ∈ q.list, w.id = v.id := fun q f v hv => ⟨v, (List.mem_filter.mp hv).1, rfl⟩
  induction h with
  | refl => exact ⟨Nat.le_refl _, fun v hv _ => ⟨v, hv, rfl⟩⟩
  | play _ hp ih =>
    obtain ⟨_, _, _, hn, step, _, hl⟩ := play_eq_ok hp
    refine ⟨by rw [hn]; exact Nat.le_succ_of_le ih.1, fun v hv hlt => ?_⟩
    rw [hl] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ih.2 v hv hlt
    · rw [List.mem_singleton.mp hv] at hlt
      exact absurd (Nat.lt_of_lt_of_le hlt ih.1) (Nat.lt_irrefl _)
  | stop h _ ih => exact ih.trans_sub rfl (hk _ _)
  | stopAll _ ih => exact ih.trans_sub rfl (hk _ _)
  | setGain _ hs ih =>
    unfold Voices.setGain at hs
    split at hs
    · rw [← Except.ok.inj hs]; exact ih.trans_sub rfl (hch _ _ _ _)
    · cases hs
  | setLooping h b _ ih => exact ih.trans_sub rfl (hch _ _ _ _)
  | @render q r n out _ hr ih =>
    have e := congrArg Prod.snd ((render_eq_ok_iff _ _ _).mp hr).2
    have e : r = (q.renderFrames n).2 := e
    subst e
    refine ih.trans_sub rfl fun v hv => ?_
    rw [list_renderFrames] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    exact ⟨w, hw, rfl⟩

/-- Stopping the voice that was just started leaves the voices from before. -/
theorem list_stop_play {p q : Voices lim s} {c : Clip lim} {cfg : PlayConfig} {h : VoiceId}
    (hp : p.play c cfg = .ok (h, q)) : (q.stop h).list = p.list := by
  obtain ⟨_, _, rfl, _, step, _, hl⟩ := play_eq_ok hp
  show q.list.filter _ = _
  rw [hl, List.filter_append]
  have h1 : p.list.filter (fun v => v.id != p.next) = p.list :=
    List.filter_eq_self.mpr fun v hv => by
      have := p.id_lt v hv
      simp; omega
  have h2 : [p.newVoice c cfg step].filter (fun v => v.id != p.next) = [] := by
    simp [newVoice]
  rw [h1, h2, List.append_nil]

end Voices

end LeanGtk.Audio
