import LeanGtk.Audio.Pcm

/-!
# Gain and fades (Plan.md §3.5, §4.15 M-2, §5.10)

**Gain.** A gain is a `Nat` in units of 1/65536: `unityGain = 65536` leaves the sound as it
is, 0 is silence, and more than unity is allowed. `applyGain g x` is `⌊x · g / 65536⌋`,
saturated once to `[−32768, 32767]`. There is one rounding rule, the floor division (towards
−∞) that all of `Audio/` uses. A gain of at most unity never needs the saturation
(`applyGain_of_le_unity`): the result lies between 0 and the sample.

`Pcm.gain g p` applies the gain to every sample and encodes the result in the buffer's own
format, so a `u8` result also loses its low byte, again downwards. Unity is the identity on
the bytes (`Pcm.gain_unity`) and 0 gives the bytes of silence (`Pcm.gain_zero`), in both
formats.

**Fades.** `Fade` goes from the gain `start` to the gain `target` over `frames` frames.
`start` is the gain in force before the fade, so frame 0 already takes the first step: frame
`i` has gone `i + 1` of the `n` steps, and its gain is the exact line rounded towards `start`
(`Fade.gainAt`). The consequences are proved below:

* the gain is monotone in the direction of the change and stays between its two ends;
* it is `target` at frame `n − 1`, the last one, at every later frame, and, when the ends
  differ, at no earlier frame;
* with `n = 1` the only frame has the target gain; with `n = 0` the change is immediate and
  every frame has the target gain.

`Pcm.fade φ pos p` applies the fade to a chunk whose first frame is frame `pos` of the fade.
Every channel of a frame gets the same gain. A stream carries the position: fading chunk
after chunk gives the bytes of fading the whole (`Pcm.fade_append`).

Both operations are folds over the samples (`Pcm.ofFn`) and do constant work for each
sample. A fast in-place version comes later beside this reference (Plan.md §3.6).
-/

namespace LeanGtk.Audio

/-! ## Gain on one sample -/

/-- The gain that changes nothing: 65536, in units of 1/65536. -/
def unityGain : Nat := 65536

/-- Apply a gain in units of 1/65536: `⌊x · g / 65536⌋`, saturated to
`[−32768, 32767]`. -/
def applyGain (g : Nat) (x : Int) : Int := Sample.clamp (x * (g : Int) / 65536)

/-- The result of a gain is always a sample: a gain never wraps. -/
theorem applyGain_inRange (g : Nat) (x : Int) : Sample.InRange (applyGain g x) :=
  Sample.clamp_inRange _

/-- Unity gain is the identity on samples. -/
theorem applyGain_unity {x : Int} (h : Sample.InRange x) : applyGain unityGain x = x := by
  have e : x * ((unityGain : Nat) : Int) / 65536 = x := by unfold unityGain; omega
  unfold applyGain
  rw [e, Sample.clamp_of_inRange h]

/-- Gain 0 gives 0. -/
@[simp] theorem applyGain_zero (x : Int) : applyGain 0 x = 0 := by
  simp [applyGain, Sample.clamp_of_inRange Sample.inRange_zero]

/-- Silence stays silence under every gain. -/
@[simp] theorem applyGain_silence (g : Nat) : applyGain g 0 = 0 := by
  simp [applyGain, Sample.clamp_of_inRange Sample.inRange_zero]

/-- With a gain of at most unity the scaled value lies between 0 and the sample. -/
theorem scaled_between {g : Nat} (hg : g ≤ unityGain) (x : Int) :
    min 0 x ≤ x * (g : Int) / 65536 ∧ x * (g : Int) / 65536 ≤ max 0 x := by
  have hg' : (g : Int) ≤ 65536 := by unfold unityGain at hg; omega
  have h0 : (0 : Int) ≤ g := Int.natCast_nonneg g
  rcases Int.le_total 0 x with hx | hx
  · have h1 := Int.mul_le_mul_of_nonneg_left hg' hx
    have h2 := Int.mul_nonneg hx h0
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_left hx hg'
    have h2 := Int.mul_nonpos_of_nonpos_of_nonneg hx h0
    omega

/-- A gain of at most unity needs no saturation: the result is the floor itself. -/
theorem applyGain_of_le_unity {g : Nat} (hg : g ≤ unityGain) {x : Int}
    (h : Sample.InRange x) : applyGain g x = x * (g : Int) / 65536 := by
  have hb := scaled_between hg x
  apply Sample.clamp_of_inRange
  unfold Sample.InRange at *
  omega

/-- A louder sample stays louder: gain is monotone in the sample. -/
theorem applyGain_mono_sample (g : Nat) {x y : Int} (h : x ≤ y) :
    applyGain g x ≤ applyGain g y := by
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg g)
  unfold applyGain Sample.clamp
  omega

/-- More gain moves a sample away from 0, or leaves it: up when it is at least 0. -/
theorem applyGain_mono_gain {g k : Nat} (h : g ≤ k) {x : Int} (hx : 0 ≤ x) :
    applyGain g x ≤ applyGain k x := by
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) hx
  unfold applyGain Sample.clamp
  omega

/-- More gain moves a sample away from 0, or leaves it: down when it is at most 0. -/
theorem applyGain_anti_gain {g k : Nat} (h : g ≤ k) {x : Int} (hx : x ≤ 0) :
    applyGain k x ≤ applyGain g x := by
  have h1 := Int.mul_le_mul_of_nonpos_left hx (Int.ofNat_le.mpr h)
  unfold applyGain Sample.clamp
  omega

/-! ## Reading the samples of a slice

Facts about `Pcm.take` and `Pcm.drop` that the chunk laws of fades and mixes need. -/

namespace Gain

/-- Frame `f` of the buffer without its first `n` frames is frame `n + f` of the buffer. -/
theorem sample_drop (p : Pcm) (n f c : Nat) : (p.drop n).sample f c = p.sample (n + f) c := by
  by_cases hc : c < p.spec.channels.count
  · rw [Pcm.sample_eq_getD _ _ (by exact hc), Pcm.sample_eq_getD _ _ hc, Pcm.samples_drop,
      Pcm.spec_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_mul, Nat.add_assoc]
  · rw [Pcm.sample_of_channel_ge _ (by exact Nat.le_of_not_lt hc),
      Pcm.sample_of_channel_ge _ (Nat.le_of_not_lt hc)]

/-- The first `n` frames of a buffer are its frames. -/
theorem sample_take (p : Pcm) {n f : Nat} (hf : f < n) (c : Nat) :
    (p.take n).sample f c = p.sample f c := by
  by_cases hc : c < p.spec.channels.count
  · have hk : f * p.spec.channels.count + c < n * p.spec.channels.count :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hf)
    rw [Pcm.sample_eq_getD _ _ (by exact hc), Pcm.sample_eq_getD _ _ hc, Pcm.samples_take,
      Pcm.spec_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk]
  · rw [Pcm.sample_of_channel_ge _ (by exact Nat.le_of_not_lt hc),
      Pcm.sample_of_channel_ge _ (Nat.le_of_not_lt hc)]

end Gain

/-! ## Gain on a buffer -/

namespace Pcm

/-- Apply the gain `g`, in units of 1/65536, to every sample, and encode the results in the
same format (`sample_gain`). -/
def gain (g : Nat) (p : Pcm) : Pcm := p.map (applyGain g)

/-- Gain keeps the format. -/
@[simp] theorem spec_gain (g : Nat) (p : Pcm) : (p.gain g).spec = p.spec := rfl

/-- Gain keeps the frame count. -/
@[simp] theorem frames_gain (g : Nat) (p : Pcm) : (p.gain g).frames = p.frames :=
  frames_map _ _

/-- The samples after a gain. -/
theorem samples_gain (g : Nat) (p : Pcm) :
    (p.gain g).samples = p.samples.map fun x => p.spec.format.quantize (applyGain g x) :=
  samples_map _ _

/-- Each sample after a gain is the scaled sample, stored in the buffer's format; a frame or
a channel that is not there still reads as 0. -/
theorem sample_gain (g : Nat) (p : Pcm) (f c : Nat) :
    (p.gain g).sample f c = p.spec.format.quantize (applyGain g (p.sample f c)) := by
  by_cases hf : f < p.frames
  · by_cases hc : c < p.spec.channels.count
    · exact sample_map _ _ hf hc
    · rw [sample_of_channel_ge _ (by exact Nat.le_of_not_lt hc),
        sample_of_channel_ge _ (Nat.le_of_not_lt hc)]
      simp
  · rw [sample_of_frame_ge _ (by rw [frames_gain]; exact Nat.le_of_not_lt hf),
      sample_of_frame_ge _ (Nat.le_of_not_lt hf)]
    simp

/-- M-2: unity gain is the identity on every buffer, bit for bit. -/
@[simp] theorem gain_unity (p : Pcm) : p.gain unityGain = p :=
  map_eq_self fun x hx => applyGain_unity (p.inRange_of_mem_samples x hx)

/-- M-2: gain 0 is silence of the same length, bit for bit. -/
@[simp] theorem gain_zero (p : Pcm) : p.gain 0 = silence p.spec p.frames :=
  ext_sample rfl (by simp) (fun f c _ _ => by rw [sample_gain, sample_silence]; simp)

/-- Silence stays silence under every gain. -/
@[simp] theorem gain_silence (g : Nat) (s : Spec) (n : Nat) :
    (silence s n).gain g = silence s n :=
  ext_sample rfl (by simp) (fun f c _ _ => by rw [sample_gain, sample_silence]; simp)

/-- Gain distributes over appending: chunk by chunk is the whole. -/
theorem gain_append (g : Nat) (p q : Pcm) (h : q.spec = p.spec)
    (h' : (q.gain g).spec = (p.gain g).spec) :
    (p.append q h).gain g = (p.gain g).append (q.gain g) h' :=
  ext_samples rfl (by
    rw [samples_gain, samples_append, samples_append, samples_gain, samples_gain,
      List.map_append, spec_append, h])

/-- Gain commutes with taking the first frames. -/
theorem gain_take (g : Nat) (p : Pcm) (n : Nat) : (p.take n).gain g = (p.gain g).take n :=
  ext_samples rfl (by
    rw [samples_gain, samples_take, samples_take, samples_gain, List.map_take]; rfl)

/-- Gain commutes with dropping the first frames. -/
theorem gain_drop (g : Nat) (p : Pcm) (n : Nat) : (p.drop n).gain g = (p.gain g).drop n :=
  ext_samples rfl (by
    rw [samples_gain, samples_drop, samples_drop, samples_gain, List.map_drop]; rfl)

end Pcm

/-! ## Fades -/

/-- A change of gain spread over `frames` frames. `start` is the gain in force before the
first frame, `target` the gain of the last frame and of every later one, both in units of
1/65536. -/
structure Fade where
  /-- The gain before the first frame of the fade. -/
  start : Nat
  /-- The gain at the last frame of the fade and after it. -/
  target : Nat
  /-- The number of frames the fade takes; 0 is an immediate change. -/
  frames : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Fade

/-- The gain at frame `i` of the fade (the first frame is 0). At the last frame and after it,
the target. Before that, `i + 1` of the `frames` equal steps from `start`, rounded towards
`start`. -/
def gainAt (φ : Fade) (i : Nat) : Nat :=
  if φ.frames ≤ i + 1 then φ.target
  else if φ.start ≤ φ.target then φ.start + (φ.target - φ.start) * (i + 1) / φ.frames
  else φ.start - (φ.start - φ.target) * (i + 1) / φ.frames

/-- From the last frame on, the gain is the target. -/
theorem gainAt_of_le {φ : Fade} {i : Nat} (h : φ.frames ≤ i + 1) : φ.gainAt i = φ.target := by
  simp [gainAt, h]

/-- Before the last frame of a fade that does not go down. -/
theorem gainAt_up {φ : Fade} {i : Nat} (h : i + 1 < φ.frames) (hu : φ.start ≤ φ.target) :
    φ.gainAt i = φ.start + (φ.target - φ.start) * (i + 1) / φ.frames := by
  simp [gainAt, Nat.not_le.mpr h, hu]

/-- Before the last frame of a fade that does not go up. -/
theorem gainAt_down {φ : Fade} {i : Nat} (h : i + 1 < φ.frames) (hd : φ.target ≤ φ.start) :
    φ.gainAt i = φ.start - (φ.start - φ.target) * (i + 1) / φ.frames := by
  by_cases hu : φ.start ≤ φ.target
  · have e : φ.start = φ.target := Nat.le_antisymm hu hd
    simp [gainAt, Nat.not_le.mpr h, e]
  · simp [gainAt, Nat.not_le.mpr h, hu]

/-- Before the last step, a rounded share of a positive change is less than the change. -/
theorem share_lt {d k n : Nat} (hd : 0 < d) (hk : k < n) : d * k / n < d :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n d]; exact Nat.mul_lt_mul_of_pos_left hk hd)

/-- A share of a change is at most the change. -/
theorem share_le {d k n : Nat} (hk : k < n) : d * k / n ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact Nat.le_of_lt (share_lt hd hk)

/-- The share grows with the steps taken. -/
theorem share_mono (d n : Nat) {j k : Nat} (h : j ≤ k) : d * j / n ≤ d * k / n :=
  Nat.div_le_div_right (Nat.mul_le_mul_left d h)

/-- The gain always lies between the two ends of the fade. -/
theorem gainAt_between (φ : Fade) (i : Nat) :
    min φ.start φ.target ≤ φ.gainAt i ∧ φ.gainAt i ≤ max φ.start φ.target := by
  by_cases h : φ.frames ≤ i + 1
  · rw [gainAt_of_le h]; omega
  · have hk : i + 1 < φ.frames := Nat.lt_of_not_le h
    rcases Nat.le_total φ.start φ.target with hu | hd
    · have := share_le (d := φ.target - φ.start) hk
      rw [gainAt_up hk hu, Nat.min_eq_left hu, Nat.max_eq_right hu]
      generalize (φ.target - φ.start) * (i + 1) / φ.frames = q at *
      omega
    · have := share_le (d := φ.start - φ.target) hk
      rw [gainAt_down hk hd, Nat.min_eq_right hd, Nat.max_eq_left hd]
      generalize (φ.start - φ.target) * (i + 1) / φ.frames = q at *
      omega

/-- M-2: a fade to a gain at least as high never goes down. -/
theorem gainAt_mono {φ : Fade} (hu : φ.start ≤ φ.target) {i j : Nat} (h : i ≤ j) :
    φ.gainAt i ≤ φ.gainAt j := by
  by_cases hj : φ.frames ≤ j + 1
  · have := φ.gainAt_between i
    rw [gainAt_of_le hj]; omega
  · have hj' : j + 1 < φ.frames := Nat.lt_of_not_le hj
    have := share_mono (φ.target - φ.start) φ.frames (Nat.succ_le_succ h)
    rw [gainAt_up hj' hu, gainAt_up (by omega) hu]
    exact Nat.add_le_add_left this _

/-- M-2: a fade to a gain at most as high never goes up. -/
theorem gainAt_anti {φ : Fade} (hd : φ.target ≤ φ.start) {i j : Nat} (h : i ≤ j) :
    φ.gainAt j ≤ φ.gainAt i := by
  by_cases hj : φ.frames ≤ j + 1
  · have := φ.gainAt_between i
    rw [gainAt_of_le hj]; omega
  · have hj' : j + 1 < φ.frames := Nat.lt_of_not_le hj
    have := share_mono (φ.start - φ.target) φ.frames (Nat.succ_le_succ h)
    rw [gainAt_down hj' hd, gainAt_down (by omega) hd]
    exact Nat.sub_le_sub_left this _

/-- M-2: when the ends differ, the target is reached at the last frame and not before. -/
theorem gainAt_eq_target_iff {φ : Fade} (hne : φ.start ≠ φ.target) (i : Nat) :
    φ.gainAt i = φ.target ↔ φ.frames ≤ i + 1 := by
  refine ⟨fun h => ?_, gainAt_of_le⟩
  apply Nat.le_of_not_lt
  intro hk
  rcases Nat.le_total φ.start φ.target with hu | hd
  · have := share_lt (d := φ.target - φ.start) (by omega) hk
    rw [gainAt_up hk hu] at h; omega
  · have := share_lt (d := φ.start - φ.target) (by omega) hk
    rw [gainAt_down hk hd] at h; omega

/-- A fade between equal gains is that gain throughout. -/
theorem gainAt_const {φ : Fade} (h : φ.start = φ.target) (i : Nat) : φ.gainAt i = φ.target := by
  have := φ.gainAt_between i
  omega

end Fade

namespace Pcm

/-- Apply a fade to a chunk whose first frame is frame `pos` of the fade: every channel of
frame `f` gets the gain `φ.gainAt (pos + f)`. The next chunk continues at
`pos + p.frames` (`fade_append`). -/
def fade (φ : Fade) (pos : Nat) (p : Pcm) : Pcm :=
  ofFn p.spec p.frames fun f c => applyGain (φ.gainAt (pos + f)) (p.sample f c)

/-- A fade keeps the format. -/
@[simp] theorem spec_fade (φ : Fade) (pos : Nat) (p : Pcm) : (p.fade φ pos).spec = p.spec := rfl

/-- A fade keeps the frame count. -/
@[simp] theorem frames_fade (φ : Fade) (pos : Nat) (p : Pcm) :
    (p.fade φ pos).frames = p.frames :=
  frames_ofFn _ _ _

/-- Each sample after a fade is the sample scaled by the gain of its frame, stored in the
buffer's format. -/
theorem sample_fade (φ : Fade) (pos : Nat) (p : Pcm) (f c : Nat) :
    (p.fade φ pos).sample f c =
      p.spec.format.quantize (applyGain (φ.gainAt (pos + f)) (p.sample f c)) := by
  by_cases hf : f < p.frames
  · by_cases hc : c < p.spec.channels.count
    · exact sample_ofFn _ hf hc
    · rw [sample_of_channel_ge _ (by exact Nat.le_of_not_lt hc),
        sample_of_channel_ge _ (Nat.le_of_not_lt hc)]
      simp
  · rw [sample_of_frame_ge _ (by rw [frames_fade]; exact Nat.le_of_not_lt hf),
      sample_of_frame_ge _ (Nat.le_of_not_lt hf)]
    simp

/-- A fade does not depend on how the stream is cut: fading two chunks, the second from the
position the first ended at, is fading them appended. -/
theorem fade_append (φ : Fade) (pos : Nat) (p q : Pcm) (h : q.spec = p.spec)
    (h' : (q.fade φ (pos + p.frames)).spec = (p.fade φ pos).spec) :
    (p.append q h).fade φ pos = (p.fade φ pos).append (q.fade φ (pos + p.frames)) h' :=
  ext_sample rfl (by simp) (fun f c _ _ => by
    rw [sample_fade, sample_append, sample_append, frames_fade]
    by_cases hf : f < p.frames
    · simp only [hf, ↓reduceIte, sample_fade, spec_append]
    · have e : pos + p.frames + (f - p.frames) = pos + f := by omega
      simp only [hf, ↓reduceIte, sample_fade, spec_append, h, e])

/-- Fading the first frames is the first frames of the fade. -/
theorem fade_take (φ : Fade) (pos : Nat) (p : Pcm) (n : Nat) :
    (p.take n).fade φ pos = (p.fade φ pos).take n :=
  ext_sample rfl (by simp [frames_take]) (fun f c hf _ => by
    have hn : f < n := by rw [frames_fade, frames_take] at hf; omega
    rw [sample_fade, Gain.sample_take _ hn, Gain.sample_take _ hn, sample_fade]; rfl)

/-- Fading what follows the first `n` frames, from `n` frames later, is what follows them in
the fade. -/
theorem fade_drop (φ : Fade) (pos : Nat) (p : Pcm) (n : Nat) :
    (p.drop n).fade φ (pos + n) = (p.fade φ pos).drop n :=
  ext_sample rfl (by simp [frames_drop]) (fun f c _ _ => by
    rw [sample_fade, Gain.sample_drop, Gain.sample_drop, sample_fade, Nat.add_assoc]; rfl)

/-- From its last frame on, a fade is its target gain. -/
theorem fade_of_le {φ : Fade} {pos : Nat} (h : φ.frames ≤ pos + 1) (p : Pcm) :
    p.fade φ pos = p.gain φ.target :=
  ext_sample rfl (by simp) (fun f c _ _ => by
    rw [sample_fade, sample_gain, Fade.gainAt_of_le (by omega)])

/-- A fade between equal gains is that gain. -/
theorem fade_const {φ : Fade} (h : φ.start = φ.target) (pos : Nat) (p : Pcm) :
    p.fade φ pos = p.gain φ.target :=
  ext_sample rfl (by simp) (fun f c _ _ => by
    rw [sample_fade, sample_gain, Fade.gainAt_const h])

/-- Silence stays silence under every fade. -/
@[simp] theorem fade_silence (φ : Fade) (pos : Nat) (s : Spec) (n : Nat) :
    (silence s n).fade φ pos = silence s n :=
  ext_sample rfl (by simp) (fun f c _ _ => by rw [sample_fade, sample_silence]; simp)

end Pcm

end LeanGtk.Audio
