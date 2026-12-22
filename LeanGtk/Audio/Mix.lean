import LeanGtk.Audio.Gain

/-!
# Mixing (Plan.md §3.5, §4.15 M-2, §5.10)

**Samples.** `mixSamples xs` is the exact sum of `xs`, saturated once to `[−32768, 32767]`.
Nothing is saturated on the way, so the order of the voices does not matter
(`mixSamples_perm`): 30000, 30000 and −30000 give 30000 in every order.

**Voices.** A `MixVoice` is a buffer and its own gain in units of 1/65536 (unity by default).
`Pcm.mixFrames s n vs` is `n` frames of the mix of the voices `vs`, all of the stream format
`s`. For each frame and channel it adds the products `sample · gain` of all voices exactly,
divides the sum once by 65536, rounding down, and saturates once (`mixLevel`). So a mix has
one rounding and one saturation however many voices it has. In particular it is not in
general the mix of buffers that were scaled one by one, which would round and saturate each
of them; with every gain at unity it is the plain mix of the samples
(`mixLevel_eq_mixSamples`), and one voice alone is that voice after its gain
(`Pcm.mixFrames_singleton`).

**Lengths.** A voice is silent after its last frame (`mixLevel_filter`). `mixFrames` gives as
many frames as a device asks for: longer voices are cut and a mix longer than its voices ends
in silence. `Pcm.mix s vs` is as long as the longest voice. A stream mixes demand after
demand: `Pcm.mixFrames_add` says that `a` frames, then `b` frames of the voices without their
first `a`, are the `a + b` frames of the mix.

The voices must have the format `s`, rate included; conversion (`Pcm.convert`) and resampling
come before mixing. The work is one product and one addition for each voice, frame and
channel, in tail calls. A fast in-place version comes later beside this reference
(Plan.md §3.6).
-/

namespace LeanGtk.Audio

/-! ## Sums -/

/-- A sum of integers does not depend on their order. -/
theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The tail-recursive sum of the images of a list is the sum of the images. -/
theorem foldl_add_eq_sum {α : Type} (F : α → Int) (l : List α) (z : Int) :
    l.foldl (fun acc a => acc + F a) z = z + (l.map F).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- Scaling every term scales the sum. -/
theorem sum_map_mul_right {α : Type} (F : α → Int) (k : Int) (l : List α) :
    (l.map fun a => F a * k).sum = (l.map F).sum * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

/-! ## Mixing single samples -/

/-- The mix of samples: their exact sum, saturated once. -/
def mixSamples (xs : List Int) : Int := Sample.clamp (xs.foldl (fun acc x => acc + x) 0)

/-- The mix is the exact sum, saturated once. -/
theorem mixSamples_eq (xs : List Int) : mixSamples xs = Sample.clamp xs.sum := by
  unfold mixSamples
  rw [foldl_add_eq_sum (fun x => x), Int.zero_add, List.map_id']

/-- A mix is always a sample: it never wraps. -/
theorem mixSamples_inRange (xs : List Int) : Sample.InRange (mixSamples xs) :=
  Sample.clamp_inRange _

/-- The mix of nothing is silence. -/
@[simp] theorem mixSamples_nil : mixSamples [] = 0 := by decide

/-- The mix of one sample is that sample. -/
theorem mixSamples_singleton {x : Int} (h : Sample.InRange x) : mixSamples [x] = x := by
  rw [mixSamples_eq]; simpa using Sample.clamp_of_inRange h

/-- The mix does not depend on the order of the samples. -/
theorem mixSamples_perm {xs ys : List Int} (h : xs.Perm ys) : mixSamples xs = mixSamples ys := by
  rw [mixSamples_eq, mixSamples_eq, sum_perm h]

/-! ## Voices -/

/-- One input of a mix: a buffer and its gain in units of 1/65536. -/
structure MixVoice where
  /-- The sound. -/
  pcm : Pcm
  /-- The gain of this voice; 65536 is unity. -/
  gain : Nat := unityGain
  deriving DecidableEq

/-- The voice without its first `n` frames, with the same gain: what is left to play after
`n` frames were mixed. -/
def MixVoice.drop (v : MixVoice) (n : Nat) : MixVoice := { v with pcm := v.pcm.drop n }

/-- Every voice without its first `n` frames. -/
def dropVoices (vs : List MixVoice) (n : Nat) : List MixVoice := vs.map fun v => v.drop n

/-- The exact sum of `sample · gain` over the voices at frame `f` and channel `c`, in units
of 1/65536 of a sample step. -/
def mixTotal (vs : List MixVoice) (f c : Nat) : Int :=
  vs.foldl (fun acc v => acc + v.pcm.sample f c * (v.gain : Int)) 0

/-- The mix at frame `f` and channel `c`: the exact total divided by 65536, rounded down and
saturated once. -/
def mixLevel (vs : List MixVoice) (f c : Nat) : Int := Sample.clamp (mixTotal vs f c / 65536)

/-- The total is the sum of the products. -/
theorem mixTotal_eq (vs : List MixVoice) (f c : Nat) :
    mixTotal vs f c = (vs.map fun v => v.pcm.sample f c * (v.gain : Int)).sum := by
  unfold mixTotal
  rw [foldl_add_eq_sum (fun v : MixVoice => v.pcm.sample f c * (v.gain : Int)), Int.zero_add]

/-- The mix is always a sample: it never wraps. -/
theorem mixLevel_inRange (vs : List MixVoice) (f c : Nat) : Sample.InRange (mixLevel vs f c) :=
  Sample.clamp_inRange _

/-- The mix does not depend on the order of the voices. -/
theorem mixLevel_perm {vs ws : List MixVoice} (h : vs.Perm ws) (f c : Nat) :
    mixLevel vs f c = mixLevel ws f c := by
  unfold mixLevel
  rw [mixTotal_eq, mixTotal_eq, sum_perm (h.map _)]

/-- The mix of no voices is silence. -/
@[simp] theorem mixLevel_nil (f c : Nat) : mixLevel [] f c = 0 := by
  simp [mixLevel, mixTotal, Sample.clamp_of_inRange Sample.inRange_zero]

/-- One voice is that voice after its gain. -/
theorem mixLevel_singleton (v : MixVoice) (f c : Nat) :
    mixLevel [v] f c = applyGain v.gain (v.pcm.sample f c) := by
  simp [mixLevel, mixTotal, applyGain]

/-- With every gain at unity, the mix is the plain mix of the samples. -/
theorem mixLevel_eq_mixSamples {vs : List MixVoice} (h : ∀ v ∈ vs, v.gain = unityGain)
    (f c : Nat) : mixLevel vs f c = mixSamples (vs.map fun v => v.pcm.sample f c) := by
  have e : (vs.map fun v => v.pcm.sample f c * (v.gain : Int)) =
      vs.map fun v => v.pcm.sample f c * 65536 :=
    List.map_congr_left fun v hv => by rw [h v hv]; rfl
  unfold mixLevel
  rw [mixTotal_eq, e, sum_map_mul_right (fun v : MixVoice => v.pcm.sample f c), mixSamples_eq,
    Int.mul_ediv_cancel _ (by decide)]

/-- Only the voices that have not ended count: a voice is silent after its last frame. -/
theorem mixLevel_filter (vs : List MixVoice) (f c : Nat) :
    mixLevel vs f c = mixLevel (vs.filter fun v => decide (f < v.pcm.frames)) f c := by
  unfold mixLevel
  rw [mixTotal_eq, mixTotal_eq]
  congr 2
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : f < v.pcm.frames
    · simp [h, ih]
    · simp [h, ih, Pcm.sample_of_frame_ge c (Nat.le_of_not_lt h)]

/-- Dropping frames from every voice moves the mix by as many frames. -/
theorem mixLevel_drop (vs : List MixVoice) (n f c : Nat) :
    mixLevel (dropVoices vs n) f c = mixLevel vs (n + f) c := by
  unfold mixLevel dropVoices
  rw [mixTotal_eq, mixTotal_eq, List.map_map]
  congr 3
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, MixVoice.drop, Gain.sample_drop]

/-- The frames of the longest voice, or 0 when there is none. -/
def longest (vs : List MixVoice) : Nat := vs.foldl (fun n v => max n v.pcm.frames) 0

/-- The loop of `longest` gives the least bound of its start value and the voices. -/
theorem foldl_max_le_iff (vs : List MixVoice) (z m : Nat) :
    vs.foldl (fun n v => max n v.pcm.frames) z ≤ m ↔ z ≤ m ∧ ∀ v ∈ vs, v.pcm.frames ≤ m := by
  induction vs generalizing z with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, Nat.max_le, and_assoc]

/-- `longest` is the least number of frames that covers every voice. -/
theorem longest_le_iff (vs : List MixVoice) (m : Nat) :
    longest vs ≤ m ↔ ∀ v ∈ vs, v.pcm.frames ≤ m := by
  unfold longest
  rw [foldl_max_le_iff]
  simp

/-- The longest length does not depend on the order. -/
theorem longest_perm {vs ws : List MixVoice} (h : vs.Perm ws) : longest vs = longest ws :=
  Nat.le_antisymm
    ((longest_le_iff _ _).mpr fun v hv =>
      (longest_le_iff ws _).mp (Nat.le_refl _) v (h.mem_iff.mp hv))
    ((longest_le_iff _ _).mpr fun v hv =>
      (longest_le_iff vs _).mp (Nat.le_refl _) v (h.mem_iff.mpr hv))

/-! ## Mixing buffers -/

namespace Pcm

/-- Quantising saturates, so a value may be saturated before it. -/
theorem quantize_clamp (f : SampleFormat) (x : Int) :
    f.quantize (Sample.clamp x) = f.quantize x := by
  cases f <;> simp [SampleFormat.quantize]

/-- `n` frames of the mix of the voices, which all have the format `s`. Each value is the
exact sum of `sample · gain`, divided by 65536, rounded down and saturated once (`mixLevel`),
and encoded in the format of `s`. The format is asked for as a proof, like `Pcm.append`. -/
def mixFrames (s : Spec) (n : Nat) (vs : List MixVoice) (_h : ∀ v ∈ vs, v.pcm.spec = s) : Pcm :=
  ofFn s n (mixLevel vs)

/-- The mix of the voices, as long as the longest one. -/
def mix (s : Spec) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) : Pcm :=
  mixFrames s (longest vs) vs h

/-- A mix has the given format. -/
@[simp] theorem spec_mixFrames (s : Spec) (n : Nat) (vs : List MixVoice)
    (h : ∀ v ∈ vs, v.pcm.spec = s) : (mixFrames s n vs h).spec = s := rfl

/-- A mix has the asked number of frames. -/
@[simp] theorem frames_mixFrames (s : Spec) (n : Nat) (vs : List MixVoice)
    (h : ∀ v ∈ vs, v.pcm.spec = s) : (mixFrames s n vs h).frames = n :=
  frames_ofFn _ _ _

/-- A whole mix has the given format. -/
@[simp] theorem spec_mix (s : Spec) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) :
    (mix s vs h).spec = s := rfl

/-- A whole mix is as long as its longest voice. -/
@[simp] theorem frames_mix (s : Spec) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) :
    (mix s vs h).frames = longest vs :=
  frames_mixFrames _ _ _ _

/-- Each sample of a mix is the mix of the voices there, stored in the format of `s`. -/
theorem sample_mixFrames {s : Spec} {n : Nat} {vs : List MixVoice}
    (h : ∀ v ∈ vs, v.pcm.spec = s) {f c : Nat} (hf : f < n) (hc : c < s.channels.count) :
    (mixFrames s n vs h).sample f c = s.format.quantize (mixLevel vs f c) :=
  sample_ofFn _ hf hc

/-- M-2: a mix does not depend on the order of its voices. -/
theorem mixFrames_perm {s : Spec} (n : Nat) {vs ws : List MixVoice} (hp : vs.Perm ws)
    (h : ∀ v ∈ vs, v.pcm.spec = s) (h' : ∀ v ∈ ws, v.pcm.spec = s) :
    mixFrames s n vs h = mixFrames s n ws h' := by
  have e : mixLevel vs = mixLevel ws := funext fun f => funext fun c => mixLevel_perm hp f c
  unfold mixFrames
  rw [e]

/-- M-2: a whole mix does not depend on the order of its voices. -/
theorem mix_perm {s : Spec} {vs ws : List MixVoice} (hp : vs.Perm ws)
    (h : ∀ v ∈ vs, v.pcm.spec = s) (h' : ∀ v ∈ ws, v.pcm.spec = s) :
    mix s vs h = mix s ws h' := by
  unfold mix
  rw [longest_perm hp]
  exact mixFrames_perm _ hp h h'

/-- M-2: the empty mix is silence. -/
theorem mixFrames_nil (s : Spec) (n : Nat) (h : ∀ v ∈ ([] : List MixVoice), v.pcm.spec = s) :
    mixFrames s n [] h = silence s n :=
  ext_sample rfl (by simp) (fun f c hf hc => by
    rw [sample_mixFrames h (by simpa using hf) hc, sample_silence]; simp)

/-- One voice, mixed over its own length, is the voice after its gain. -/
theorem mixFrames_singleton {s : Spec} (v : MixVoice) (h : ∀ w ∈ [v], w.pcm.spec = s) :
    mixFrames s v.pcm.frames [v] h = v.pcm.gain v.gain := by
  have hs : v.pcm.spec = s := h v (by simp)
  subst hs
  exact ext_sample rfl (by simp) (fun f c hf hc => by
    rw [sample_mixFrames h (by simpa using hf) hc, sample_gain, mixLevel_singleton])

/-- One voice alone is the voice after its gain. -/
theorem mix_singleton {s : Spec} (v : MixVoice) (h : ∀ w ∈ [v], w.pcm.spec = s) :
    mix s [v] h = v.pcm.gain v.gain := by
  have e : longest [v] = v.pcm.frames := by simp [longest]
  unfold mix
  rw [e]
  exact mixFrames_singleton v h

/-- The voices without their first frames still have the format. -/
theorem spec_drop_voices {s : Spec} {vs : List MixVoice} (h : ∀ v ∈ vs, v.pcm.spec = s)
    (a : Nat) : ∀ v ∈ dropVoices vs a, v.pcm.spec = s := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact h w hw

/-- A mix does not depend on how the stream is cut: `a` frames, then `b` frames of what is
left of each voice, are the `a + b` frames of the mix. -/
theorem mixFrames_add {s : Spec} (a b : Nat) {vs : List MixVoice}
    (h : ∀ v ∈ vs, v.pcm.spec = s) (h' : ∀ v ∈ dropVoices vs a, v.pcm.spec = s)
    (e : (mixFrames s b (dropVoices vs a) h').spec = (mixFrames s a vs h).spec) :
    mixFrames s (a + b) vs h =
      (mixFrames s a vs h).append (mixFrames s b (dropVoices vs a) h') e := by
  refine ext_sample rfl ?_ ?_
  · rw [frames_append, frames_mixFrames, frames_mixFrames, frames_mixFrames]
  · intro f c hf hc
    rw [frames_mixFrames] at hf
    rw [spec_mixFrames] at hc
    rw [sample_mixFrames h hf hc, sample_append, frames_mixFrames]
    by_cases ha : f < a
    · simp only [ha, ↓reduceIte]
      rw [sample_mixFrames h ha hc]
    · have e' : a + (f - a) = f := by omega
      simp only [ha, ↓reduceIte]
      rw [sample_mixFrames h' (by omega) hc, mixLevel_drop, e']

end Pcm

end LeanGtk.Audio
