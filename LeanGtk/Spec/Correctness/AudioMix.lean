import LeanGtk.Audio.Mix

/-!
# Gain, fades and mixing (Plan.md §4.15, M-2)

Statements for M-2: "Gain and mixing never wrap. A mix is the exact sum of its voices
saturated once to [−32768, 32767], so it does not depend on their order. The empty mix is
silence; one voice in range is itself. Gain 65536 is the identity bit for bit; gain 0 is
silence; a gain of at most unity keeps every sample in range. A fade is monotone and reaches
its target exactly at its last frame."

Conventions used below. A sample is an integer from −32768 to 32767. A gain is a natural
number in units of 1/65536, so 65536 is unity. Integer division rounds towards −∞.
`max (-32768) (min 32767 x)` is `x` saturated to the sample range. `p.sample f c` is the
sample of frame `f` and channel `c` of a buffer, and 0 where the buffer has no such frame or
channel. A buffer stores a value `x` as `p.spec.format.quantize x`: saturated and, for
unsigned 8-bit, rounded down to a multiple of 256 (`pcm_encoding_saturates` of M-1).
Buffers are equal only when their formats and all their bytes are.
-/

namespace LeanGtk.Spec

open LeanGtk

/-! ## Gain -/

/-- PRIMARY SPEC
Gain never wraps. A gain g, in units of 1/65536, turns the sample x into x × g / 65536,
rounded down and saturated to −32768 … 32767, whatever g and x are. On a buffer this happens
to every sample of every channel; the format and the number of frames do not change (M-2). -/
def audio_gain_never_wraps : Prop :=
  (∀ (g : Nat) (x : Int),
      Audio.applyGain g x = max (-32768) (min 32767 (x * g / 65536)) ∧
      -32768 ≤ Audio.applyGain g x ∧ Audio.applyGain g x ≤ 32767) ∧
    ∀ (g : Nat) (p : Audio.Pcm),
      (p.gain g).spec = p.spec ∧ (p.gain g).frames = p.frames ∧
      ∀ f c : Nat, (p.gain g).sample f c =
        p.spec.format.quantize (max (-32768) (min 32767 (p.sample f c * g / 65536)))

/-- PRIMARY SPEC
Gain 65536 is the identity bit for bit: every sample in range is unchanged, and every
buffer, in both formats and both layouts, keeps exactly its bytes (M-2). -/
def audio_gain_unity_is_identity : Prop :=
  (∀ x : Int, -32768 ≤ x → x ≤ 32767 → Audio.applyGain 65536 x = x) ∧
    ∀ p : Audio.Pcm, p.gain 65536 = p ∧ (p.gain 65536).bytes = p.bytes

/-- PRIMARY SPEC
Gain 0 is silence: the result is the silent buffer of the same format and length, whose
bytes are all 128 for unsigned 8-bit and all 0 for signed 16-bit. Silence stays silence
under every gain (M-2). -/
def audio_gain_zero_is_silence : Prop :=
  (∀ p : Audio.Pcm,
      p.gain 0 = Audio.Pcm.silence p.spec p.frames ∧
      (p.gain 0).bytes.data.toList =
        List.replicate (p.frames * p.spec.channels.count * p.spec.format.width)
          (match p.spec.format with | .u8 => 128 | .s16le => 0)) ∧
    ∀ (g : Nat) (s : Audio.Spec) (n : Nat),
      (Audio.Pcm.silence s n).gain g = Audio.Pcm.silence s n

/-- PRIMARY SPEC
A gain of at most unity keeps every sample in range without saturation: the result is
exactly x × g / 65536 rounded down, and it lies between 0 and the sample x, so it is never
louder (M-2). -/
def audio_gain_at_most_unity_in_range : Prop :=
  ∀ (g : Nat) (x : Int), g ≤ 65536 → -32768 ≤ x → x ≤ 32767 →
    Audio.applyGain g x = x * g / 65536 ∧
      (-32768 ≤ x * g / 65536 ∧ x * g / 65536 ≤ 32767) ∧
      min 0 x ≤ Audio.applyGain g x ∧ Audio.applyGain g x ≤ max 0 x

/-- SECONDARY SPEC
Gain keeps the order of samples, and more gain never brings a sample closer to 0: a sample
of at least 0 goes up or stays, a sample of at most 0 goes down or stays (M-2). -/
def audio_gain_monotone : Prop :=
  (∀ (g : Nat) (x y : Int), x ≤ y → Audio.applyGain g x ≤ Audio.applyGain g y) ∧
    ∀ (g k : Nat) (x : Int), g ≤ k →
      (0 ≤ x → Audio.applyGain g x ≤ Audio.applyGain k x) ∧
      (x ≤ 0 → Audio.applyGain k x ≤ Audio.applyGain g x)

/-- PRIMARY SPEC
Gain does not depend on how a stream is cut into chunks: applying it to two buffers one
after the other gives the bytes of applying it to them appended, and it commutes with taking
and with dropping any number of first frames (M-2). -/
def audio_gain_commutes_with_chunks : Prop :=
  (∀ (g : Nat) (p q : Audio.Pcm) (h : q.spec = p.spec) (h' : (q.gain g).spec = (p.gain g).spec),
      (p.append q h).gain g = (p.gain g).append (q.gain g) h') ∧
    ∀ (g : Nat) (p : Audio.Pcm) (n : Nat),
      (p.take n).gain g = (p.gain g).take n ∧ (p.drop n).gain g = (p.gain g).drop n

/-! ## Fades -/

/-- PRIMARY SPEC
A fade is monotone: its gain never goes down when the target is at least the start and never
goes up when the target is at most the start. At every frame the gain lies between the start
and the target (M-2). -/
def audio_fade_monotone : Prop :=
  ∀ φ : Audio.Fade,
    (φ.start ≤ φ.target → ∀ i j : Nat, i ≤ j → φ.gainAt i ≤ φ.gainAt j) ∧
      (φ.target ≤ φ.start → ∀ i j : Nat, i ≤ j → φ.gainAt j ≤ φ.gainAt i) ∧
      ∀ i : Nat, min φ.start φ.target ≤ φ.gainAt i ∧ φ.gainAt i ≤ max φ.start φ.target

/-- PRIMARY SPEC
A fade reaches its target exactly at its last frame. Over n ≥ 1 frames, numbered from 0, the
gain is the target at frame n − 1 and at every later frame, and at no earlier frame unless
the fade starts at its target. So a fade over one frame has the target gain at that frame. A
fade over no frames is an immediate change: every frame has the target gain (M-2). -/
def audio_fade_reaches_target_at_last_frame : Prop :=
  ∀ φ : Audio.Fade,
    (0 < φ.frames → φ.gainAt (φ.frames - 1) = φ.target) ∧
      (∀ i : Nat, φ.frames - 1 ≤ i → φ.gainAt i = φ.target) ∧
      (φ.start ≠ φ.target → ∀ i : Nat, i < φ.frames - 1 → φ.gainAt i ≠ φ.target) ∧
      (φ.frames = 0 → ∀ i : Nat, φ.gainAt i = φ.target)

/-- PRIMARY SPEC
A fade is a straight line in exact integer arithmetic. Frame i of a fade over n frames has
gone i + 1 of n equal steps from the start, so frame 0 already takes the first step; the
distance gone is |target − start| × (i + 1) / n, rounded down (M-2). -/
def audio_fade_is_a_line : Prop :=
  ∀ (φ : Audio.Fade) (i : Nat), i < φ.frames →
    (φ.start ≤ φ.target →
        φ.gainAt i = φ.start + (φ.target - φ.start) * (i + 1) / φ.frames) ∧
      (φ.target ≤ φ.start →
        φ.gainAt i = φ.start - (φ.start - φ.target) * (i + 1) / φ.frames)

/-- PRIMARY SPEC
Fading a chunk that starts at frame `pos` of the fade gives every channel of its frame f the
gain of frame pos + f, rounded down and saturated like any gain. The format and the number
of frames do not change. Once the fade has reached its last frame, it is the target gain,
byte for byte (M-2). -/
def audio_fade_scales_each_frame : Prop :=
  ∀ (φ : Audio.Fade) (pos : Nat) (p : Audio.Pcm),
    (p.fade φ pos).spec = p.spec ∧ (p.fade φ pos).frames = p.frames ∧
      (∀ f c : Nat, (p.fade φ pos).sample f c =
        p.spec.format.quantize
          (max (-32768) (min 32767 (p.sample f c * φ.gainAt (pos + f) / 65536)))) ∧
      (φ.frames ≤ pos + 1 → p.fade φ pos = p.gain φ.target)

/-- PRIMARY SPEC
A fade does not depend on how a stream is cut into chunks: fading one buffer and then the
next, from the position where the first ended, gives the bytes of fading them appended. The
same holds for taking and dropping any number of first frames (M-2). -/
def audio_fade_commutes_with_chunks : Prop :=
  (∀ (φ : Audio.Fade) (pos : Nat) (p q : Audio.Pcm) (h : q.spec = p.spec)
      (h' : (q.fade φ (pos + p.frames)).spec = (p.fade φ pos).spec),
      (p.append q h).fade φ pos = (p.fade φ pos).append (q.fade φ (pos + p.frames)) h') ∧
    ∀ (φ : Audio.Fade) (pos : Nat) (p : Audio.Pcm) (n : Nat),
      (p.take n).fade φ pos = (p.fade φ pos).take n ∧
      (p.drop n).fade φ (pos + n) = (p.fade φ pos).drop n

/-! ## Mixing -/

/-- PRIMARY SPEC
Mixing never wraps. The mix of any list of samples is their exact sum, saturated once to
−32768 … 32767; when the exact sum is in range, the mix is the exact sum. The mix of nothing
is 0 and the mix of one sample in range is that sample (M-2). -/
def audio_mix_is_exact_sum_saturated_once : Prop :=
  (∀ xs : List Int,
      Audio.mixSamples xs = max (-32768) (min 32767 xs.sum) ∧
      (-32768 ≤ Audio.mixSamples xs ∧ Audio.mixSamples xs ≤ 32767) ∧
      (-32768 ≤ xs.sum → xs.sum ≤ 32767 → Audio.mixSamples xs = xs.sum)) ∧
    Audio.mixSamples [] = 0 ∧
    ∀ x : Int, -32768 ≤ x → x ≤ 32767 → Audio.mixSamples [x] = x

/-- PRIMARY SPEC
Mixing n frames of voices, each a buffer with its own gain, adds the products sample × gain
of all voices exactly, divides the total once by 65536, rounding down, and saturates once.
With every gain at unity this is the exact sum of the samples, saturated once. The result
has the voices' format and exactly n frames (M-2). -/
def audio_mix_of_voices : Prop :=
  ∀ (s : Audio.Spec) (n : Nat) (vs : List Audio.MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s),
    (Audio.Pcm.mixFrames s n vs h).spec = s ∧ (Audio.Pcm.mixFrames s n vs h).frames = n ∧
      ∀ f c : Nat, f < n → c < s.channels.count →
        (Audio.Pcm.mixFrames s n vs h).sample f c =
            s.format.quantize (max (-32768) (min 32767
              ((vs.map fun v => v.pcm.sample f c * (v.gain : Int)).sum / 65536))) ∧
          ((∀ v ∈ vs, v.gain = 65536) →
            (Audio.Pcm.mixFrames s n vs h).sample f c =
              s.format.quantize (max (-32768) (min 32767
                (vs.map fun v => v.pcm.sample f c).sum)))

/-- PRIMARY SPEC
A mix does not depend on the order of its voices: any two orders of the same samples give the
same mix, and any two orders of the same voices give the same buffer, byte for byte (M-2). -/
def audio_mix_order_independent : Prop :=
  (∀ xs ys : List Int, xs.Perm ys → Audio.mixSamples xs = Audio.mixSamples ys) ∧
    ∀ (s : Audio.Spec) (n : Nat) (vs ws : List Audio.MixVoice)
      (h : ∀ v ∈ vs, v.pcm.spec = s) (h' : ∀ v ∈ ws, v.pcm.spec = s), vs.Perm ws →
        Audio.Pcm.mixFrames s n vs h = Audio.Pcm.mixFrames s n ws h' ∧
        Audio.Pcm.mix s vs h = Audio.Pcm.mix s ws h'

/-- PRIMARY SPEC
The mix of no voices is silence, of any length. The mix of one voice is that voice after its
gain, so with unity gain it is the voice itself, byte for byte (M-2). -/
def audio_mix_empty_and_single : Prop :=
  (∀ (s : Audio.Spec) (n : Nat) (h : ∀ v ∈ ([] : List Audio.MixVoice), v.pcm.spec = s),
      Audio.Pcm.mixFrames s n [] h = Audio.Pcm.silence s n) ∧
    ∀ (s : Audio.Spec) (v : Audio.MixVoice) (h : ∀ w ∈ [v], w.pcm.spec = s),
      Audio.Pcm.mix s [v] h = v.pcm.gain v.gain ∧
      (v.gain = 65536 → Audio.Pcm.mix s [v] h = v.pcm)

/-- PRIMARY SPEC
Voices may have different lengths. A voice is silent after its last frame: at each frame the
mix is that of the voices that have not ended. A whole mix has the length of its longest
voice, which is the least length that covers every voice (M-2). -/
def audio_mix_unequal_lengths : Prop :=
  (∀ (s : Audio.Spec) (n : Nat) (vs : List Audio.MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s)
      (f c : Nat), f < n → c < s.channels.count →
        (Audio.Pcm.mixFrames s n vs h).sample f c =
          s.format.quantize (max (-32768) (min 32767
            (((vs.filter fun v => decide (f < v.pcm.frames)).map
              fun v => v.pcm.sample f c * (v.gain : Int)).sum / 65536)))) ∧
    ∀ (s : Audio.Spec) (vs : List Audio.MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s) (m : Nat),
      (Audio.Pcm.mix s vs h).frames ≤ m ↔ ∀ v ∈ vs, v.pcm.frames ≤ m

/-- PRIMARY SPEC
A mix does not depend on how it is cut into chunks: mixing a frames, and then b frames of
the voices without their first a frames, gives the bytes of mixing a + b frames at once
(M-2). -/
def audio_mix_commutes_with_chunks : Prop :=
  ∀ (s : Audio.Spec) (a b : Nat) (vs : List Audio.MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s)
    (h' : ∀ v ∈ Audio.dropVoices vs a, v.pcm.spec = s)
    (e : (Audio.Pcm.mixFrames s b (Audio.dropVoices vs a) h').spec =
      (Audio.Pcm.mixFrames s a vs h).spec),
    Audio.Pcm.mixFrames s (a + b) vs h =
      (Audio.Pcm.mixFrames s a vs h).append
        (Audio.Pcm.mixFrames s b (Audio.dropVoices vs a) h') e

end LeanGtk.Spec
