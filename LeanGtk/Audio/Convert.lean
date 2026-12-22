import LeanGtk.Audio.Pcm

/-!
# Sample format and channel conversion (Plan.md §4.15 M-1, §5.10)

`Pcm.convert ch fmt p` turns a buffer into the channel layout `ch` and the sample format
`fmt`. It keeps the rate and the frame count (resampling is a different operation), so a
stream machine can turn what an app wrote into what a device wants. `Pcm.toFormat` changes
only the format and `Pcm.toChannels` only the layout.

How a conversion is computed. The samples are read at full precision (`Pcm.sample`, an `Int`
in `[−32768, 32767]`), laid out for the new channels (`Pcm.remix`), and encoded once in the
new format (`Pcm.ofFn`), so a sample is quantised once and only when the new format cannot
carry it:

* **Format.** `u8 → s16le` is exact: byte `b` becomes the sample `(b − 128) · 256`.
  `s16le → u8` keeps the top byte: the sample is rounded towards −∞ to a multiple of 256,
  so it moves down by less than 256.
* **Mono to stereo** copies the sample to the left and to the right channel.
* **Stereo to mono** is `mixDown l r = ⌊(l + r) / 2⌋`: the floor of the exact average, by
  `Int` division, which rounds towards −∞. It is exact when `l + r` is even and half a step
  low otherwise; it lies between `l` and `r`, so it stays in range and never needs
  saturation. No rounding function is added: this is the floor division that
  `Audio/Format.lean` and `Audio/Time.lean` use throughout.

M-1, third sentence: widening a format and narrowing back is the identity
(`Pcm.toFormat_s16le_toFormat`, `Pcm.toFormat_s16le_toFormat_u8`), and mono → stereo → mono
is the identity (`Pcm.toChannels_stereo_toChannels_mono`), on every buffer. The other
direction of each is not an identity, and what it keeps is stated
(`Pcm.samples_toFormat_u8_toFormat_s16le`, `Pcm.sample_toChannels_mono`).

Conversion to the format a buffer already has is the identity (`Pcm.convert_self`), and
conversion commutes with appending (`Pcm.convert_append`): converting a stream chunk by
chunk gives the bytes of converting it whole.
-/

namespace LeanGtk.Audio

/-! ## The down-mix of one frame -/

/-- The mono sample of a stereo frame: `⌊(l + r) / 2⌋`, the floor of the exact average. -/
def mixDown (l r : Int) : Int := (l + r) / 2

/-- `mixDown l r` is the floor of the average: twice it is at most `l + r` and more than
`l + r − 2`. -/
theorem mixDown_floor (l r : Int) :
    2 * mixDown l r ≤ l + r ∧ l + r < 2 * mixDown l r + 2 := by
  unfold mixDown; omega

/-- When `l + r` is even, the down-mix is the exact average. -/
theorem mixDown_exact {l r : Int} (h : (l + r) % 2 = 0) : 2 * mixDown l r = l + r := by
  unfold mixDown; omega

/-- A frame with the same sample left and right mixes down to that sample. -/
@[simp] theorem mixDown_self (x : Int) : mixDown x x = x := by
  unfold mixDown; omega

/-- The down-mix does not depend on which channel is which. -/
theorem mixDown_comm (l r : Int) : mixDown l r = mixDown r l := by
  unfold mixDown; rw [Int.add_comm]

/-- The down-mix lies between the two samples. -/
theorem mixDown_between (l r : Int) : min l r ≤ mixDown l r ∧ mixDown l r ≤ max l r := by
  unfold mixDown; omega

/-- The down-mix of two samples is a sample: it needs no saturation. -/
theorem mixDown_inRange {l r : Int} (hl : Sample.InRange l) (hr : Sample.InRange r) :
    Sample.InRange (mixDown l r) := by
  unfold Sample.InRange mixDown at *; omega

namespace Pcm

/-! ## Laying samples out for another channel count -/

/-- The value of frame `f` and channel `c` when the buffer is laid out for `ch` channels,
before it is encoded: stereo to mono mixes the frame down, mono to stereo copies the sample
to both channels, and the same layout keeps the sample. -/
def remix (p : Pcm) (ch : Channels) (f c : Nat) : Int :=
  match p.spec.channels, ch with
  | .stereo, .mono => mixDown (p.sample f 0) (p.sample f 1)
  | .mono, .stereo => p.sample f 0
  | _, _ => p.sample f c

/-- The same layout keeps every sample. -/
theorem remix_same {p : Pcm} {ch : Channels} (h : p.spec.channels = ch) (f c : Nat) :
    p.remix ch f c = p.sample f c := by
  unfold remix
  split <;> simp_all

/-- Mono to stereo: both channels get the mono sample. -/
theorem remix_mono_stereo {p : Pcm} (h : p.spec.channels = .mono) (f c : Nat) :
    p.remix .stereo f c = p.sample f 0 := by
  unfold remix
  rw [h]

/-- Stereo to mono: the frame is mixed down. -/
theorem remix_stereo_mono {p : Pcm} (h : p.spec.channels = .stereo) (f c : Nat) :
    p.remix .mono f c = mixDown (p.sample f 0) (p.sample f 1) := by
  unfold remix
  rw [h]

/-- A laid-out value is a sample: conversion never needs saturation. -/
theorem remix_inRange (p : Pcm) (ch : Channels) (f c : Nat) : Sample.InRange (p.remix ch f c) := by
  unfold remix
  split
  · exact mixDown_inRange (p.sample_inRange _ _) (p.sample_inRange _ _)
  · exact p.sample_inRange _ _
  · exact p.sample_inRange _ _

/-! ## Conversion -/

/-- The buffer in the channel layout `ch` and the sample format `fmt`, with the same rate
and the same number of frames. Each sample is laid out for `ch` (`remix`) and encoded once
in `fmt` (`sample_convert`). -/
def convert (ch : Channels) (fmt : SampleFormat) (p : Pcm) : Pcm :=
  ofFn { rate := p.spec.rate, channels := ch, format := fmt } p.frames (p.remix ch)

/-- The buffer in the sample format `fmt`, with the same rate, layout and frames. -/
def toFormat (fmt : SampleFormat) (p : Pcm) : Pcm := p.convert p.spec.channels fmt

/-- The buffer in the channel layout `ch`, with the same rate, format and frames. -/
def toChannels (ch : Channels) (p : Pcm) : Pcm := p.convert ch p.spec.format

/-- A converted buffer has the old rate, the new layout and the new format. -/
@[simp] theorem spec_convert (ch : Channels) (fmt : SampleFormat) (p : Pcm) :
    (p.convert ch fmt).spec = { rate := p.spec.rate, channels := ch, format := fmt } := rfl

/-- A buffer in another format has the old rate and layout. -/
@[simp] theorem spec_toFormat (fmt : SampleFormat) (p : Pcm) :
    (p.toFormat fmt).spec = { rate := p.spec.rate, channels := p.spec.channels, format := fmt } :=
  rfl

/-- A buffer in another layout has the old rate and format. -/
@[simp] theorem spec_toChannels (ch : Channels) (p : Pcm) :
    (p.toChannels ch).spec = { rate := p.spec.rate, channels := ch, format := p.spec.format } :=
  rfl

/-- Conversion keeps the frame count. -/
@[simp] theorem frames_convert (ch : Channels) (fmt : SampleFormat) (p : Pcm) :
    (p.convert ch fmt).frames = p.frames :=
  frames_ofFn _ _ _

/-- Format conversion keeps the frame count. -/
@[simp] theorem frames_toFormat (fmt : SampleFormat) (p : Pcm) :
    (p.toFormat fmt).frames = p.frames :=
  frames_ofFn _ _ _

/-- Channel conversion keeps the frame count. -/
@[simp] theorem frames_toChannels (ch : Channels) (p : Pcm) :
    (p.toChannels ch).frames = p.frames :=
  frames_ofFn _ _ _

/-- A converted buffer has exactly the bytes of its frames in the new format:
`frames · channels · width`. -/
theorem size_convert (ch : Channels) (fmt : SampleFormat) (p : Pcm) :
    (p.convert ch fmt).bytes.size = p.frames * ch.count * fmt.width := by
  rw [size_eq_frames_channels_width, frames_convert]
  rfl

/-- The sample of frame `f` and channel `c` of a converted buffer: the laid-out value,
quantised by the new format. -/
theorem sample_convert {ch : Channels} (fmt : SampleFormat) {p : Pcm} {f c : Nat}
    (hf : f < p.frames) (hc : c < ch.count) :
    (p.convert ch fmt).sample f c = fmt.quantize (p.remix ch f c) :=
  sample_ofFn (s := { rate := p.spec.rate, channels := ch, format := fmt }) _ hf hc

/-- Conversion to the layout and format a buffer already has is the identity. -/
theorem convert_self (p : Pcm) : p.convert p.spec.channels p.spec.format = p :=
  ext_sample rfl (frames_convert _ _ _) fun f c hf hc => by
    rw [frames_convert] at hf
    have hc' : c < p.spec.channels.count := hc
    rw [sample_convert _ hf hc', remix_same rfl]
    exact SampleFormat.quantize_of_carries (p.carries_sample f c)

/-- Conversion to the format a buffer already has is the identity. -/
theorem toFormat_self (p : Pcm) : p.toFormat p.spec.format = p := p.convert_self

/-- Conversion to the layout a buffer already has is the identity. -/
theorem toChannels_self (p : Pcm) : p.toChannels p.spec.channels = p := p.convert_self

/-- A conversion is a layout change at full precision followed by one encoding: converting
the layout first and the format second gives the same buffer only when the first step loses
nothing, which is the case when it keeps the format `s16le`. -/
theorem convert_eq_toFormat_toChannels (ch : Channels) (fmt : SampleFormat) {p : Pcm}
    (h : p.spec.format = .s16le) : p.convert ch fmt = (p.toChannels ch).toFormat fmt :=
  ext_sample rfl (by simp) fun f c hf hc => by
    rw [frames_convert] at hf
    have hf' : f < (p.toChannels ch).frames := by rw [frames_toChannels]; exact hf
    have hc' : c < ch.count := hc
    have hc'' : c < (p.toChannels ch).spec.channels.count := hc
    unfold toFormat
    rw [sample_convert _ hf hc', sample_convert _ hf' hc'', remix_same rfl]
    unfold toChannels
    rw [sample_convert _ hf hc', h]
    congr 1
    exact (SampleFormat.quantize_of_carries
      (SampleFormat.carries_s16le (p.remix_inRange ch f c))).symm

/-! ## Conversion of chunks, silence and the empty buffer -/

/-- A laid-out value of two appended buffers comes from the first when it has that many
frames, and otherwise from the second. -/
theorem remix_append (p q : Pcm) (h : q.spec = p.spec) (ch : Channels) (f c : Nat) :
    (p.append q h).remix ch f c =
      if f < p.frames then p.remix ch f c else q.remix ch (f - p.frames) c := by
  unfold remix
  rw [spec_append, h]
  simp only [sample_append]
  split <;> split <;> rfl

/-- Conversion commutes with appending: converting a stream chunk by chunk gives the same
bytes as converting it whole. -/
theorem convert_append (ch : Channels) (fmt : SampleFormat) (p q : Pcm) (h : q.spec = p.spec)
    (h' : (q.convert ch fmt).spec = (p.convert ch fmt).spec) :
    (p.append q h).convert ch fmt = (p.convert ch fmt).append (q.convert ch fmt) h' :=
  ext_sample rfl (by simp) fun f c hf hc => by
    have hf' : f < p.frames + q.frames := by simpa using hf
    have hfa : f < (p.append q h).frames := by rw [frames_append]; exact hf'
    have hc' : c < ch.count := hc
    rw [sample_convert _ hfa hc', sample_append, remix_append, frames_convert]
    by_cases hp : f < p.frames
    · simp only [hp, ↓reduceIte]
      rw [sample_convert _ hp hc']
    · simp only [hp, ↓reduceIte]
      rw [sample_convert _ (by omega) hc']

/-- Every laid-out value of silence is 0. -/
theorem remix_silence (s : Spec) (n : Nat) (ch : Channels) (f c : Nat) :
    (silence s n).remix ch f c = 0 := by
  unfold remix
  split <;> simp

/-- Silence converts to silence of the same length. -/
theorem convert_silence (ch : Channels) (fmt : SampleFormat) (s : Spec) (n : Nat) :
    (silence s n).convert ch fmt = silence { rate := s.rate, channels := ch, format := fmt } n :=
  ext_sample rfl (by simp) fun f c hf hc => by
    have hf' : f < (silence s n).frames := by simpa using hf
    have hc' : c < ch.count := hc
    rw [sample_convert _ hf' hc', remix_silence, sample_silence, SampleFormat.quantize_zero]

/-- The empty buffer converts to the empty buffer. -/
theorem convert_empty (ch : Channels) (fmt : SampleFormat) (s : Spec) :
    (empty s).convert ch fmt = empty { rate := s.rate, channels := ch, format := fmt } :=
  ext_sample rfl (by simp) fun f c hf _ => by simp at hf

/-! ## Format conversion -/

/-- The samples of a buffer in another format are its samples, each quantised by that
format. -/
theorem samples_toFormat (fmt : SampleFormat) (p : Pcm) :
    (p.toFormat fmt).samples = p.samples.map fmt.quantize := by
  have hc := p.spec.channels.count_pos
  unfold toFormat convert
  rw [samples_ofFn]
  apply List.ext_getElem
  · simp [sampleCount]
  · intro k h1 h2
    have hm : k % p.spec.channels.count < p.spec.channels.count := Nat.mod_lt _ hc
    simp only [List.getElem_map, List.getElem_range, getElem_samples, remix_same rfl]
    unfold sample
    simp only [hm, ↓reduceIte, Nat.div_add_mod']

/-- A format that carries every sample of a buffer holds it exactly. -/
theorem samples_toFormat_of_carries {fmt : SampleFormat} {p : Pcm}
    (h : ∀ x ∈ p.samples, fmt.Carries x) : (p.toFormat fmt).samples = p.samples := by
  have h' : ∀ x ∈ p.samples, fmt.quantize x = id x := fun x hx =>
    SampleFormat.quantize_of_carries (h x hx)
  rw [samples_toFormat, List.map_congr_left h', List.map_id]

/-- Widening to signed 16-bit is exact: the samples do not change. -/
theorem samples_toFormat_s16le (p : Pcm) : (p.toFormat .s16le).samples = p.samples :=
  samples_toFormat_of_carries fun x hx =>
    SampleFormat.carries_s16le (p.inRange_of_mem_samples x hx)

/-- Through a format that carries every sample of the buffer and back is the identity. -/
theorem toFormat_toFormat_of_carries {mid : SampleFormat} {p : Pcm}
    (h : ∀ x ∈ p.samples, mid.Carries x) : (p.toFormat mid).toFormat p.spec.format = p :=
  ext_samples rfl (by
    rw [samples_toFormat, samples_toFormat_of_carries h]
    exact p.map_quantize_samples)

/-- M-1: widening a buffer to signed 16-bit and narrowing it back to its own format is the
identity, for every buffer. -/
theorem toFormat_s16le_toFormat (p : Pcm) : (p.toFormat .s16le).toFormat p.spec.format = p :=
  toFormat_toFormat_of_carries fun x hx =>
    SampleFormat.carries_s16le (p.inRange_of_mem_samples x hx)

/-- M-1: `u8 → s16le → u8` is the identity on every unsigned 8-bit buffer. -/
theorem toFormat_s16le_toFormat_u8 {p : Pcm} (h : p.spec.format = .u8) :
    (p.toFormat .s16le).toFormat .u8 = p := by
  have := p.toFormat_s16le_toFormat
  rw [h] at this
  exact this

/-- `s16le → u8 → s16le` clears the low byte of every sample: each sample is rounded towards
−∞ to a multiple of 256. -/
theorem samples_toFormat_u8_toFormat_s16le (p : Pcm) :
    ((p.toFormat .u8).toFormat .s16le).samples = p.samples.map SampleFormat.u8.quantize := by
  rw [samples_toFormat_s16le, samples_toFormat]

/-- `s16le → u8 → s16le` is the identity on a signed 16-bit buffer whose samples are all
multiples of 256, which is every buffer widened from unsigned 8-bit. -/
theorem toFormat_u8_toFormat_s16le {p : Pcm} (h : p.spec.format = .s16le)
    (hx : ∀ x ∈ p.samples, x % 256 = 0) : (p.toFormat .u8).toFormat .s16le = p := by
  have hc : ∀ x ∈ p.samples, SampleFormat.u8.Carries x := fun x hm =>
    ⟨p.inRange_of_mem_samples x hm, fun _ => hx x hm⟩
  have := toFormat_toFormat_of_carries hc
  rw [h] at this
  exact this

/-! ## Channel conversion -/

/-- Mono to stereo: both channels of every frame are the mono sample, unchanged. -/
theorem sample_toChannels_stereo {p : Pcm} (h : p.spec.channels = .mono) {f c : Nat}
    (hf : f < p.frames) (hc : c < 2) : (p.toChannels .stereo).sample f c = p.sample f 0 := by
  unfold toChannels
  rw [sample_convert _ hf hc, remix_mono_stereo h]
  exact SampleFormat.quantize_of_carries (p.carries_sample f 0)

/-- Stereo to mono: the sample of every frame is the down-mix of its two samples,
`⌊(l + r) / 2⌋`, quantised by the format of the buffer. -/
theorem sample_toChannels_mono {p : Pcm} (h : p.spec.channels = .stereo) {f : Nat}
    (hf : f < p.frames) :
    (p.toChannels .mono).sample f 0 =
      p.spec.format.quantize (mixDown (p.sample f 0) (p.sample f 1)) := by
  unfold toChannels
  rw [sample_convert _ hf (by decide), remix_stereo_mono h]

/-- Stereo to mono in signed 16-bit is exactly the down-mix. -/
theorem sample_toChannels_mono_s16le {p : Pcm} (h : p.spec.channels = .stereo)
    (hfmt : p.spec.format = .s16le) {f : Nat} (hf : f < p.frames) :
    (p.toChannels .mono).sample f 0 = mixDown (p.sample f 0) (p.sample f 1) := by
  rw [sample_toChannels_mono h hf, hfmt]
  exact SampleFormat.quantize_of_carries
    (SampleFormat.carries_s16le (mixDown_inRange (p.sample_inRange _ _) (p.sample_inRange _ _)))

/-- M-1: mono → stereo → mono is the identity on every mono buffer. -/
theorem toChannels_stereo_toChannels_mono {p : Pcm} (h : p.spec.channels = .mono) :
    (p.toChannels .stereo).toChannels .mono = p := by
  have hs : ((p.toChannels .stereo).toChannels .mono).spec = p.spec := by
    show Spec.mk p.spec.rate .mono p.spec.format = p.spec
    rw [← h]
  refine ext_sample hs (by simp) fun f c hf hc => ?_
  have hf' : f < p.frames := by simpa using hf
  have hf'' : f < (p.toChannels .stereo).frames := by simpa using hf
  have hc0 : c = 0 := by
    have : c < Channels.mono.count := hc
    simp only [Channels.count] at this
    omega
  subst hc0
  rw [sample_toChannels_mono rfl hf'', sample_toChannels_stereo h hf' (by decide),
    sample_toChannels_stereo h hf' (by decide), mixDown_self]
  exact SampleFormat.quantize_of_carries (p.carries_sample f 0)

end Pcm

end LeanGtk.Audio
