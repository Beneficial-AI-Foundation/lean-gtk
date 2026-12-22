import LeanGtk.Audio.Fast.All

/-!
# Fast sound kernels (Plan.md §8.4, P-1; §4.15 M-1, M-2, M-3)

`Audio/Fast/` holds a fast twin beside each simple sound operation. The simple operations are
the ones the statements of M-1 to M-3 talk about, and each statement here says that a twin
returns the same buffer, bytes and format, for **every** input. The twins work in 64-bit
words; a gain, a ratio or a state may be any number, so the statements also cover the inputs
that do not fit.

Compiled code uses a twin through `@[csimp]` in the modules that import `Audio/Fast/All.lean`.
-/

namespace LeanGtk.Spec

open LeanGtk.Audio

/-- PRIMARY SPEC
The fast conversion gives exactly the bytes of the reference (P-1, for M-1): for every buffer,
every target layout (mono, stereo) and every target sample format (unsigned 8-bit, signed
16-bit), converting with the fast kernel returns the same buffer as the reference conversion;
so do the conversions of the format alone and of the layout alone. -/
def fast_convert_eq_reference : Prop :=
  (∀ (p : Pcm) (ch : Channels) (fmt : SampleFormat), p.convertFast ch fmt = p.convert ch fmt) ∧
    (∀ (p : Pcm) (fmt : SampleFormat), p.toFormatFast fmt = p.toFormat fmt) ∧
    ∀ (p : Pcm) (ch : Channels), p.toChannelsFast ch = p.toChannels ch

/-- PRIMARY SPEC
The fast gain gives exactly the bytes of the reference (P-1, for M-2): for every buffer and
every gain, however large, the fast kernel returns the same buffer as the reference, which
takes `⌊sample · gain / 65536⌋`, saturated once, for each sample. -/
def fast_gain_eq_reference : Prop :=
  ∀ (p : Pcm) (g : Nat), p.gainFast g = p.gain g

/-- PRIMARY SPEC
The fast fade gives exactly the bytes of the reference (P-1, for M-2): for every fade (any two
gains, any length, zero included), every position in it and every chunk, the fast kernel
returns the same buffer as the reference. -/
def fast_fade_eq_reference : Prop :=
  ∀ (φ : Fade) (pos : Nat) (p : Pcm), p.fadeFast φ pos = p.fade φ pos

/-- PRIMARY SPEC
The fast mix gives exactly the bytes of the reference (P-1, for M-2): for every number of
frames and every list of voices of one stream format, whatever their lengths and gains, the
fast kernel, which drops a voice when it has ended, returns the same buffer as the reference,
which adds all voices for every sample; so does the mix as long as the longest voice. -/
def fast_mix_eq_reference : Prop :=
  ∀ (s : Audio.Spec) (vs : List MixVoice) (h : ∀ v ∈ vs, v.pcm.spec = s),
    (∀ n : Nat, Pcm.mixFramesFast s n vs h = Pcm.mixFrames s n vs h) ∧
      Pcm.mixFast s vs h = Pcm.mix s vs h

/-- PRIMARY SPEC
The fast resampler gives exactly the bytes and the state of the reference (P-1, for M-3): for
every ratio, every state between chunks (also one that no stream reaches) and every chunk, the
fast kernel returns the same output buffer and the same next state as the reference; and
resampling a whole buffer to a rate gives the same buffer or the same error. -/
def fast_resample_eq_reference : Prop :=
  (∀ (r : Ratio) (rate : Nat) (s : Resample.State) (p : Pcm),
      p.resampleChunkFast r rate s = p.resampleChunk r rate s) ∧
    ∀ (lim : Limits) (kind : LimitKind) (rate : Nat) (p : Pcm),
      p.resampleFast lim kind rate = p.resample lim kind rate

/-- SECONDARY SPEC
A gain needs no more than 32 bits (P-1, range of the fast gain and fade): a gain above `2^31`,
which is 32768 times unity, changes every sample, and every other number, exactly as `2^31`
does, because everything but 0 saturates. So the kernels cap the gain and their 64-bit
products are exact. -/
def fast_gain_cap : Prop :=
  ∀ (g : Nat) (x : Int), 2 ^ 31 ≤ g → applyGain g x = applyGain (2 ^ 31) x

/-- SECONDARY SPEC
A resampled stream never leaves the fast path (P-1, for M-3): when both parts of the ratio are
at most `2^31`, then after any chunks of one format from the start of the stream, the state is
in the range in which the 64-bit kernel runs on the next chunk. -/
def fast_resample_stream_stays_fast : Prop :=
  ∀ (r : Ratio) (rate : Nat), r.num ≤ 2 ^ 31 → r.den ≤ 2 ^ 31 →
    ∀ (s : Audio.Spec) (chunks : List Pcm), (∀ q ∈ chunks, q.spec = s) →
      ∀ p : Pcm, p.spec = s →
        Fast.Ready r (chunks.foldl (fun state q => (q.resampleChunk r rate state).1) {}) p

end LeanGtk.Spec
