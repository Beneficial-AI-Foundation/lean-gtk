import LeanGtk.Audio.Convert
import LeanGtk.Audio.Fast.Sample

/-!
# Fast format and channel conversion (Plan.md §4.15 M-1, §8.4, P-1)

`Pcm.convertFast` gives the bytes of `Pcm.convert` for every buffer, layout and format. A
module that imports this one gets it in compiled code (`@[csimp]`, `convert_eq_convertFast`).
`Pcm.toFormat` and `Pcm.toChannels` were compiled with the reference inside, so they have
their own twins (`toFormat_eq_toFormatFast`, `toChannels_eq_toChannelsFast`).

A buffer that already has the layout and the format is returned as it is. Otherwise one loop
reads, lays out and stores, with no list between.
-/

namespace LeanGtk.Audio

namespace Fast

/-- The bytes of a buffer in the layout `ch` and the format `fmt`. -/
def convertBytes (ch : Channels) (fmt : SampleFormat) (p : Pcm) : ByteArray :=
  let f := p.spec.format
  let src := p.bytes
  let out := ByteArray.emptyWithCapacity (p.frames * (ch.count * fmt.width))
  match p.spec.channels, ch with
  | .mono, .mono => build p.frames 0 out fun b i => push fmt b (read f src i)
  | .mono, .stereo => build p.frames 0 out fun b i =>
      let x := read f src i
      push fmt (push fmt b x) x
  | .stereo, .mono => build p.frames 0 out fun b i =>
      push fmt b (half (read f src (i + i) + read f src (i + i + 1)))
  | .stereo, .stereo => build p.frames 0 out fun b i =>
      push fmt (push fmt b (read f src (i + i))) (read f src (i + i + 1))

/-- `convertBytes` gives the bytes of the reference. -/
theorem convertBytes_eq (ch : Channels) (fmt : SampleFormat) (p : Pcm) :
    convertBytes ch fmt p = (p.convert ch fmt).bytes := by
  have hp : ∀ b k, push fmt b (read p.spec.format p.bytes k) =
      fmt.push b (p.spec.format.decodeAt p.bytes k) := fun b k => by
    rw [read_eq, push_eq _ _ (fits_of_inRange (decodeAt_inRange _ _ _))]
  unfold Pcm.convert convertBytes
  rw [ofFn_bytes_frames _ _ (p.frames * (ch.count * fmt.width))]
  unfold pushFrame Pcm.remix
  cases hc : p.spec.channels <;> cases ch
  · exact build_congr _ fun b i _ _ => by simp only [hp, sample_mono hc]
  · exact build_congr _ fun b i _ _ => by simp only [hp, sample_mono hc]
  · exact build_congr _ fun b i _ _ => by
      have h1 := decodeAt_inRange p.spec.format p.bytes (i + i)
      have h2 := decodeAt_inRange p.spec.format p.bytes (i + i + 1)
      unfold Sample.InRange at h1 h2
      simp only [read_eq, sample_left hc, sample_right hc, mixDown]
      rw [← Int64.ofInt_add, half_eq (by unfold Fits; omega),
        push_eq _ _ (by unfold Fits; omega)]
  · exact build_congr _ fun b i _ _ => by simp only [hp, sample_left hc, sample_right hc]

end Fast

namespace Pcm

open Fast

/-- `Pcm.convert`, fast: the buffer itself when nothing changes, otherwise one loop over the
frames. -/
def convertFast (ch : Channels) (fmt : SampleFormat) (p : Pcm) : Pcm :=
  if p.spec.channels = ch ∧ p.spec.format = fmt then p
  else ⟨{ rate := p.spec.rate, channels := ch, format := fmt }, convertBytes ch fmt p, by
    rw [convertBytes_eq]; exact (p.convert ch fmt).whole⟩

/-- P-1: the fast conversion is the reference, for every buffer, layout and format; compiled
code runs the fast one. -/
@[csimp] theorem convert_eq_convertFast : @convert = @convertFast := by
  funext ch fmt p
  unfold convertFast
  split
  · next h => rw [← h.1, ← h.2, convert_self]
  · exact Pcm.ext rfl (convertBytes_eq ch fmt p).symm

/-- `Pcm.toFormat` through the fast conversion. -/
def toFormatFast (fmt : SampleFormat) (p : Pcm) : Pcm := p.convertFast p.spec.channels fmt

/-- P-1: the fast format conversion is the reference. -/
@[csimp] theorem toFormat_eq_toFormatFast : @toFormat = @toFormatFast := by
  funext fmt p
  unfold toFormat toFormatFast
  rw [convert_eq_convertFast]

/-- `Pcm.toChannels` through the fast conversion. -/
def toChannelsFast (ch : Channels) (p : Pcm) : Pcm := p.convertFast ch p.spec.format

/-- P-1: the fast layout conversion is the reference. -/
@[csimp] theorem toChannels_eq_toChannelsFast : @toChannels = @toChannelsFast := by
  funext ch p
  unfold toChannels toChannelsFast
  rw [convert_eq_convertFast]

end Pcm

end LeanGtk.Audio
