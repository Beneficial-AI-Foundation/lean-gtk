import LeanGtk.Audio.Pcm
import LeanGtk.Audio.Convert

/-!
# PCM buffers, the sample codec and conversions (Plan.md §4.15, M-1)

Statements for the two middle sentences of M-1: "Decoding then encoding a sample is the
identity for each format. Widening a format and narrowing back is the identity; mono →
stereo → mono is the identity." The first and the last sentence of M-1 are in
`Spec/Correctness/AudioFormat.lean`.

Conventions used below. Inside the toolkit a *sample* is an integer from −32768 to 32767. A
*frame* is one sample per channel; a buffer (`Audio.Pcm`) holds a stream format, interleaved
bytes and the proof that the bytes are whole frames. `p.samples` lists the samples of a
buffer frame by frame and, within a frame, channel by channel (stereo: left, then right);
`p.sample f c` is the sample of frame `f` and channel `c`. Unsigned 8-bit stores the sample
`(b − 128) × 256` as the byte `b`; signed 16-bit stores a sample as its low byte, then its
high byte, in two's complement. Integer division rounds towards −∞. The statements write
the range and the rounding in full; in the code they are `Audio.Sample.InRange`,
`Audio.Sample.clamp`, `Audio.SampleFormat.quantize` and `Audio.mixDown`.
-/

namespace LeanGtk.Spec

open LeanGtk

/-! ## The sample codec -/

/-- PRIMARY SPEC
For unsigned 8-bit sound, decoding then encoding is the identity on every byte, so no byte
pattern is lost. The byte b stands for the sample (b − 128) × 256, which is in range.
Encoding then decoding a sample in range rounds it down to a multiple of 256, so it is the
identity on every sample the format can carry (M-1). -/
def pcm_u8_sample_round_trip : Prop :=
  (∀ b : UInt8,
      Audio.Sample.decodeU8 b = ((b.toNat : Int) - 128) * 256 ∧
      (-32768 ≤ Audio.Sample.decodeU8 b ∧ Audio.Sample.decodeU8 b ≤ 32767) ∧
      Audio.Sample.encodeU8 (Audio.Sample.decodeU8 b) = b) ∧
    (∀ x : Int, -32768 ≤ x → x ≤ 32767 →
      Audio.Sample.decodeU8 (Audio.Sample.encodeU8 x) = x / 256 * 256 ∧
      (x % 256 = 0 → Audio.Sample.decodeU8 (Audio.Sample.encodeU8 x) = x))

/-- PRIMARY SPEC
For signed 16-bit little-endian sound, decoding then encoding is the identity on every pair
of bytes, and encoding then decoding is the identity on every sample in range. The decoded
sample is the two's complement number whose low byte comes first: it is in range and differs
from low + 256 × high by a multiple of 65536 (M-1). -/
def pcm_s16le_sample_round_trip : Prop :=
  (∀ lo hi : UInt8,
      Audio.Sample.encodeS16Lo (Audio.Sample.decodeS16 lo hi) = lo ∧
      Audio.Sample.encodeS16Hi (Audio.Sample.decodeS16 lo hi) = hi ∧
      (-32768 ≤ Audio.Sample.decodeS16 lo hi ∧ Audio.Sample.decodeS16 lo hi ≤ 32767) ∧
      (Audio.Sample.decodeS16 lo hi - ((lo.toNat : Int) + 256 * (hi.toNat : Int))) % 65536 = 0) ∧
    (∀ x : Int, -32768 ≤ x → x ≤ 32767 →
      Audio.Sample.decodeS16 (Audio.Sample.encodeS16Lo x) (Audio.Sample.encodeS16Hi x) = x)

/-- PRIMARY SPEC
Encoding never wraps. A value out of range is saturated to the nearest end of the range
before it is stored, in both formats; unsigned 8-bit then drops the low byte, which rounds
the sample down to a multiple of 256. So encoding any list of integers and decoding the
result gives each value saturated and, for unsigned 8-bit, rounded down (M-1). -/
def pcm_encoding_saturates : Prop :=
  (∀ x : Int, Audio.SampleFormat.s16le.quantize x = max (-32768) (min 32767 x)) ∧
    (∀ x : Int, Audio.SampleFormat.u8.quantize x = max (-32768) (min 32767 x) / 256 * 256) ∧
    ∀ (s : Audio.Spec) (xs : List Int) (h : xs.length % s.channels.count = 0),
      (Audio.Pcm.ofSamples s xs h).samples = xs.map s.format.quantize

/-! ## Buffers -/

/-- PRIMARY SPEC
Every buffer has exactly frames × channels × bytes-per-sample bytes and frames × channels
samples, and every one of its samples is in the range −32768 to 32767, whatever its bytes
are (M-1). -/
def pcm_buffer_sizes_and_range : Prop :=
  ∀ p : Audio.Pcm,
    p.bytes.size = p.frames * p.spec.channels.count * p.spec.format.width ∧
      p.samples.length = p.frames * p.spec.channels.count ∧
      ∀ x ∈ p.samples, -32768 ≤ x ∧ x ≤ 32767

/-- PRIMARY SPEC
Decoding then encoding is the identity on buffers: the samples of any buffer, encoded again
in the same format, give back the same buffer byte for byte. So two buffers of the same
format with the same samples are the same buffer, in both formats and both layouts (M-1). -/
def pcm_decode_then_encode_is_identity : Prop :=
  (∀ (p : Audio.Pcm) (h : p.samples.length % p.spec.channels.count = 0),
      Audio.Pcm.ofSamples p.spec p.samples h = p) ∧
    ∀ p q : Audio.Pcm, p.spec = q.spec → p.samples = q.samples → p = q

/-- PRIMARY SPEC
Encoding then decoding is the identity on every list of samples the format can carry: any
whole number of frames of samples in range for signed 16-bit, and of multiples of 256 in
range for unsigned 8-bit. The buffer has the given format and one frame for every
`channels` samples (M-1). -/
def pcm_encode_then_decode_is_identity : Prop :=
  ∀ (s : Audio.Spec) (xs : List Int) (h : xs.length % s.channels.count = 0),
    (∀ x ∈ xs, (-32768 ≤ x ∧ x ≤ 32767) ∧ (s.format = .u8 → x % 256 = 0)) →
      (Audio.Pcm.ofSamples s xs h).samples = xs ∧
      (Audio.Pcm.ofSamples s xs h).spec = s ∧
      (Audio.Pcm.ofSamples s xs h).frames = xs.length / s.channels.count

/-- PRIMARY SPEC
The bytes of a buffer are its samples in order, frame by frame and channel by channel: one
byte per sample for unsigned 8-bit, and the low byte then the high byte of each sample for
signed 16-bit (M-1). -/
def pcm_byte_layout : Prop :=
  (∀ p : Audio.Pcm, p.bytes.data.toList = p.spec.format.encodeList p.samples) ∧
    (∀ f : Audio.SampleFormat, f.encodeList [] = []) ∧
    (∀ (x : Int) (xs : List Int),
      Audio.SampleFormat.u8.encodeList (x :: xs) =
        Audio.Sample.encodeU8 x :: Audio.SampleFormat.u8.encodeList xs) ∧
    (∀ (x : Int) (xs : List Int),
      Audio.SampleFormat.s16le.encodeList (x :: xs) =
        Audio.Sample.encodeS16Lo x :: Audio.Sample.encodeS16Hi x ::
          Audio.SampleFormat.s16le.encodeList xs)

/-- SECONDARY SPEC
The sample of frame f and channel c of a buffer is element f × channels + c of its samples,
and it is in range; a frame or a channel that is not there reads as 0 (M-1). -/
def pcm_sample_access : Prop :=
  ∀ (p : Audio.Pcm) (f c : Nat),
    (c < p.spec.channels.count →
        p.sample f c = p.samples.getD (f * p.spec.channels.count + c) 0) ∧
      (p.spec.channels.count ≤ c → p.sample f c = 0) ∧
      (p.frames ≤ f → p.sample f c = 0) ∧
      (-32768 ≤ p.sample f c ∧ p.sample f c ≤ 32767)

/-- PRIMARY SPEC
Bytes from outside become a buffer only when they are a whole number of frames and within
the limit the caller names, and then the buffer holds exactly those bytes. A size above the
limit is refused with a limit error that names the limit, the size and the bound; a partial
frame is refused with an error that gives the offset where the partial frame starts. Nothing
is truncated or padded (M-1). -/
def pcm_checked_constructor : Prop :=
  ∀ (lim : Limits) (kind : LimitKind) (s : Audio.Spec) (b : ByteArray),
    (∀ p : Audio.Pcm,
        Audio.Pcm.ofBytes lim kind s b = .ok p ↔
          b.size ≤ lim.get kind ∧ s.WholeFrames b.size ∧ p.spec = s ∧ p.bytes = b) ∧
      (lim.get kind < b.size →
        Audio.Pcm.ofBytes lim kind s b = .error (.limitExceeded kind b.size (lim.get kind))) ∧
      (b.size ≤ lim.get kind → ¬ s.WholeFrames b.size →
        ∃ what, Audio.Pcm.ofBytes lim kind s b =
          .error (.malformed "pcm" (s.bytesOfFrames (s.framesOfBytes b.size)) what))

/-- PRIMARY SPEC
Appending two buffers of the same format appends their frames and their samples. Cutting a
buffer at any frame loses nothing: the first n frames followed by the rest are the buffer
again, and a slice holds exactly the samples of its frames (M-1). -/
def pcm_append_and_slices : Prop :=
  (∀ (p q : Audio.Pcm) (h : q.spec = p.spec),
      (p.append q h).spec = p.spec ∧
      (p.append q h).frames = p.frames + q.frames ∧
      (p.append q h).samples = p.samples ++ q.samples) ∧
    (∀ (p : Audio.Pcm) (n : Nat),
      (p.take n).frames = min n p.frames ∧
      (p.drop n).frames = p.frames - n ∧
      (p.take n).samples = p.samples.take (n * p.spec.channels.count) ∧
      (p.drop n).samples = p.samples.drop (n * p.spec.channels.count) ∧
      ∀ h : (p.drop n).spec = (p.take n).spec, (p.take n).append (p.drop n) h = p) ∧
    (∀ (p : Audio.Pcm) (start stop : Nat),
      (p.extract start stop).spec = p.spec ∧
      (p.extract start stop).frames = min stop p.frames - start ∧
      (p.extract start stop).samples =
        (p.samples.drop (start * p.spec.channels.count)).take
          ((stop - start) * p.spec.channels.count))

/-- PRIMARY SPEC
Silence of n frames has n frames, every sample is 0, and every byte is 128 for unsigned
8-bit and 0 for signed 16-bit. The empty buffer has no frames and no samples (M-1). -/
def pcm_silence : Prop :=
  ∀ (s : Audio.Spec) (n : Nat),
    (Audio.Pcm.silence s n).spec = s ∧
      (Audio.Pcm.silence s n).frames = n ∧
      (Audio.Pcm.silence s n).samples = List.replicate (n * s.channels.count) 0 ∧
      (Audio.Pcm.silence s n).bytes.data.toList =
        List.replicate (n * s.channels.count * s.format.width)
          (match s.format with | .u8 => 128 | .s16le => 0) ∧
      (Audio.Pcm.empty s).frames = 0 ∧ (Audio.Pcm.empty s).samples = []

/-- SECONDARY SPEC
A buffer built from a function of frame and channel has the asked number of frames, and
each of its samples is the function's value, saturated and stored in the buffer's format.
Applying a function to every sample keeps the format and the frame count, and a function
that fixes every sample of a buffer leaves the buffer unchanged bit for bit (M-1). -/
def pcm_tabulate_and_map : Prop :=
  (∀ (s : Audio.Spec) (n : Nat) (g : Nat → Nat → Int),
      (Audio.Pcm.ofFn s n g).spec = s ∧ (Audio.Pcm.ofFn s n g).frames = n ∧
      ∀ f c : Nat, f < n → c < s.channels.count →
        (Audio.Pcm.ofFn s n g).sample f c = s.format.quantize (g f c)) ∧
    ∀ (g : Int → Int) (p : Audio.Pcm),
      (p.map g).spec = p.spec ∧ (p.map g).frames = p.frames ∧
      (p.map g).samples = p.samples.map (fun x => p.spec.format.quantize (g x)) ∧
      ((∀ x ∈ p.samples, g x = x) → p.map g = p)

/-! ## Conversions -/

/-- PRIMARY SPEC
Converting a buffer to any channel layout and sample format keeps its rate and its number
of frames, and the result has exactly frames × channels × bytes-per-sample bytes of the new
format (M-1). -/
def pcm_convert_keeps_frames : Prop :=
  ∀ (ch : Audio.Channels) (fmt : Audio.SampleFormat) (p : Audio.Pcm),
    (p.convert ch fmt).spec = { rate := p.spec.rate, channels := ch, format := fmt } ∧
      (p.convert ch fmt).frames = p.frames ∧
      (p.convert ch fmt).bytes.size = p.frames * ch.count * fmt.width

/-- PRIMARY SPEC
Converting a buffer to the layout and the format it already has is the identity, byte for
byte (M-1). -/
def pcm_convert_same_is_identity : Prop :=
  ∀ p : Audio.Pcm,
    p.convert p.spec.channels p.spec.format = p ∧ p.toFormat p.spec.format = p ∧
      p.toChannels p.spec.channels = p

/-- PRIMARY SPEC
Widening a format and narrowing back is the identity: an unsigned 8-bit buffer converted to
signed 16-bit and back is the same buffer, byte for byte. Widening is exact, since the
samples do not change, and any buffer widened to signed 16-bit and converted back to its
own format is itself (M-1). -/
def pcm_widen_then_narrow_is_identity : Prop :=
  (∀ p : Audio.Pcm, p.spec.format = .u8 → (p.toFormat .s16le).toFormat .u8 = p) ∧
    (∀ p : Audio.Pcm, (p.toFormat .s16le).samples = p.samples) ∧
    (∀ p : Audio.Pcm, (p.toFormat .s16le).toFormat p.spec.format = p)

/-- PRIMARY SPEC
Narrowing signed 16-bit to unsigned 8-bit and widening back loses only the low byte: every
sample is rounded down to a multiple of 256, so it moves down by less than 256. It is the
identity on a buffer whose samples are all multiples of 256, which is every buffer that
came from unsigned 8-bit (M-1). -/
def pcm_narrow_then_widen_drops_low_byte : Prop :=
  (∀ p : Audio.Pcm,
      ((p.toFormat .u8).toFormat .s16le).samples = p.samples.map (fun x => x / 256 * 256)) ∧
    (∀ x : Int, x / 256 * 256 ≤ x ∧ x < x / 256 * 256 + 256 ∧ (x / 256 * 256) % 256 = 0) ∧
    (∀ p : Audio.Pcm, p.spec.format = .s16le → (∀ x ∈ p.samples, x % 256 = 0) →
      (p.toFormat .u8).toFormat .s16le = p) ∧
    (∀ q : Audio.Pcm, q.spec.format = .u8 →
      ((q.toFormat .s16le).toFormat .u8).toFormat .s16le = q.toFormat .s16le)

/-- PRIMARY SPEC
Mono to stereo to mono is the identity on every mono buffer, byte for byte. Mono to stereo
copies each sample unchanged to the left and to the right channel (M-1). -/
def pcm_mono_stereo_mono_is_identity : Prop :=
  (∀ p : Audio.Pcm, p.spec.channels = .mono →
      (p.toChannels .stereo).toChannels .mono = p) ∧
    ∀ (p : Audio.Pcm) (f c : Nat), p.spec.channels = .mono → f < p.frames → c < 2 →
      (p.toChannels .stereo).sample f c = p.sample f 0

/-- PRIMARY SPEC
Stereo to mono gives, for each frame, the average of the left and the right sample rounded
down: ⌊(left + right) / 2⌋. It is exact when left + right is even, lies between the two
samples and so stays in range without saturation. Signed 16-bit stores exactly that value;
unsigned 8-bit stores it rounded down to a multiple of 256 (M-1). -/
def pcm_stereo_to_mono_is_floor_average : Prop :=
  (∀ (p : Audio.Pcm) (f : Nat), p.spec.channels = .stereo → f < p.frames →
      (p.spec.format = .s16le →
        (p.toChannels .mono).sample f 0 = (p.sample f 0 + p.sample f 1) / 2) ∧
      (p.spec.format = .u8 →
        (p.toChannels .mono).sample f 0 = (p.sample f 0 + p.sample f 1) / 2 / 256 * 256)) ∧
    ∀ l r : Int,
      (2 * ((l + r) / 2) ≤ l + r ∧ l + r < 2 * ((l + r) / 2) + 2) ∧
      ((l + r) % 2 = 0 → 2 * ((l + r) / 2) = l + r) ∧
      (min l r ≤ (l + r) / 2 ∧ (l + r) / 2 ≤ max l r) ∧
      (-32768 ≤ l → l ≤ 32767 → -32768 ≤ r → r ≤ 32767 →
        -32768 ≤ (l + r) / 2 ∧ (l + r) / 2 ≤ 32767)

/-- PRIMARY SPEC
Conversion does not depend on how a stream is cut into chunks: converting two buffers one
after the other gives the same bytes as converting them appended. Silence converts to
silence of the same number of frames (M-1). -/
def pcm_convert_commutes_with_append : Prop :=
  (∀ (ch : Audio.Channels) (fmt : Audio.SampleFormat) (p q : Audio.Pcm) (h : q.spec = p.spec)
      (h' : (q.convert ch fmt).spec = (p.convert ch fmt).spec),
      (p.append q h).convert ch fmt = (p.convert ch fmt).append (q.convert ch fmt) h') ∧
    ∀ (ch : Audio.Channels) (fmt : Audio.SampleFormat) (s : Audio.Spec) (n : Nat),
      (Audio.Pcm.silence s n).convert ch fmt =
        Audio.Pcm.silence { rate := s.rate, channels := ch, format := fmt } n

end LeanGtk.Spec
