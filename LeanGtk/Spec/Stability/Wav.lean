import LeanGtk.Audio.Wav

/-!
# Sound-file guarantees (Plan.md §4.15 M-4)

M-4 for the WAV decoder and the canonical encoder of `LeanGtk/Audio/Wav.lean`: the decoder is
bounded in what it accepts and in what it does, gives only bytes of the file, skips chunks it
does not know, and undoes the encoder. That it is total is its type: every byte array gives
an error or a clip.
-/

namespace LeanGtk.Spec
open Audio Audio.Wav

/-- PRIMARY SPEC
Sound files are bounded (M-4). For every set of limits and every byte array, a file of more
than `Limits.audioClip` bytes is refused with that limit, the size and the bound named, and
if the WAV decoder accepts a file, then the file has at most `Limits.audioClip` bytes, the
clip's data is at least 20 bytes shorter than the file, the clip's rate is between 8000 Hz
and `Limits.audioRate`, and its data is a whole number of frames: frames times channels times
bytes per sample. -/
def wav_decode_bounded : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (lim.audioClip < b.size →
      decode lim b = .error (.limitExceeded .audioClip b.size lim.audioClip)) ∧
    ∀ (clip : Pcm), decode lim b = .ok clip →
      b.size ≤ lim.audioClip ∧
      clip.bytes.size + 20 ≤ b.size ∧
      8000 ≤ clip.spec.rate ∧ clip.spec.rate ≤ lim.audioRate ∧
      clip.bytes.size = clip.frames * clip.spec.channels.count * clip.spec.format.width

/-- PRIMARY SPEC
Nothing is invented and nothing is cut off (M-4). If the WAV decoder accepts a file, there is
an offset such that the clip's bytes are exactly the file's bytes from that offset on, all of
them inside the file, and the eight bytes just before the offset are the header of a data
chunk: the letters `data`, then the size of the clip's bytes as a 32-bit number, low byte
first. So a chunk that announces more bytes than the file has, or a number of bytes that is
not a whole number of frames, is never accepted in shortened form. -/
def wav_clip_is_a_data_chunk : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (clip : Pcm), decode lim b = .ok clip →
    ∃ offset : Nat, 20 ≤ offset ∧ offset + clip.bytes.size ≤ b.size ∧
      clip.bytes = b.extract offset (offset + clip.bytes.size) ∧
      ∃ s0 s1 s2 s3 : UInt8,
        b.extract (offset - 8) (offset - 8 + 8) =
          ⟨#[0x64, 0x61, 0x74, 0x61, s0, s1, s2, s3]⟩ ∧
        clip.bytes.size =
          s0.toNat + 256 * s1.toNat + 65536 * s2.toNat + 16777216 * s3.toNat

/-- PRIMARY SPEC
Decoding does bounded work (M-4). `decodeCounted` is the WAV decoder with a counter of the
chunks it reads inside the file. For every byte array, hostile or not, it gives the result of
the decoder, and it reads at most one chunk for every eight bytes of the file. -/
def wav_decode_work_bounded : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (decodeCounted lim b).1 = decode lim b ∧ (decodeCounted lim b).2 ≤ b.size / 8

/-- PRIMARY SPEC
Unknown chunks are skipped (M-4). `riff chunks` is the WAVE file made of the given chunks,
each with its name, its size, its bytes and a pad byte after an odd size. Take any list of
chunks and insert one more at any place, with any content and any name other than `fmt ` and
`data`. If the longer file is within `Limits.audioClip` and its size fits the 32-bit field of
the format, the WAV decoder accepts it exactly when it accepts the file without that chunk,
and gives the same clip. -/
def wav_unknown_chunks_skipped : Prop :=
  ∀ (lim : Limits) (before after : List Chunk) (extra : Chunk) (clip : Pcm),
    extra.id ≠ fmtId → extra.id ≠ dataId →
    (riff (before ++ extra :: after)).size ≤ lim.audioClip →
    (riff (before ++ extra :: after)).size - 8 < 2 ^ 32 →
    (decode lim (riff (before ++ extra :: after)) = .ok clip ↔
      decode lim (riff (before ++ after)) = .ok clip)

/-- PRIMARY SPEC
Decoding undoes encoding (M-4). For every set of limits and every clip, whatever the WAV
encoder writes, the decoder accepts under the same limits and gives back the same clip:
rate, channels, format and bytes. The encoder succeeds exactly when the clip's rate is
between 8000 Hz and `Limits.audioRate`, the file (44 bytes, the clip's bytes, and one pad byte
if their number is odd) is at most `Limits.audioClip` bytes, and the file size less 8 and the
number of bytes per second are below 2 to the 32. The file has exactly that size and holds the
clip's bytes unchanged from byte 44 on. -/
def wav_roundtrip : Prop :=
  ∀ (lim : Limits) (clip : Pcm),
    ((∃ b, encode lim clip = .ok b) ↔
      8000 ≤ clip.spec.rate ∧ clip.spec.rate ≤ lim.audioRate ∧
      44 + clip.bytes.size + clip.bytes.size % 2 ≤ lim.audioClip ∧
      44 + clip.bytes.size + clip.bytes.size % 2 - 8 < 2 ^ 32 ∧
      clip.spec.rate * (clip.spec.channels.count * clip.spec.format.width) < 2 ^ 32) ∧
    ∀ (b : ByteArray), encode lim clip = .ok b →
      decode lim b = .ok clip ∧
      b.size = 44 + clip.bytes.size + clip.bytes.size % 2 ∧
      b.extract 44 (44 + clip.bytes.size) = clip.bytes

/-- SECONDARY SPEC
The canonical file (M-4). What the WAV encoder writes is the WAVE file with exactly two
chunks: the format chunk of the clip's rate, channels and format, then the data chunk with the
clip's bytes. -/
def wav_canonical_layout : Prop :=
  ∀ (lim : Limits) (clip : Pcm) (b : ByteArray), encode lim clip = .ok b →
    b = riff [formatChunk clip.spec, ⟨dataId, clip.bytes⟩]

end LeanGtk.Spec
