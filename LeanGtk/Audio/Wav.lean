import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Audio.Pcm

/-!
# WAV files: bounded decoder and canonical encoder (Plan.md §4.15 M-4, §3.4, §5.10)

A sound file is untrusted. `Wav.decode` turns the bytes of a RIFF/WAVE file into an
`Audio.Pcm` or an error; `Wav.encode` writes the one canonical file of a `Pcm`, and
`decode lim` gives the clip back from it. Every read goes through the bounded cursor
`Bytes.Reader`.

**The container.** A chunk is a four-byte name, a little-endian 32-bit size, that many bytes
of body, and a pad byte when the size is odd. The file is one chunk named `RIFF`, whose body
is the word `WAVE` followed by chunks. `readChunk` reads both levels. A chunk body is a
window of the file (`Reader.sub`), never a copy: the only copy `decode` makes is the sample
data, once, after every check has passed. Each step of `walk` consumes at least eight bytes
(`readChunk_remaining`), so a file of `n` bytes costs at most `n / 8` steps
(`decodeCounted_snd`), each of bounded work.

**What is accepted.** PCM (format tag 1), one or two channels, unsigned 8-bit or signed
16-bit little-endian samples, at a rate `Spec.check` accepts. The extensible tag `0xFFFE` is
accepted when its sub-format is PCM and its valid bits equal its container bits; its speaker
mask is ignored.

**Doubtful files.** Nothing is truncated or guessed.

| File | Result |
|---|---|
| larger than `Limits.audioClip` | `limitExceeded`, from the size alone |
| RIFF size larger than the file (cut short, or a streaming writer's `0xFFFFFFFF`) | malformed |
| RIFF size smaller than the file (trailing bytes, or the `0` of a streaming writer) | malformed |
| a chunk that runs past the end of its container | malformed |
| 1 to 7 bytes left where a chunk should start | malformed |
| pad byte missing at the very end, or present but not counted in the RIFF size | accepted |
| pad byte that is not zero | accepted, the byte is ignored |
| chunks with other names, anywhere after `WAVE` | skipped, body not examined |
| second format chunk or second data chunk | malformed |
| data chunk before the format chunk, or either one missing | malformed |
| data that is not a whole number of frames | malformed |
| data size zero | a clip with no frames |
| format chunk longer than its fields | accepted, the extra bytes are ignored |
| block size or byte rate that disagrees with the other fields | malformed |
| other encodings, layouts or widths | unsupported |

**The reference layout.** `Chunk.bytes` and `riff` write a container from a list of chunks.
They are the specification side: `encode` is `riff` of a format chunk and a data chunk
(`layout_eq_riff`), and `decode_riff` says what `decode` does on any such file, from which
the round trip and the skipping of unknown chunks follow.
-/

namespace LeanGtk.Audio.Wav

open Bytes

/-! ## Names and errors -/

/-- The name `RIFF` of the outer chunk, as a big-endian word. -/
def riffId : UInt32 := 0x52494646

/-- The word `WAVE` that starts the body of the outer chunk. -/
def waveId : UInt32 := 0x57415645

/-- The name `fmt ` (with a space) of the format chunk. -/
def fmtId : UInt32 := 0x666D7420

/-- The name `data` of the chunk that holds the samples. -/
def dataId : UInt32 := 0x64617461

/-- Malformed sound file at the given byte offset. -/
def bad (offset : Nat) (message : String) : Error := .malformed "wav" offset message

/-! ## The container -/

/-- A chunk found in a file: its name, the window of its body, and the reader after it. -/
structure Entry where
  /-- The four-byte name, as a big-endian word. -/
  id : UInt32
  /-- The body: a window of the file, not a copy. -/
  body : Reader
  /-- What follows the chunk and its pad byte. -/
  next : Reader

/-- Reads one chunk: name, size, body, and the pad byte after an odd size if there is one.
A size that runs past the window is an error. -/
def readChunk (r : Reader) : Result Entry :=
  match r.u32be with
  | .error e => .error e
  | .ok (id, r1) =>
    match r1.u32le with
    | .error e => .error e
    | .ok (n, r2) =>
      if h : r2.pos + n.toNat ≤ r2.stop then
        let after := r2.advance n.toNat h
        .ok ⟨id, r2.sub n.toNat h,
          after.advance (min (n.toNat % 2) after.remaining) (by
            have := after.pos_le_stop
            unfold Reader.remaining
            omega)⟩
      else .error (bad r.pos s!"chunk of {n} bytes, but only {r2.remaining} follow")

/-- A chunk takes at least its eight header bytes, so the walk makes progress. -/
theorem readChunk_remaining {r : Reader} {e : Entry} (h : readChunk r = .ok e) :
    e.next.remaining + 8 ≤ r.remaining := by
  unfold readChunk at h
  split at h
  · cases h
  rename_i id r1 h1
  split at h
  · cases h
  rename_i n r2 h2
  split at h
  · cases h
    have a := (Reader.u32be_step h1).remaining
    have b := (Reader.u32le_step h2).remaining
    simp only [Reader.advance, Reader.remaining] at *
    omega
  · cases h

/-! ## The format chunk -/

/-- The fields every format chunk starts with (16 bytes). -/
structure Fields where
  /-- The encoding: 1 is PCM, `0xFFFE` is extensible. -/
  tag : UInt16
  /-- Samples per frame. -/
  channels : UInt16
  /-- Frames per second. -/
  rate : UInt32
  /-- Bytes per second. -/
  byteRate : UInt32
  /-- Bytes per frame. -/
  blockAlign : UInt16
  /-- Bits per sample. -/
  bits : UInt16
  deriving DecidableEq, Repr

/-- Reads the 16 bytes of `Fields`. -/
def readFields : Decoder Fields := do
  let tag ← Reader.u16le
  let channels ← Reader.u16le
  let rate ← Reader.u32le
  let byteRate ← Reader.u32le
  let blockAlign ← Reader.u16le
  let bits ← Reader.u16le
  return { tag, channels, rate, byteRate, blockAlign, bits }

/-- The 24 bytes the extensible tag adds. -/
structure Extension where
  /-- Bytes of extension that follow this field: at least 22. -/
  extra : UInt16
  /-- Meaningful bits in each sample. -/
  validBits : UInt16
  /-- Which speakers the channels are for (ignored). -/
  mask : UInt32
  /-- The sub-format identifier, as four big-endian words. -/
  sub0 : UInt32
  /-- Second word of the sub-format. -/
  sub1 : UInt32
  /-- Third word of the sub-format. -/
  sub2 : UInt32
  /-- Fourth word of the sub-format. -/
  sub3 : UInt32
  deriving DecidableEq, Repr

/-- Reads the 24 bytes of `Extension`. -/
def readExtension : Decoder Extension := do
  let extra ← Reader.u16le
  let validBits ← Reader.u16le
  let mask ← Reader.u32le
  let sub0 ← Reader.u32be
  let sub1 ← Reader.u32be
  let sub2 ← Reader.u32be
  let sub3 ← Reader.u32be
  return { extra, validBits, mask, sub0, sub1, sub2, sub3 }

/-- The sub-format is PCM: the identifier `00000001-0000-0010-8000-00AA00389B71`. -/
def Extension.isPcm (x : Extension) : Bool :=
  x.sub0 == 0x01000000 && x.sub1 == 0x00001000 && x.sub2 == 0x800000AA && x.sub3 == 0x00389B71

/-- The layout with this many channels, if it is in scope. -/
def layoutOf (channels : UInt16) : Option Channels :=
  if channels = 1 then some .mono else if channels = 2 then some .stereo else none

/-- The PCM encoding with this many bits, if it is in scope. -/
def formatOf (bits : UInt16) : Option SampleFormat :=
  if bits = 8 then some .u8 else if bits = 16 then some .s16le else none

/-- The stream format the fields describe. The redundant fields must agree with the others,
and the rate must pass `Spec.check`. `offset` is where the chunk body starts, for errors. -/
def Fields.spec (f : Fields) (lim : Limits) (offset : Nat) : Result Spec :=
  match layoutOf f.channels, formatOf f.bits with
  | some channels, some format =>
    let s : Spec := { rate := f.rate.toNat, channels, format }
    if f.blockAlign.toNat ≠ s.frameBytes then
      .error (bad (offset + 12) s!"block of {f.blockAlign} bytes, but a frame is {s.frameBytes}")
    else if f.byteRate.toNat ≠ s.rate * s.frameBytes then
      .error (bad (offset + 8) "the byte rate is not the sample rate times the frame size")
    else s.check lim
  | _, _ => .error (.unsupported s!"wav: {f.channels} channels of {f.bits} bits")

/-- Reads the body of a format chunk. -/
def readFormat (lim : Limits) (body : Reader) : Result Spec :=
  match readFields body with
  | .error e => .error e
  | .ok (f, rest) =>
    if f.tag = 1 then f.spec lim body.pos
    else if f.tag = 0xFFFE then
      match readExtension rest with
      | .error e => .error e
      | .ok (x, _) =>
        if x.extra < 22 then .error (bad rest.pos "extensible format with a short extension")
        else if ¬ x.isPcm then .error (.unsupported "wav: extensible format that is not PCM")
        else if x.validBits ≠ f.bits then
          .error (.unsupported s!"wav: {x.validBits} valid bits in {f.bits}")
        else f.spec lim body.pos
    else .error (.unsupported s!"wav: format tag {f.tag} is not PCM")

/-! ## The walk over the chunks -/

/-- What the walk has found so far. The order of the constructors is the order the file must
have. -/
inductive State where
  /-- No format chunk yet. -/
  | start
  /-- The format chunk, and no data chunk yet. -/
  | format (s : Spec)
  /-- Both. The data is a window of the file and a whole number of frames. -/
  | data (s : Spec) (body : Reader) (whole : s.WholeFrames body.remaining)

/-- Takes one chunk into account. A chunk with an unknown name changes nothing. -/
def step (lim : Limits) (st : State) (id : UInt32) (body : Reader) : Result State :=
  if id = fmtId then
    match st with
    | .start =>
      match readFormat lim body with
      | .error e => .error e
      | .ok s => .ok (.format s)
    | _ => .error (bad body.pos "second format chunk")
  else if id = dataId then
    match st with
    | .start => .error (bad body.pos "data chunk before the format chunk")
    | .format s =>
      if h : s.WholeFrames body.remaining then .ok (.data s body h)
      else .error (bad body.pos
        s!"{body.remaining} bytes of data are not whole frames of {s.frameBytes} bytes")
    | .data .. => .error (bad body.pos "second data chunk")
  else .ok st

/-- Reads chunks up to the end of the window. -/
def walk (lim : Limits) (r : Reader) (st : State) : Result State :=
  if r.remaining = 0 then .ok st
  else match _h : readChunk r with
    | .error e => .error e
    | .ok e =>
      match step lim st e.id e.body with
      | .error e => .error e
      | .ok st' => walk lim e.next st'
termination_by r.remaining
decreasing_by
  have := readChunk_remaining _h
  omega

/-- `walk`, also counting the chunks it reads, starting from `n`. For the work bound only. -/
def walkCounted (lim : Limits) (r : Reader) (st : State) (n : Nat) : Result State × Nat :=
  if r.remaining = 0 then (.ok st, n)
  else match _h : readChunk r with
    | .error e => (.error e, n + 1)
    | .ok e =>
      match step lim st e.id e.body with
      | .error e => (.error e, n + 1)
      | .ok st' => walkCounted lim e.next st' (n + 1)
termination_by r.remaining
decreasing_by
  have := readChunk_remaining _h
  omega

/-! ## The decoder -/

/-- Checks the size of the file and its outer chunk, and returns the reader over the chunks
inside. -/
def openFile (lim : Limits) (b : ByteArray) : Result Reader :=
  match lim.check .audioClip b.size with
  | .error e => .error e
  | .ok () =>
    match (Reader.ofBytes b "wav").u32be with
    | .error e => .error e
    | .ok (id, _) =>
      if id ≠ riffId then .error (bad 0 "not a RIFF file")
      else match readChunk (Reader.ofBytes b "wav") with
        | .error e => .error e
        | .ok riff =>
          if riff.next.remaining ≠ 0 then
            .error (bad riff.next.pos s!"{riff.next.remaining} bytes after the RIFF chunk")
          else match riff.body.u32be with
            | .error e => .error e
            | .ok (form, r) =>
              if form = waveId then .ok r else .error (bad 8 "a RIFF file, but not WAVE")

/-- The clip the walk found. This makes the one copy of the sample data. -/
def finish : State → Result Pcm
  | .start => .error (bad 12 "no format chunk")
  | .format _ => .error (bad 12 "no data chunk")
  | .data s body whole => .ok ⟨s, body.bytes.extract body.pos body.stop, by
      rw [ByteArray.size_extract, Nat.min_eq_left body.stop_le_size]
      exact whole⟩

/-- Decodes the bytes of a WAV file. Total: hostile bytes give an error, or a clip that
is a slice of the file. The module doc lists what is refused. -/
def decode (lim : Limits) (b : ByteArray) : Result Pcm :=
  match openFile lim b with
  | .error e => .error e
  | .ok r =>
    match walk lim r .start with
    | .error e => .error e
    | .ok st => finish st

/-- `decode`, also counting the chunks it reads inside the RIFF chunk. For the work bound
only. -/
def decodeCounted (lim : Limits) (b : ByteArray) : Result Pcm × Nat :=
  match openFile lim b with
  | .error e => (.error e, 0)
  | .ok r =>
    match walkCounted lim r .start 0 with
    | (.error e, n) => (.error e, n)
    | (.ok st, n) => (finish st, n)

/-! ## The encoder -/

/-- The size of the canonical file: a 44-byte header, the samples, and a pad byte when their
size is odd. -/
def encodedSize (p : Pcm) : Nat := 44 + p.bytes.size + p.bytes.size % 2

/-- The bits per sample of a format. -/
def bitsOf : SampleFormat → UInt16
  | .u8 => 8
  | .s16le => 16

/-- The channel count as a format chunk writes it. -/
def channelsOf : Channels → UInt16
  | .mono => 1
  | .stereo => 2

/-- Appends the 16 bytes of a PCM format chunk body. -/
def writeFormat (s : Spec) (w : Writer) : Writer :=
  (((((w.u16le 1).u16le (channelsOf s.channels)).u32le s.rate.toUInt32).u32le
    (s.rate * s.frameBytes).toUInt32).u16le s.frameBytes.toUInt16).u16le (bitsOf s.format)

/-- The 44 bytes before the samples, in a buffer with room for the whole file. -/
def header (p : Pcm) : Writer :=
  let w := (Writer.empty (encodedSize p)).u32be riffId
  let w := (w.u32le (encodedSize p - 8).toUInt32).u32be waveId
  let w := writeFormat p.spec ((w.u32be fmtId).u32le 16)
  (w.u32be dataId).u32le p.bytes.size.toUInt32

/-- The bytes of the canonical file, before any check that they fit. -/
def layout (p : Pcm) : ByteArray :=
  let b := (header p).bytes ++ p.bytes
  if p.bytes.size % 2 = 1 then b.push 0 else b

/-- The clips that have a canonical file `decode lim` accepts: a rate in scope, a file within
`Limits.audioClip`, and sizes and byte rate that fit their 32-bit fields. -/
def Encodable (lim : Limits) (p : Pcm) : Prop :=
  p.spec.Valid lim ∧ encodedSize p ≤ lim.audioClip ∧ encodedSize p - 8 ≤ 4294967295 ∧
    p.spec.rate * p.spec.frameBytes ≤ 4294967295

/-- Encodes a clip as the canonical WAV file: the 44-byte header, the samples unchanged, and
a zero pad byte when their size is odd. Fails exactly when the clip is not `Encodable`. -/
def encode (lim : Limits) (p : Pcm) : Result ByteArray :=
  match p.spec.check lim with
  | .error e => .error e
  | .ok _ =>
    match lim.check .audioClip (encodedSize p) with
    | .error e => .error e
    | .ok () =>
      if encodedSize p - 8 ≤ 4294967295 ∧ p.spec.rate * p.spec.frameBytes ≤ 4294967295 then
        .ok (layout p)
      else .error (.unsupported "wav: sizes of 4 GiB and above")

/-! ## The reference layout -/

/-- A chunk as a value, for the specification: `Chunk.bytes` writes it. -/
structure Chunk where
  /-- The four-byte name, as a big-endian word. -/
  id : UInt32
  /-- The body. -/
  body : ByteArray

/-- The bytes of a chunk: name, size, body, and a zero byte after an odd size. -/
def Chunk.bytes (c : Chunk) : ByteArray :=
  (((Writer.empty 8).u32be c.id).u32le c.body.size.toUInt32).bytes ++ c.body ++
    (if c.body.size % 2 = 1 then ⟨#[0]⟩ else ByteArray.empty)

/-- The bytes of some chunks, one after the other. -/
def chunksBytes : List Chunk → ByteArray
  | [] => ByteArray.empty
  | c :: cs => c.bytes ++ chunksBytes cs

/-- The WAVE file with these chunks, in this order. -/
def riff (cs : List Chunk) : ByteArray :=
  Chunk.bytes ⟨riffId, ((Writer.empty 4).u32be waveId).bytes ++ chunksBytes cs⟩

/-- The format chunk `encode` writes. -/
def formatChunk (s : Spec) : Chunk := ⟨fmtId, (writeFormat s (Writer.empty 16)).bytes⟩

/-! ## Readers as lists

`rest r` is what a reader still has to read. The lemmas below turn every read into a fact
about that list, so the proofs do not depend on where in the file a chunk stands. -/

/-- The bytes left in the window, as a list. For proofs only. -/
def rest (r : Reader) : List UInt8 := (r.bytes.data.toList.drop r.pos).take r.remaining

/-- There are `remaining` bytes left. -/
theorem length_rest (r : Reader) : (rest r).length = r.remaining := by
  have := r.stop_le_size
  have := r.pos_le_stop
  unfold rest
  rw [List.length_take, List.length_drop, length_data_toList]
  unfold Reader.remaining
  omega

/-- A reader over a whole file has all its bytes left. -/
theorem rest_ofBytes (b : ByteArray) (src : String) :
    rest (Reader.ofBytes b src) = b.data.toList := by
  unfold rest Reader.ofBytes Reader.remaining
  simp only [List.drop_zero, Nat.sub_zero]
  rw [← length_data_toList, List.take_length]

/-- Moving forward drops bytes. -/
theorem rest_advance (r : Reader) (k : Nat) (h : r.pos + k ≤ r.stop) :
    rest (r.advance k h) = (rest r).drop k := by
  unfold rest Reader.advance Reader.remaining
  rw [List.drop_take, List.drop_drop, Nat.sub_sub]

/-- A sub-window is a prefix of the window. -/
theorem rest_sub (r : Reader) (n : Nat) (h : r.pos + n ≤ r.stop) :
    rest (r.sub n h) = (rest r).take n := by
  unfold rest Reader.sub Reader.remaining
  dsimp only
  rw [List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left (by omega)]

/-- The bytes of a window, copied out, are what is left to read. -/
theorem toList_extract_window (r : Reader) :
    (r.bytes.extract r.pos r.stop).data.toList = rest r := by
  simp [rest, Reader.remaining, ByteArray.data_extract, List.extract_eq_take_drop]

/-- The byte at an offset from the position. -/
theorem getElem?_rest (r : Reader) (i : Nat) (h : r.pos + i < r.stop) :
    (rest r)[i]? = some (r.byte i h) := by
  have := r.stop_le_size
  unfold rest Reader.byte Reader.remaining
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  have : r.pos + i < r.bytes.data.toList.length := by rw [length_data_toList]; omega
  rw [List.getElem?_eq_getElem this]
  simp [ByteArray.getElem_eq_getElem_data]

/-- Two results of a read are alike: both fail, or both give the same value and leave the
same bytes. -/
def Alike {α : Type} (x y : Result (α × Reader)) : Prop :=
  (∃ e e', x = .error e ∧ y = .error e') ∨
    ∃ a r s, x = .ok (a, r) ∧ y = .ok (a, s) ∧ rest r = rest s

/-- A primitive read gives alike results on readers with the same bytes left. -/
theorem alike_take {α : Type} {r s : Reader} (k : Nat)
    (f : (s : Reader) → s.pos + k ≤ s.stop → α) (h : rest r = rest s)
    (hf : ∀ h₁ h₂, f r h₁ = f s h₂) : Alike (r.take k f) (s.take k f) := by
  have e : r.remaining = s.remaining := by rw [← length_rest, h, length_rest]
  have := r.pos_le_stop
  have := s.pos_le_stop
  unfold Reader.remaining at e
  by_cases hk : r.pos + k ≤ r.stop
  · have hk' : s.pos + k ≤ s.stop := by omega
    rw [Reader.take_pos r k f hk, Reader.take_pos s k f hk', hf hk hk']
    exact .inr ⟨_, _, _, rfl, rfl, by rw [rest_advance, rest_advance, h]⟩
  · have hk' : ¬ s.pos + k ≤ s.stop := by omega
    rw [Reader.take_neg r k f hk, Reader.take_neg s k f hk']
    exact .inl ⟨_, _, rfl, rfl⟩

/-- Bytes at the same offset agree when the same bytes are left. -/
theorem byte_eq {r s : Reader} (h : rest r = rest s) (i : Nat) (h₁ : r.pos + i < r.stop)
    (h₂ : s.pos + i < s.stop) : r.byte i h₁ = s.byte i h₂ :=
  Option.some.inj (by rw [← getElem?_rest r i h₁, ← getElem?_rest s i h₂, h])

/-- `u16le` depends only on the bytes left. -/
theorem alike_u16le {r s : Reader} (h : rest r = rest s) : Alike r.u16le s.u16le :=
  alike_take 2 _ h fun _ _ => by
    unfold Reader.le16
    rw [byte_eq h 0 (by omega) (by omega), byte_eq h 1 (by omega) (by omega)]

/-- `u32le` depends only on the bytes left. -/
theorem alike_u32le {r s : Reader} (h : rest r = rest s) : Alike r.u32le s.u32le :=
  alike_take 4 _ h fun _ _ => by
    unfold Reader.le32
    rw [byte_eq h 0 (by omega) (by omega), byte_eq h 1 (by omega) (by omega),
      byte_eq h 2 (by omega) (by omega), byte_eq h 3 (by omega) (by omega)]

/-- `u32be` depends only on the bytes left. -/
theorem alike_u32be {r s : Reader} (h : rest r = rest s) : Alike r.u32be s.u32be :=
  alike_take 4 _ h fun _ _ => by
    unfold Reader.be32
    rw [byte_eq h 0 (by omega) (by omega), byte_eq h 1 (by omega) (by omega),
      byte_eq h 2 (by omega) (by omega), byte_eq h 3 (by omega) (by omega)]

/-- Reads in sequence give alike results when each does. -/
theorem alike_bind {α β : Type} {d : Decoder α} {f : α → Decoder β}
    (hd : ∀ {r s}, rest r = rest s → Alike (d r) (d s))
    (hf : ∀ a {r s}, rest r = rest s → Alike (f a r) (f a s)) {r s : Reader}
    (h : rest r = rest s) : Alike ((d >>= f) r) ((d >>= f) s) := by
  show Alike (d r >>= fun p => f p.1 p.2) (d s >>= fun p => f p.1 p.2)
  rcases hd h with ⟨e, e', h1, h2⟩ | ⟨a, r', s', h1, h2, h3⟩
  · rw [h1, h2]; exact .inl ⟨e, e', rfl, rfl⟩
  · rw [h1, h2]; exact hf a h3

/-- Returning a value leaves the bytes alone. -/
theorem alike_pure {α : Type} (a : α) {r s : Reader} (h : rest r = rest s) :
    Alike ((pure a : Decoder α) r) ((pure a : Decoder α) s) := .inr ⟨a, r, s, rfl, rfl, h⟩

/-- `readFields` depends only on the bytes left. -/
theorem alike_readFields {r s : Reader} (h : rest r = rest s) :
    Alike (readFields r) (readFields s) := by
  unfold readFields
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32le) alike_u32le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32le) alike_u32le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  exact alike_pure _ h

/-- `readExtension` depends only on the bytes left. -/
theorem alike_readExtension {r s : Reader} (h : rest r = rest s) :
    Alike (readExtension r) (readExtension s) := by
  unfold readExtension
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u16le) alike_u16le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32le) alike_u32le (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32be) alike_u32be (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32be) alike_u32be (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32be) alike_u32be (fun _ _ _ h => ?_) h
  refine alike_bind (d := Reader.u32be) alike_u32be (fun _ _ _ h => ?_) h
  exact alike_pure _ h

/-- Where the chunk stands matters only for the offset in an error. -/
theorem toOption_fields_spec (f : Fields) (lim : Limits) (p q : Nat) :
    (f.spec lim p).toOption = (f.spec lim q).toOption := by
  unfold Fields.spec
  split
  · dsimp only
    split
    · rfl
    · split <;> rfl
  · rfl

/-- The format a chunk body gives depends only on its bytes. -/
theorem toOption_readFormat (lim : Limits) {r s : Reader} (h : rest r = rest s) :
    (readFormat lim r).toOption = (readFormat lim s).toOption := by
  unfold readFormat
  rcases alike_readFields h with ⟨e, e', h1, h2⟩ | ⟨f, r', s', h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    dsimp only
    split
    · exact toOption_fields_spec ..
    · split
      · rcases alike_readExtension h3 with ⟨e, e', h4, h5⟩ | ⟨x, r2, s2, h4, h5, _⟩
        · rw [h4, h5]; rfl
        · rw [h4, h5]
          dsimp only
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · exact toOption_fields_spec ..
      · rfl

/-- Four or more bytes left: `u32be` reads the first four. -/
theorem u32be_cons {r : Reader} {a b c d : UInt8} {tl : List UInt8}
    (h : rest r = a :: b :: c :: d :: tl) :
    ∃ r', r.u32be = .ok (UInt32.ofNat (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256
      + d.toNat), r') ∧ rest r' = tl ∧ Reader.Step r 4 r' := by
  have len := length_rest r
  rw [h] at len
  have := r.pos_le_stop
  simp only [List.length_cons, Reader.remaining] at len
  have hk : r.pos + 4 ≤ r.stop := by omega
  have b0 := getElem?_rest r 0 (by omega)
  have b1 := getElem?_rest r 1 (by omega)
  have b2 := getElem?_rest r 2 (by omega)
  have b3 := getElem?_rest r 3 (by omega)
  simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at b0 b1 b2 b3
  refine ⟨r.advance 4 hk, ?_, by rw [rest_advance, h]; rfl, Reader.step_advance ..⟩
  unfold Reader.u32be
  rw [Reader.take_pos r 4 _ hk]
  unfold Reader.be32
  rw [← b0, ← b1, ← b2, ← b3]

/-- Four or more bytes left: `u32le` reads the first four. -/
theorem u32le_cons {r : Reader} {a b c d : UInt8} {tl : List UInt8}
    (h : rest r = a :: b :: c :: d :: tl) :
    ∃ r', r.u32le = .ok (UInt32.ofNat (((d.toNat * 256 + c.toNat) * 256 + b.toNat) * 256
      + a.toNat), r') ∧ rest r' = tl ∧ Reader.Step r 4 r' := by
  have len := length_rest r
  rw [h] at len
  have := r.pos_le_stop
  simp only [List.length_cons, Reader.remaining] at len
  have hk : r.pos + 4 ≤ r.stop := by omega
  have b0 := getElem?_rest r 0 (by omega)
  have b1 := getElem?_rest r 1 (by omega)
  have b2 := getElem?_rest r 2 (by omega)
  have b3 := getElem?_rest r 3 (by omega)
  simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at b0 b1 b2 b3
  refine ⟨r.advance 4 hk, ?_, by rw [rest_advance, h]; rfl, Reader.step_advance ..⟩
  unfold Reader.u32le
  rw [Reader.take_pos r 4 _ hk]
  unfold Reader.le32
  rw [← b0, ← b1, ← b2, ← b3]

/-- Two or more bytes left: `u16le` reads the first two. -/
theorem u16le_cons {r : Reader} {a b : UInt8} {tl : List UInt8} (h : rest r = a :: b :: tl) :
    ∃ r', r.u16le = .ok (UInt16.ofNat (b.toNat * 256 + a.toNat), r') ∧ rest r' = tl := by
  have len := length_rest r
  rw [h] at len
  have := r.pos_le_stop
  simp only [List.length_cons, Reader.remaining] at len
  have hk : r.pos + 2 ≤ r.stop := by omega
  have b0 := getElem?_rest r 0 (by omega)
  have b1 := getElem?_rest r 1 (by omega)
  simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at b0 b1
  refine ⟨r.advance 2 hk, ?_, by rw [rest_advance, h]; rfl⟩
  unfold Reader.u16le
  rw [Reader.take_pos r 2 _ hk]
  unfold Reader.le16
  rw [← b0, ← b1]

/-- The bytes of a big-endian word. For proofs only. -/
def be32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The bytes of a little-endian word. For proofs only. -/
def le32 (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-- The bytes of a little-endian half-word. For proofs only. -/
def le16 (x : UInt16) : List UInt8 := [x.toUInt8, (x >>> 8).toUInt8]

/-- What `Writer.u32be` appends. -/
theorem toList_u32be (w : Writer) (x : UInt32) :
    (w.u32be x).bytes.data.toList = w.bytes.data.toList ++ be32 x := by
  simp [Writer.u32be, Writer.u8, be32, ByteArray.data_push]

/-- What `Writer.u32le` appends. -/
theorem toList_u32le (w : Writer) (x : UInt32) :
    (w.u32le x).bytes.data.toList = w.bytes.data.toList ++ le32 x := by
  simp [Writer.u32le, Writer.u8, le32, ByteArray.data_push]

/-- What `Writer.u16le` appends. -/
theorem toList_u16le (w : Writer) (x : UInt16) :
    (w.u16le x).bytes.data.toList = w.bytes.data.toList ++ le16 x := by
  simp [Writer.u16le, Writer.u8, le16, ByteArray.data_push]

/-- An empty writer has written nothing. -/
theorem toList_empty (n : Nat) : (Writer.empty n).bytes.data.toList = [] := rfl

/-- Reading back a big-endian word. -/
theorem read_be32 {r : Reader} {x : UInt32} {tl : List UInt8} (h : rest r = be32 x ++ tl) :
    ∃ r', r.u32be = .ok (x, r') ∧ rest r' = tl ∧ Reader.Step r 4 r' := by
  have := u32be_cons (r := r) (tl := tl) h
  rwa [Reader.join32] at this

/-- Reading back a little-endian word. -/
theorem read_le32 {r : Reader} {x : UInt32} {tl : List UInt8} (h : rest r = le32 x ++ tl) :
    ∃ r', r.u32le = .ok (x, r') ∧ rest r' = tl ∧ Reader.Step r 4 r' := by
  have := u32le_cons (r := r) (tl := tl) h
  rwa [Reader.join32] at this

/-- Reading back a little-endian half-word. -/
theorem read_le16 {r : Reader} {x : UInt16} {tl : List UInt8} (h : rest r = le16 x ++ tl) :
    ∃ r', r.u16le = .ok (x, r') ∧ rest r' = tl := by
  have := u16le_cons (r := r) (tl := tl) h
  rwa [Reader.join16] at this

/-! ## Chunks -/

/-- The bytes of a chunk as a list. -/
theorem toList_chunk (c : Chunk) :
    c.bytes.data.toList = be32 c.id ++ (le32 c.body.size.toUInt32 ++ (c.body.data.toList ++
      List.replicate (c.body.size % 2) 0)) := by
  unfold Chunk.bytes
  rw [ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append,
    toList_u32le, toList_u32be, toList_empty]
  rcases Nat.mod_two_eq_zero_or_one c.body.size with h | h <;> simp [h]

/-- The size of a chunk: eight bytes of header, the body, and the pad byte. -/
theorem size_chunk (c : Chunk) : c.bytes.size = 8 + c.body.size + c.body.size % 2 := by
  rw [← length_data_toList, toList_chunk]
  simp [be32, le32]
  omega

/-- Reading back a chunk whose size fits its field, whatever follows. -/
theorem readChunk_chunk {r : Reader} {c : Chunk} {tl : List UInt8}
    (hs : c.body.size ≤ 4294967295) (h : rest r = c.bytes.data.toList ++ tl) :
    ∃ e, readChunk r = .ok e ∧ e.id = c.id ∧ rest e.body = c.body.data.toList ∧
      rest e.next = tl := by
  rw [toList_chunk] at h
  simp only [List.append_assoc] at h
  obtain ⟨r1, e1, h1, _⟩ := read_be32 h
  obtain ⟨r2, e2, h2, _⟩ := read_le32 h1
  have hn : c.body.size.toUInt32.toNat = c.body.size := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']; omega
  have len := length_rest r2
  rw [h2] at len
  have := r2.pos_le_stop
  simp only [List.length_append, List.length_replicate, length_data_toList, Reader.remaining]
    at len
  have hk : r2.pos + c.body.size.toUInt32.toNat ≤ r2.stop := by omega
  unfold readChunk
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · dsimp only
    rw [rest_sub, h2, hn, List.take_append_of_le_length (by simp)]
    rw [← length_data_toList, List.take_length]
  · dsimp only
    rw [rest_advance, rest_advance, h2]
    have hm : min (c.body.size.toUInt32.toNat % 2)
        (r2.advance c.body.size.toUInt32.toNat hk).remaining = c.body.size % 2 := by
      simp only [Reader.advance, Reader.remaining, hn]; omega
    rw [hm, hn, List.drop_drop, ← List.append_assoc, List.drop_append_of_le_length (by simp),
      List.drop_eq_nil_of_le (by simp)]
    rfl

/-- What a successful `readChunk` read: eight header bytes at the position, a big-endian name
and a little-endian size, and a body of exactly that size right after them, inside the
window. -/
theorem readChunk_ok {r : Reader} {e : Entry} (h : readChunk r = .ok e) :
    e.body.bytes = r.bytes ∧ e.body.pos = r.pos + 8 ∧ e.next.bytes = r.bytes ∧
      r.pos + 8 ≤ e.next.pos ∧
      ∃ a0 a1 a2 a3 s0 s1 s2 s3 tl,
        rest r = a0 :: a1 :: a2 :: a3 :: s0 :: s1 :: s2 :: s3 :: tl ∧
        e.id = UInt32.ofNat
          (((a0.toNat * 256 + a1.toNat) * 256 + a2.toNat) * 256 + a3.toNat) ∧
        e.body.remaining =
          s0.toNat + 256 * s1.toNat + 65536 * s2.toNat + 16777216 * s3.toNat := by
  have hr := readChunk_remaining h
  have len := length_rest r
  match hl : rest r with
  | a0 :: a1 :: a2 :: a3 :: s0 :: s1 :: s2 :: s3 :: tl =>
    obtain ⟨r1, e1, h1, st1⟩ := u32be_cons hl
    obtain ⟨r2, e2, h2, st2⟩ := u32le_cons h1
    unfold readChunk at h
    rw [e1] at h
    dsimp only at h
    rw [e2] at h
    dsimp only at h
    split at h
    · rename_i hk
      cases h
      have p1 := st1.pos
      have p2 := st2.pos
      refine ⟨st2.bytes.trans st1.bytes, ?_, st2.bytes.trans st1.bytes, ?_,
        a0, a1, a2, a3, s0, s1, s2, s3, tl, rfl, rfl, ?_⟩
      · simp only [Reader.sub]; omega
      · simp only [Reader.advance]; omega
      · have := s0.toNat_lt
        have := s1.toNat_lt
        have := s2.toNat_lt
        have := s3.toNat_lt
        simp only [Reader.sub, Reader.remaining, UInt32.toNat_ofNat']
        omega
    · cases h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] =>
    rw [hl] at len
    simp only [List.length_cons, List.length_nil] at len
    omega

/-! ## The decoder on a list of chunks -/

/-- `State` without positions: the data as a list of bytes. For proofs only. -/
inductive View where
  /-- No format chunk yet. -/
  | start
  /-- The format chunk only. -/
  | format (s : Spec)
  /-- The format and the data. -/
  | data (s : Spec) (bytes : List UInt8)
  deriving DecidableEq

/-- What a state has found, whatever its place in the file. -/
def State.view : State → View
  | .start => .start
  | .format s => .format s
  | .data s body _ => .data s (rest body)

/-- `step` on views and chunk values: `none` is any error. -/
def View.step (lim : Limits) (v : View) (c : Chunk) : Option View :=
  if c.id = fmtId then
    match v with
    | .start => (readFormat lim (Reader.ofBytes c.body)).toOption.map .format
    | _ => none
  else if c.id = dataId then
    match v with
    | .format s =>
      if s.WholeFrames c.body.size then some (.data s c.body.data.toList) else none
    | _ => none
  else some v

/-- `walk` on views and chunk values. -/
def View.run (lim : Limits) (v : View) : List Chunk → Option View
  | [] => some v
  | c :: cs => (v.step lim c).bind (·.run lim cs)

/-- The clip in a view, as its format and its bytes. -/
def View.clip : View → Option (Spec × List UInt8)
  | .data s bytes => some (s, bytes)
  | _ => none

/-- A step of the decoder is a step on views. -/
theorem view_step (lim : Limits) (st : State) (c : Chunk) {body : Reader}
    (h : rest body = c.body.data.toList) :
    (step lim st c.id body).toOption.map State.view = st.view.step lim c := by
  have hr : body.remaining = c.body.size := by rw [← length_rest, h, length_data_toList]
  unfold step View.step
  by_cases h1 : c.id = fmtId
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
    cases st with
    | start =>
      have := toOption_readFormat lim (r := body) (s := Reader.ofBytes c.body)
        (by rw [h, rest_ofBytes])
      simp only [State.view]
      rw [← this]
      cases readFormat lim body <;> rfl
    | _ => rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : c.id = dataId
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      cases st with
      | format s =>
        simp only [State.view, hr]
        by_cases hw : s.WholeFrames c.body.size
        · simp [hw, Except.toOption, State.view, h]
        · simp [hw, Except.toOption]
      | _ => rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      rfl

/-- The walk over the bytes of some chunks is the run over the chunks. -/
theorem view_walk (lim : Limits) (cs : List Chunk) (r : Reader) (st : State)
    (hs : ∀ c ∈ cs, c.body.size ≤ 4294967295) (h : rest r = (chunksBytes cs).data.toList) :
    (walk lim r st).toOption.map State.view = st.view.run lim cs := by
  have len := length_rest r
  rw [h, length_data_toList] at len
  induction cs generalizing r st with
  | nil =>
    rw [walk.eq_def, ite_eq_left_of_eq_true _ _ (eq_true (show r.remaining = 0 from len.symm))]
    rfl
  | cons c cs ih =>
    simp only [chunksBytes, ByteArray.size_append, size_chunk] at len
    simp only [chunksBytes, ByteArray.data_append, Array.toList_append] at h
    obtain ⟨e, he, hid, hb, hn⟩ := readChunk_chunk (hs c (by simp)) h
    have hv := view_step lim st c hb
    rw [walk.eq_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold View.run
    rw [← hv, ← hid]
    split
    · rename_i h'; rw [he] at h'; cases h'
    · rename_i e' h'
      rw [he] at h'; cases h'
      cases step lim st e.id e.body with
      | error _ => rfl
      | ok st' =>
        exact ih e.next st' (fun c hc => hs c (by simp [hc])) hn
          (by rw [← length_rest, hn, length_data_toList])

/-- The clip `finish` gives is the clip of the view. -/
theorem view_finish (st : State) :
    (finish st).toOption.map (fun p => (p.spec, p.bytes.data.toList)) = st.view.clip := by
  cases st with
  | data s body whole =>
    simp only [finish, Except.toOption, Option.map_some, State.view, View.clip,
      toList_extract_window]
  | _ => rfl

/-- The body of the outer chunk of `riff cs`. -/
theorem size_riff (cs : List Chunk) :
    (riff cs).size = 12 + (chunksBytes cs).size + (chunksBytes cs).size % 2 := by
  have : ((Writer.empty 4).u32be waveId).bytes.size = 4 := rfl
  unfold riff
  rw [size_chunk, ByteArray.size_append, this]
  omega

/-- The bytes of some chunks are even in number. -/
theorem size_chunksBytes (cs : List Chunk) : (chunksBytes cs).size % 2 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [chunksBytes, ByteArray.size_append, size_chunk]; omega

/-- Each chunk is smaller than all of them. -/
theorem size_body_le {cs : List Chunk} {c : Chunk} (h : c ∈ cs) :
    c.body.size ≤ (chunksBytes cs).size := by
  induction cs with
  | nil => cases h
  | cons d cs ih =>
    simp only [chunksBytes, ByteArray.size_append, size_chunk]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

/-- The outer chunk of a file built by `riff` is accepted, and the chunks are what is left. -/
theorem openFile_riff {lim : Limits} {cs : List Chunk} (hl : (riff cs).size ≤ lim.audioClip)
    (hs : (riff cs).size ≤ 4294967303) :
    ∃ r, openFile lim (riff cs) = .ok r ∧ rest r = (chunksBytes cs).data.toList := by
  have hsz := size_riff cs
  have h0 : rest (Reader.ofBytes (riff cs) "wav") = (riff cs).data.toList := rest_ofBytes ..
  have h1 := h0.trans (toList_chunk _)
  obtain ⟨r0, e0, _, _⟩ := read_be32 h1
  have h2 : rest (Reader.ofBytes (riff cs) "wav") = (riff cs).data.toList ++ [] := by simp [h0]
  have hb : (((Writer.empty 4).u32be waveId).bytes ++ chunksBytes cs).size =
      4 + (chunksBytes cs).size := by rw [ByteArray.size_append]; rfl
  obtain ⟨e, he, hid, hbody, hnext⟩ := readChunk_chunk (by dsimp only; omega) h2
  have hz : e.next.remaining = 0 := by rw [← length_rest, hnext]; rfl
  dsimp only at hbody
  rw [ByteArray.data_append, Array.toList_append, toList_u32be, toList_empty, List.nil_append]
    at hbody
  obtain ⟨r, e3, h3, _⟩ := read_be32 hbody
  refine ⟨r, ?_, h3⟩
  unfold openFile
  rw [(Limits.check_eq_ok_iff ..).mpr hl]
  dsimp only
  rw [e0]
  dsimp only
  rw [he]
  dsimp only
  rw [e3]
  simp [hz]

/-- What `decode` does on any file built by `riff` that fits: the run over its chunks. -/
theorem decode_riff {lim : Limits} {cs : List Chunk} (hl : (riff cs).size ≤ lim.audioClip)
    (hs : (riff cs).size ≤ 4294967303) :
    (decode lim (riff cs)).toOption.map (fun p => (p.spec, p.bytes.data.toList)) =
      (View.start.run lim cs).bind View.clip := by
  obtain ⟨r, hr, hrest⟩ := openFile_riff hl hs
  have hsz := size_riff cs
  have hw := view_walk lim cs r .start
    (fun c hc => by have := size_body_le hc; omega) hrest
  unfold decode
  rw [hr]
  dsimp only
  change _ = View.start.run lim cs at hw
  rw [← hw]
  cases walk lim r .start with
  | error _ => rfl
  | ok st => exact view_finish st

/-- Two decodings that agree on format and bytes agree on the clip they accept. -/
theorem ok_iff_of_view {x y : Result Pcm}
    (h : x.toOption.map (fun p => (p.spec, p.bytes.data.toList)) =
      y.toOption.map (fun p => (p.spec, p.bytes.data.toList))) (p : Pcm) :
    x = .ok p ↔ y = .ok p := by
  cases x with
  | error _ =>
    cases y with
    | error _ => constructor <;> intro h <;> cases h
    | ok _ => cases h
  | ok a =>
    cases y with
    | error _ => cases h
    | ok b =>
      simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [Pcm.ext h.1 (byteArray_eq_of_toList h.2)]

/-- A run skips a chunk with an unknown name, wherever it stands. -/
theorem run_skip (lim : Limits) (pre post : List Chunk) {c : Chunk} (h1 : c.id ≠ fmtId)
    (h2 : c.id ≠ dataId) (v : View) :
    v.run lim (pre ++ c :: post) = v.run lim (pre ++ post) := by
  induction pre generalizing v with
  | nil =>
    show (v.step lim c).bind _ = _
    unfold View.step
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    rfl
  | cons d pre ih =>
    show (v.step lim d).bind _ = (v.step lim d).bind _
    congr 1
    funext w
    exact ih w

/-- Adding an unknown chunk makes a file larger. -/
theorem size_riff_skip (pre post : List Chunk) (c : Chunk) :
    (riff (pre ++ post)).size ≤ (riff (pre ++ c :: post)).size := by
  have : (chunksBytes (pre ++ post)).size ≤ (chunksBytes (pre ++ c :: post)).size := by
    induction pre with
    | nil => simp only [List.nil_append, chunksBytes, ByteArray.size_append]; omega
    | cons d pre ih => simp only [List.cons_append, chunksBytes, ByteArray.size_append]; omega
  rw [size_riff, size_riff]
  omega

/-- Unknown chunks are skipped: a file and the same file with one more chunk of an unknown
name, anywhere in it, decode to the same clip or are both refused. -/
theorem decode_skip {lim : Limits} {pre post : List Chunk} {c : Chunk} (h1 : c.id ≠ fmtId)
    (h2 : c.id ≠ dataId) (hl : (riff (pre ++ c :: post)).size ≤ lim.audioClip)
    (hs : (riff (pre ++ c :: post)).size ≤ 4294967303) (p : Pcm) :
    decode lim (riff (pre ++ c :: post)) = .ok p ↔ decode lim (riff (pre ++ post)) = .ok p := by
  have := size_riff_skip pre post c
  refine ok_iff_of_view ?_ p
  rw [decode_riff hl hs, decode_riff (by omega) (by omega), run_skip lim pre post h1 h2]

/-! ## The round trip -/

/-- The bytes of the 16 fields `writeFormat` appends. -/
theorem toList_writeFormat (s : Spec) (w : Writer) :
    (writeFormat s w).bytes.data.toList = w.bytes.data.toList ++ (le16 1 ++
      (le16 (channelsOf s.channels) ++ (le32 s.rate.toUInt32 ++
        (le32 (s.rate * s.frameBytes).toUInt32 ++ (le16 s.frameBytes.toUInt16 ++
          le16 (bitsOf s.format)))))) := by
  simp only [writeFormat, toList_u16le, toList_u32le, List.append_assoc]

/-- Writing the layout and reading it back. -/
theorem layoutOf_channelsOf (c : Channels) : layoutOf (channelsOf c) = some c := by
  cases c <;> rfl

/-- Writing the encoding and reading it back. -/
theorem formatOf_bitsOf (f : SampleFormat) : formatOf (bitsOf f) = some f := by
  cases f <;> rfl

/-- The format chunk of a valid spec reads back as the spec. -/
theorem readFormat_formatChunk {lim : Limits} {s : Spec} (hv : s.Valid lim)
    (hr : s.rate * s.frameBytes ≤ 4294967295) :
    readFormat lim (Reader.ofBytes (formatChunk s).body) = .ok s := by
  have hf := s.frameBytes_le_four
  have hp := s.frameBytes_pos
  have hrate : s.rate ≤ s.rate * s.frameBytes := Nat.le_mul_of_pos_right _ hp
  have h0 := rest_ofBytes (formatChunk s).body "bytes"
  unfold formatChunk at h0 ⊢
  dsimp only at h0 ⊢
  rw [toList_writeFormat, toList_empty, List.nil_append] at h0
  obtain ⟨r1, e1, h1⟩ := read_le16 h0
  obtain ⟨r2, e2, h2⟩ := read_le16 h1
  obtain ⟨r3, e3, h3, _⟩ := read_le32 h2
  obtain ⟨r4, e4, h4, _⟩ := read_le32 h3
  obtain ⟨r5, e5, h5⟩ := read_le16 h4
  obtain ⟨r6, e6, h6⟩ := read_le16 (tl := []) (by rw [h5, List.append_nil])
  have hfields : readFields (Reader.ofBytes (writeFormat s (Writer.empty 16)).bytes) =
      .ok (⟨1, channelsOf s.channels, s.rate.toUInt32, (s.rate * s.frameBytes).toUInt32,
        s.frameBytes.toUInt16, bitsOf s.format⟩, r6) := by
    unfold readFields
    simp only [bind, StateT.bind, Except.bind, e1, e2, e3, e4, e5, e6]
    rfl
  unfold readFormat
  rw [hfields]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  unfold Fields.spec
  dsimp only
  rw [layoutOf_channelsOf, formatOf_bitsOf]
  dsimp only
  have n1 : s.rate.toUInt32.toNat = s.rate := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']; omega
  have n2 : (s.rate * s.frameBytes).toUInt32.toNat = s.rate * s.frameBytes := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']; omega
  have n3 : s.frameBytes.toUInt16.toNat = s.frameBytes := by
    simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat']; omega
  rw [n1, n2, n3]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  exact Spec.check_of_valid hv

/-- The canonical file is the container of a format chunk and a data chunk. -/
theorem layout_eq_riff (p : Pcm) : layout p = riff [formatChunk p.spec, ⟨dataId, p.bytes⟩] := by
  apply byteArray_eq_of_toList
  have hf : (formatChunk p.spec).body.size = 16 := by
    rw [← length_data_toList]
    unfold formatChunk
    rw [toList_writeFormat, toList_empty]
    simp [le16, le32]
  have hf2 : (formatChunk p.spec).bytes.size = 24 := by rw [size_chunk, hf]
  have hd2 : (Chunk.bytes ⟨dataId, p.bytes⟩).size = 8 + p.bytes.size + p.bytes.size % 2 :=
    size_chunk _
  have hc : (chunksBytes [formatChunk p.spec, ⟨dataId, p.bytes⟩]).size =
      32 + p.bytes.size + p.bytes.size % 2 := by
    simp only [chunksBytes, ByteArray.size_append, ByteArray.size_empty, hf2, hd2]
    omega
  have hw : ((Writer.empty 4).u32be waveId).bytes.size = 4 := rfl
  have hb : (((Writer.empty 4).u32be waveId).bytes ++
      chunksBytes [formatChunk p.spec, ⟨dataId, p.bytes⟩]).size = encodedSize p - 8 := by
    rw [ByteArray.size_append, hw, hc]
    unfold encodedSize
    omega
  have hz : (encodedSize p - 8) % 2 = 0 := by unfold encodedSize; omega
  have hl : (layout p).data.toList = (header p).bytes.data.toList ++ (p.bytes.data.toList ++
      List.replicate (p.bytes.size % 2) 0) := by
    unfold layout
    rcases Nat.mod_two_eq_zero_or_one p.bytes.size with h | h <;>
      simp [h, ByteArray.data_push, ByteArray.data_append]
  rw [hl]
  unfold riff
  rw [toList_chunk]
  dsimp only
  rw [hb, hz, ByteArray.data_append, Array.toList_append]
  simp only [chunksBytes, ByteArray.data_append, Array.toList_append, toList_chunk, hf]
  simp only [header, toList_u32be, toList_u32le, toList_writeFormat, toList_empty, formatChunk,
    List.append_assoc, List.nil_append]
  simp

/-- The size of the canonical file. -/
theorem size_layout (p : Pcm) : (layout p).size = encodedSize p := by
  have h : (header p).bytes.size = 44 := by
    rw [← length_data_toList]
    simp [header, toList_u32be, toList_u32le, toList_writeFormat, toList_empty, be32, le32, le16]
  unfold layout encodedSize
  rcases Nat.mod_two_eq_zero_or_one p.bytes.size with h2 | h2 <;>
    simp [h2, ByteArray.size_push, ByteArray.size_append, h]

/-- After the header of the canonical file come the samples, unchanged. -/
theorem extract_layout (p : Pcm) : (layout p).extract 44 (44 + p.bytes.size) = p.bytes := by
  have h : (header p).bytes.data.toList.length = 44 := by
    simp [header, toList_u32be, toList_u32le, toList_writeFormat, toList_empty, be32, le32, le16]
  apply byteArray_eq_of_toList
  have hl : (layout p).data.toList = (header p).bytes.data.toList ++ (p.bytes.data.toList ++
      List.replicate (p.bytes.size % 2) 0) := by
    unfold layout
    rcases Nat.mod_two_eq_zero_or_one p.bytes.size with h | h <;>
      simp [h, ByteArray.data_push, ByteArray.data_append]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, hl,
    List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, Nat.add_sub_cancel_left, ← length_data_toList, List.take_left]

/-- `encode` succeeds exactly on encodable clips, with the canonical file. -/
theorem encode_eq_ok_iff (lim : Limits) (p : Pcm) (b : ByteArray) :
    encode lim p = .ok b ↔ Encodable lim p ∧ b = layout p := by
  unfold encode Encodable
  constructor
  · intro h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · rename_i h3
      cases h
      exact ⟨⟨((Spec.check_eq_ok_iff ..).mp h1).1, (Limits.check_eq_ok_iff ..).mp h2, h3⟩,
        rfl⟩
    · cases h
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    rw [Spec.check_of_valid h1]
    dsimp only
    rw [(Limits.check_eq_ok_iff ..).mpr (show encodedSize p ≤ lim.get .audioClip from h2)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]

/-- M-4: decoding what `encode` wrote gives the clip back. -/
theorem decode_encode {lim : Limits} {p : Pcm} {b : ByteArray} (h : encode lim p = .ok b) :
    decode lim b = .ok p := by
  obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := (encode_eq_ok_iff ..).mp h
  have hsz := size_layout p
  rw [layout_eq_riff] at hsz ⊢
  have hd := decode_riff (lim := lim) (cs := [formatChunk p.spec, ⟨dataId, p.bytes⟩])
    (by omega) (by omega)
  have hf : (View.start.step lim (formatChunk p.spec)) = some (.format p.spec) := by
    unfold View.step
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show (formatChunk p.spec).id = fmtId from rfl))]
    dsimp only
    rw [readFormat_formatChunk h1 h4]
    rfl
  have hg : (View.format p.spec).step lim ⟨dataId, p.bytes⟩ =
      some (.data p.spec p.bytes.data.toList) := by
    unfold View.step
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show dataId ≠ fmtId by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true p.whole)]
  have hrun : (View.start.run lim [formatChunk p.spec, ⟨dataId, p.bytes⟩]).bind View.clip =
      some (p.spec, p.bytes.data.toList) := by
    simp only [View.run, hf, Option.bind_some, hg]
    rfl
  rw [hrun] at hd
  exact (ok_iff_of_view (y := .ok p) hd p).mpr rfl

/-! ## What an accepted file guarantees -/

/-- The eight bytes at `offset` are the header of a data chunk of `size` bytes: the letters
`data`, then the size, low byte first. -/
def DataHeader (b : ByteArray) (offset size : Nat) : Prop :=
  ∃ s0 s1 s2 s3 : UInt8,
    b.extract offset (offset + 8) = ⟨#[0x64, 0x61, 0x74, 0x61, s0, s1, s2, s3]⟩ ∧
      size = s0.toNat + 256 * s1.toNat + 65536 * s2.toNat + 16777216 * s3.toNat

/-- What holds of the walk's state on file `b`. -/
def State.Good (lim : Limits) (b : ByteArray) : State → Prop
  | .start => True
  | .format s => s.Valid lim
  | .data s body _ => s.Valid lim ∧ body.bytes = b ∧ 20 ≤ body.pos ∧
      DataHeader b (body.pos - 8) body.remaining

/-- A big-endian word equal to `data` is those four letters. -/
theorem bytes_of_dataId {a b c d : UInt8} (h : UInt32.ofNat
    (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) = dataId) :
    a = 0x64 ∧ b = 0x61 ∧ c = 0x74 ∧ d = 0x61 := by
  have h := congrArg UInt32.toNat h
  have e : dataId.toNat = 1684108385 := rfl
  rw [e, UInt32.toNat_ofNat'] at h
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  refine ⟨UInt8.toNat.inj ?_, UInt8.toNat.inj ?_, UInt8.toNat.inj ?_, UInt8.toNat.inj ?_⟩
  · show a.toNat = 100; omega
  · show b.toNat = 97; omega
  · show c.toNat = 116; omega
  · show d.toNat = 97; omega

/-- A data chunk that was read has its header in the file, just before its body. -/
theorem dataHeader_of_readChunk {r : Reader} {e : Entry} (h : readChunk r = .ok e)
    (hid : e.id = dataId) : DataHeader r.bytes (e.body.pos - 8) e.body.remaining := by
  obtain ⟨_, hp, _, _, a0, a1, a2, a3, s0, s1, s2, s3, tl, hr, hi, hn⟩ := readChunk_ok h
  rw [hi] at hid
  obtain ⟨rfl, rfl, rfl, rfl⟩ := bytes_of_dataId hid
  refine ⟨s0, s1, s2, s3, byteArray_eq_of_toList ?_, hn⟩
  have hrem := readChunk_remaining h
  have : (rest r).take 8 = [0x64, 0x61, 0x74, 0x61, s0, s1, s2, s3] := by rw [hr]; rfl
  show _ = [0x64, 0x61, 0x74, 0x61, s0, s1, s2, s3]
  rw [← this, hp, Nat.add_sub_cancel, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop]
  unfold rest
  rw [List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left (by omega)]

/-- A format chunk that is accepted gives a valid spec. -/
theorem readFormat_valid {lim : Limits} {body : Reader} {s : Spec}
    (h : readFormat lim body = .ok s) : s.Valid lim := by
  have key : ∀ (f : Fields) (o : Nat), f.spec lim o = .ok s → s.Valid lim := by
    intro f o h
    unfold Fields.spec at h
    split at h
    · dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      obtain ⟨hv, rfl⟩ := (Spec.check_eq_ok_iff ..).mp h
      exact hv
    · cases h
  unfold readFormat at h
  split at h
  · cases h
  split at h
  · exact key _ _ h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact key _ _ h
  · cases h

/-- A step keeps the state good. -/
theorem step_good {lim : Limits} {b : ByteArray} {r : Reader} {e : Entry} {st st' : State}
    (hb : r.bytes = b) (hp : 12 ≤ r.pos) (he : readChunk r = .ok e)
    (h : step lim st e.id e.body = .ok st') (hg : st.Good lim b) : st'.Good lim b := by
  unfold step at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i hf; cases h; exact readFormat_valid hf
    · cases h
  · split at h
    · rename_i hid
      split at h
      · cases h
      · split at h
        · cases h
          have ok := readChunk_ok he
          have hd := dataHeader_of_readChunk he hid
          rw [hb] at hd
          exact ⟨hg, ok.1.trans hb, by have := ok.2.1; omega, hd⟩
        · cases h
      · cases h
    · cases h; exact hg

/-- The walk keeps the state good. -/
theorem walk_good {lim : Limits} {b : ByteArray} (r : Reader) (st : State) {st' : State}
    (hb : r.bytes = b) (hp : 12 ≤ r.pos) (hg : st.Good lim b)
    (h : walk lim r st = .ok st') : st'.Good lim b := by
  fun_induction walk lim r st with
  | case1 => cases h; exact hg
  | case2 => cases h
  | case3 => cases h
  | case4 r st _ e he st1 hs ih =>
    have ok := readChunk_ok he
    exact ih (ok.2.2.1.trans hb) (by have := ok.2.2.2.1; omega) (step_good hb hp he hs hg) h

/-- An accepted outer chunk: the file is within the limit, and its chunks start at 12. -/
theorem openFile_ok {lim : Limits} {b : ByteArray} {r : Reader} (h : openFile lim b = .ok r) :
    b.size ≤ lim.audioClip ∧ r.bytes = b ∧ r.pos = 12 := by
  unfold openFile at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i e he
  split at h
  · cases h
  split at h
  · cases h
  rename_i r' h4
  split at h
  · cases h
    have ok := readChunk_ok he
    have st := Reader.u32be_step h4
    refine ⟨(Limits.check_eq_ok_iff ..).mp h1, st.bytes.trans ok.1, ?_⟩
    rw [st.pos, ok.2.1]
    rfl
  · cases h

/-- M-4: an accepted file is within the limit, and the clip is the body of a data chunk of
the file, whole and unchanged, in a format that is in scope. -/
theorem decode_ok {lim : Limits} {b : ByteArray} {p : Pcm} (h : decode lim b = .ok p) :
    b.size ≤ lim.audioClip ∧ p.spec.Valid lim ∧ ∃ offset, 20 ≤ offset ∧
      offset + p.bytes.size ≤ b.size ∧ p.bytes = b.extract offset (offset + p.bytes.size) ∧
      DataHeader b (offset - 8) p.bytes.size := by
  unfold decode at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨hl, hb, hp⟩ := openFile_ok hr
  split at h
  · cases h
  rename_i st hw
  have hg := walk_good r .start hb (by omega) trivial hw
  cases st with
  | start => cases h
  | format _ => cases h
  | data s body whole =>
    obtain ⟨hv, rfl, h20, hd⟩ := hg
    cases h
    have h1 := body.pos_le_stop
    have h2 := body.stop_le_size
    have hs : (body.bytes.extract body.pos body.stop).size = body.remaining := by
      rw [ByteArray.size_extract, Nat.min_eq_left h2]; rfl
    have he : body.pos + body.remaining = body.stop := by unfold Reader.remaining; omega
    refine ⟨hl, hv, body.pos, h20, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; rw [hs, he]
    · dsimp only; rw [hs]; exact hd

/-- A file above the limit is refused because of its size, whatever it holds. -/
theorem decode_of_size_gt {lim : Limits} {b : ByteArray} (h : lim.audioClip < b.size) :
    decode lim b = .error (.limitExceeded .audioClip b.size lim.audioClip) := by
  have hc : lim.check .audioClip b.size =
      .error (.limitExceeded .audioClip b.size lim.audioClip) := by
    unfold Limits.check
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ b.size ≤ lim.get .audioClip from
      Nat.not_le.mpr h))]
    rfl
  unfold decode openFile
  rw [hc]

/-! ## The work bound -/

/-- Counting does not change the walk. -/
theorem walkCounted_fst (lim : Limits) (r : Reader) (st : State) (n : Nat) :
    (walkCounted lim r st n).1 = walk lim r st := by
  fun_induction walkCounted lim r st n with
  | case1 r st n h => rw [walk.eq_def, ite_eq_left_of_eq_true _ _ (eq_true h)]
  | case2 r st n h e he =>
    rw [walk.eq_def, ite_eq_right_of_eq_false _ _ (eq_false h)]
    split <;> simp_all
  | case3 r st n h e he e' hs =>
    rw [walk.eq_def, ite_eq_right_of_eq_false _ _ (eq_false h)]
    split <;> simp_all
  | case4 r st n h e he st' hs ih =>
    rw [walk.eq_def, ite_eq_right_of_eq_false _ _ (eq_false h), ih]
    split <;> simp_all

/-- Every chunk read takes eight bytes, except perhaps a last one that is refused. -/
theorem walkCounted_snd (lim : Limits) (r : Reader) (st : State) (n : Nat) :
    8 * (walkCounted lim r st n).2 ≤ 8 * n + r.remaining + 7 := by
  fun_induction walkCounted lim r st n with
  | case1 => dsimp only; omega
  | case2 r st n h => dsimp only; omega
  | case3 r st n h e he =>
    have := readChunk_remaining he
    dsimp only; omega
  | case4 r st n h e he st' hs ih =>
    have := readChunk_remaining he
    omega

/-- Counting does not change the result. -/
theorem decodeCounted_fst (lim : Limits) (b : ByteArray) :
    (decodeCounted lim b).1 = decode lim b := by
  unfold decodeCounted decode
  cases openFile lim b with
  | error _ => rfl
  | ok r =>
    dsimp only
    rw [← walkCounted_fst lim r .start 0]
    split <;> simp_all

/-- `decode` reads at most one chunk for every eight bytes of the file. -/
theorem decodeCounted_snd (lim : Limits) (b : ByteArray) :
    (decodeCounted lim b).2 ≤ b.size / 8 := by
  unfold decodeCounted
  cases hr : openFile lim b with
  | error _ => exact Nat.zero_le _
  | ok r =>
    obtain ⟨_, hb, hp⟩ := openFile_ok hr
    have h1 := walkCounted_snd lim r .start 0
    have h2 := r.stop_le_size
    have h3 := r.pos_le_stop
    rw [hb] at h2
    unfold Reader.remaining at h1
    dsimp only
    split <;> (rename_i h; rw [h] at h1; dsimp only at h1 ⊢; omega)

end LeanGtk.Audio.Wav
