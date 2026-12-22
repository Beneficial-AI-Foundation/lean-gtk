import LeanGtk.Core.Fold
import LeanGtk.Audio.Format

/-!
# PCM buffers and the sample codec (Plan.md §3.5, §4.15 M-1, §5.10)

A `Pcm` is a buffer of whole frames: a stream format (`Audio.Spec`), the interleaved bytes
exactly as an app writes them (`Request.write`), and a proof that the byte count is a whole
number of frames (`Spec.WholeFrames`). This file is the second sentence of M-1, "decoding
then encoding a sample is the identity for each format", on single samples and on buffers.

**Samples.** Inside the toolkit a sample is an `Int` in `[−32768, 32767]`
(`Sample.InRange`, Plan.md §3.5); `Sample.clamp` saturates any `Int` to that range.

* `s16le`: two bytes, low byte first, two's complement (`Sample.decodeS16`,
  `Sample.encodeS16Lo`, `Sample.encodeS16Hi`). Every sample in range is carried exactly.
* `u8`: one unsigned byte with silence at 128. Byte `b` is the sample `(b − 128) · 256`
  (`Sample.decodeU8`), so the 256 values are the multiples of 256 from −32768 to 32512.
  Encoding takes the top byte back: `⌊x / 256⌋ + 128` (`Sample.encodeU8`), which drops the
  low byte (it rounds towards −∞ to a multiple of 256).
* Encoding is total: a value out of range is saturated first, never wrapped.
* `SampleFormat.quantize f x` is what `x` becomes after encoding and decoding in `f`, and
  `SampleFormat.Carries f x` says `f` carries `x` exactly (`quantize f x = x`).

Decoding then encoding is the identity on every byte pattern (`Sample.encodeU8_decodeU8`,
`Sample.encodeS16Lo_decodeS16`, `Sample.encodeS16Hi_decodeS16`, on buffers
`Pcm.ofSamples_samples`); encoding then decoding is `quantize`, the identity on every sample
the format carries (`Pcm.samples_ofSamples`, `Pcm.samples_ofSamples_of_carries`).

**The rate is in the buffer.** `Pcm.spec` is a whole `Audio.Spec`, rate included, although
no byte and no sample value depends on the rate. The reasons: the sizes and `WholeFrames` of
`Audio/Format.lean` apply as they are; a buffer says how long it lasts, so a decoded sound
file, the resampler and a queue capped in time need nothing beside it; and `Pcm.append` asks
for equal specs, which rules out joining buffers of different rates.

**The reference view.** `Pcm.samples` lists the samples of a buffer frame by frame, channel
by channel (stereo: left, then right); `Pcm.sample p f c` is the sample of frame `f` and
channel `c`. `Pcm.ofSamples` encodes a list of samples and `Pcm.ofFn` tabulates a buffer from
a function of frame and channel. Gain, mixing, resampling and conversion are defined on this
view; fast in-place kernels come later beside it (Plan.md §3.6). Everything that runs is a
fold or a tail call. The two functions `SampleFormat.encodeList` and
`SampleFormat.decodeList` describe the byte layout on lists; they are the specification of
the buffer functions, which do not go through lists of bytes.

**Checked construction.** `Pcm.ofBytes` takes untrusted bytes: a size above the limit the
caller names is `Error.limitExceeded`, a partial frame is `Error.malformed`; nothing is
truncated.
-/

namespace LeanGtk.Audio

/-! ## Samples -/

namespace Sample

/-- A value is a sample: it lies in the signed 16-bit range `[−32768, 32767]`
(Plan.md §3.5). -/
def InRange (x : Int) : Prop := -32768 ≤ x ∧ x ≤ 32767

instance (x : Int) : Decidable (InRange x) := by unfold InRange; infer_instance

/-- Saturate a value to the sample range: below −32768 it is −32768, above 32767 it is
32767, otherwise itself. -/
def clamp (x : Int) : Int := max (-32768) (min 32767 x)

/-- A saturated value is a sample. -/
theorem clamp_inRange (x : Int) : InRange (clamp x) := by
  unfold InRange clamp; omega

/-- Saturation changes exactly the values out of range. -/
theorem clamp_eq_self_iff (x : Int) : clamp x = x ↔ InRange x := by
  unfold InRange clamp; omega

/-- Saturation is the identity on samples. -/
theorem clamp_of_inRange {x : Int} (h : InRange x) : clamp x = x :=
  (clamp_eq_self_iff x).mpr h

/-- Saturating twice is saturating once. -/
@[simp] theorem clamp_clamp (x : Int) : clamp (clamp x) = clamp x :=
  clamp_of_inRange (clamp_inRange x)

/-- Silence is a sample. -/
theorem inRange_zero : InRange 0 := by decide

/-! ### Unsigned 8-bit -/

/-- The sample an unsigned 8-bit byte stands for: `(b − 128) · 256`. Byte 128 is silence,
byte 0 is −32768 and byte 255 is 32512. -/
def decodeU8 (b : UInt8) : Int := ((b.toNat : Int) - 128) * 256

/-- The unsigned 8-bit byte of a value: the top byte of the saturated value,
`⌊clamp x / 256⌋ + 128`. The low byte is dropped. -/
def encodeU8 (x : Int) : UInt8 := UInt8.ofNat (clamp x / 256 + 128).toNat

/-- A decoded byte is a sample. -/
theorem decodeU8_inRange (b : UInt8) : InRange (decodeU8 b) := by
  have hb := b.toNat_lt
  unfold InRange decodeU8; omega

/-- A decoded byte is a multiple of 256. -/
theorem decodeU8_emod (b : UInt8) : decodeU8 b % 256 = 0 := by
  unfold decodeU8; omega

/-- M-1: decoding then encoding is the identity on every byte. -/
@[simp] theorem encodeU8_decodeU8 (b : UInt8) : encodeU8 (decodeU8 b) = b := by
  have hb := b.toNat_lt
  apply UInt8.toNat_inj.mp
  simp only [encodeU8, decodeU8, clamp, UInt8.toNat_ofNat']
  omega

/-- Encoding then decoding saturates and clears the low byte. -/
theorem decodeU8_encodeU8 (x : Int) : decodeU8 (encodeU8 x) = clamp x / 256 * 256 := by
  simp only [encodeU8, decodeU8, clamp, UInt8.toNat_ofNat']
  omega

/-- Different bytes are different samples. -/
theorem decodeU8_inj {a b : UInt8} (h : decodeU8 a = decodeU8 b) : a = b := by
  rw [← encodeU8_decodeU8 a, h, encodeU8_decodeU8]

/-! ### Signed 16-bit, little-endian -/

/-- The sample two bytes stand for, low byte first, in two's complement:
`lo + 256 · hi`, less 65536 when that is 32768 or more. -/
def decodeS16 (lo hi : UInt8) : Int :=
  let u := lo.toNat + hi.toNat * 256
  if u < 32768 then (u : Int) else (u : Int) - 65536

/-- The low byte of a value in signed 16-bit: the saturated value modulo 256. -/
def encodeS16Lo (x : Int) : UInt8 := UInt8.ofNat (clamp x % 256).toNat

/-- The high byte of a value in signed 16-bit: `⌊clamp x / 256⌋` modulo 256. -/
def encodeS16Hi (x : Int) : UInt8 := UInt8.ofNat (clamp x / 256 % 256).toNat

/-- Two decoded bytes are a sample. -/
theorem decodeS16_inRange (lo hi : UInt8) : InRange (decodeS16 lo hi) := by
  have h1 := lo.toNat_lt
  have h2 := hi.toNat_lt
  simp only [InRange, decodeS16]
  split <;> omega

/-- M-1: decoding then encoding gives back the low byte, for every two bytes. -/
@[simp] theorem encodeS16Lo_decodeS16 (lo hi : UInt8) : encodeS16Lo (decodeS16 lo hi) = lo := by
  have h1 := lo.toNat_lt
  have h2 := hi.toNat_lt
  apply UInt8.toNat_inj.mp
  simp only [encodeS16Lo, decodeS16, clamp, UInt8.toNat_ofNat']
  split <;> omega

/-- M-1: decoding then encoding gives back the high byte, for every two bytes. -/
@[simp] theorem encodeS16Hi_decodeS16 (lo hi : UInt8) : encodeS16Hi (decodeS16 lo hi) = hi := by
  have h1 := lo.toNat_lt
  have h2 := hi.toNat_lt
  apply UInt8.toNat_inj.mp
  simp only [encodeS16Hi, decodeS16, clamp, UInt8.toNat_ofNat']
  split <;> omega

/-- Encoding then decoding saturates: it is the identity on every sample. -/
theorem decodeS16_encodeS16 (x : Int) :
    decodeS16 (encodeS16Lo x) (encodeS16Hi x) = clamp x := by
  simp only [encodeS16Hi, encodeS16Lo, decodeS16, clamp, UInt8.toNat_ofNat']
  split <;> omega

/-- Different byte pairs are different samples. -/
theorem decodeS16_inj {lo hi lo' hi' : UInt8} (h : decodeS16 lo hi = decodeS16 lo' hi') :
    lo = lo' ∧ hi = hi' := by
  constructor
  · rw [← encodeS16Lo_decodeS16 lo hi, h, encodeS16Lo_decodeS16]
  · rw [← encodeS16Hi_decodeS16 lo hi, h, encodeS16Hi_decodeS16]

end Sample

/-! ## Lists -/

/-- Induction over a list two elements at a time. -/
theorem pairs_induction {α : Type} {P : List α → Prop} (nil : P [])
    (single : ∀ a, P [a]) (step : ∀ a b l, P l → P (a :: b :: l)) : ∀ l, P l
  | [] => nil
  | [a] => single a
  | a :: b :: l => step a b l (pairs_induction nil single step l)

/-- Reading every index of a list gives the list back. -/
theorem map_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun k => l.getD k d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-- The bytes of a byte array as a list are as many as its size. -/
theorem length_data_toList (b : ByteArray) : b.data.toList.length = b.size := by
  rw [Array.length_toList]; rfl

/-- Two byte arrays with the same bytes are equal. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- The samples of a list of signed 16-bit bytes, two bytes at a time; a last odd byte is
not a sample. A specification: buffers are read with `SampleFormat.decodeAt`, and compiled
code that calls this runs the tail-recursive `decodePairsTR` instead. -/
def decodePairs : List UInt8 → List Int
  | lo :: hi :: bs => Sample.decodeS16 lo hi :: decodePairs bs
  | _ => []

/-- The loop of `decodePairsTR`: the samples so far are in `acc`. -/
def decodePairsTR.go : List UInt8 → Array Int → List Int
  | lo :: hi :: bs, acc => decodePairsTR.go bs (acc.push (Sample.decodeS16 lo hi))
  | _, acc => acc.toList

/-- `decodePairs` as a tail call, so that a long list cannot overflow the stack. -/
def decodePairsTR (bs : List UInt8) : List Int := decodePairsTR.go bs #[]

/-- The loop of `decodePairsTR` appends the samples of the list to those it has. -/
theorem decodePairsTR_go (bs : List UInt8) (acc : Array Int) :
    decodePairsTR.go bs acc = acc.toList ++ decodePairs bs := by
  induction bs using pairs_induction generalizing acc with
  | nil => simp [decodePairsTR.go, decodePairs]
  | single a => simp [decodePairsTR.go, decodePairs]
  | step a b l ih => simp [decodePairsTR.go, decodePairs, ih]

/-- Compiled code runs the tail-recursive twin (Plan.md §3.6). -/
@[csimp] theorem decodePairs_eq_decodePairsTR : @decodePairs = @decodePairsTR := by
  funext bs
  simp [decodePairsTR, decodePairsTR_go]

/-- Two bytes make one sample. -/
theorem length_decodePairs (bs : List UInt8) : (decodePairs bs).length = bs.length / 2 := by
  induction bs using pairs_induction with
  | nil => rfl
  | single a => simp [decodePairs]
  | step a b l ih => simp only [decodePairs, List.length_cons, ih]; omega

/-- Sample `k` of a list of signed 16-bit bytes is made of bytes `2k` and `2k + 1`. -/
theorem getD_decodePairs (bs : List UInt8) (k : Nat) :
    (decodePairs bs).getD k 0 =
      if 2 * k + 1 < bs.length then Sample.decodeS16 (bs.getD (2 * k) 0) (bs.getD (2 * k + 1) 0)
      else 0 := by
  induction bs using pairs_induction generalizing k with
  | nil => simp [decodePairs]
  | single a => simp [decodePairs]
  | step a b l ih =>
    cases k with
    | zero => simp [decodePairs]
    | succ k =>
      have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      simp only [decodePairs, List.getD_cons_succ, ih, e, List.length_cons]
      by_cases h : 2 * k + 1 < l.length
      · have h' : 2 * k + 1 + 1 + 1 < l.length + 1 + 1 := by omega
        simp [h, h']
      · have h' : ¬ 2 * k + 1 + 1 + 1 < l.length + 1 + 1 := by omega
        simp [h, h']

/-- After an even number of bytes, the samples of what follows are simply appended. -/
theorem decodePairs_append {bs : List UInt8} (h : bs.length % 2 = 0) (cs : List UInt8) :
    decodePairs (bs ++ cs) = decodePairs bs ++ decodePairs cs := by
  induction bs using pairs_induction with
  | nil => simp [decodePairs]
  | single a => simp at h
  | step a b l ih =>
    have h' : l.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp [decodePairs, ih h']

/-- The first `k` samples are in the first `2k` bytes. -/
theorem decodePairs_take (bs : List UInt8) (k : Nat) :
    decodePairs (bs.take (k * 2)) = (decodePairs bs).take k := by
  induction bs using pairs_induction generalizing k with
  | nil => simp [decodePairs]
  | single a => cases k <;> simp [decodePairs, Nat.succ_mul]
  | step a b l ih =>
    cases k with
    | zero => simp [decodePairs]
    | succ k => simp [decodePairs, Nat.succ_mul, ih]

/-- The samples after the first `k` are in the bytes after the first `2k`. -/
theorem decodePairs_drop (bs : List UInt8) (k : Nat) :
    decodePairs (bs.drop (k * 2)) = (decodePairs bs).drop k := by
  induction bs using pairs_induction generalizing k with
  | nil => simp [decodePairs]
  | single a => cases k <;> simp [decodePairs, Nat.succ_mul]
  | step a b l ih =>
    cases k with
    | zero => simp [decodePairs]
    | succ k => simp [decodePairs, Nat.succ_mul, ih]

/-- Every sample of a list of signed 16-bit bytes is in range. -/
theorem inRange_of_mem_decodePairs (bs : List UInt8) :
    ∀ x ∈ decodePairs bs, Sample.InRange x := by
  induction bs using pairs_induction with
  | nil => simp [decodePairs]
  | single a => simp [decodePairs]
  | step a b l ih =>
    intro x hx
    simp only [decodePairs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Sample.decodeS16_inRange a b
    · exact ih x hx

namespace SampleFormat

/-! ## The codec of a format -/

/-- The byte that is silence: 128 for `u8`, 0 for `s16le`. -/
def silenceByte : SampleFormat → UInt8
  | .u8 => 128
  | .s16le => 0

/-- The bytes of one value, in stream order: one byte for `u8`, low then high byte for
`s16le`. A value out of range is saturated first. -/
def encode : SampleFormat → Int → List UInt8
  | .u8, x => [Sample.encodeU8 x]
  | .s16le, x => [Sample.encodeS16Lo x, Sample.encodeS16Hi x]

/-- Append the bytes of one value to a buffer (`toList_push`); in place when the buffer is
unshared. -/
def push : SampleFormat → ByteArray → Int → ByteArray
  | .u8, b, x => b.push (Sample.encodeU8 x)
  | .s16le, b, x => (b.push (Sample.encodeS16Lo x)).push (Sample.encodeS16Hi x)

/-- What a value becomes after encoding and decoding: saturated, and for `u8` rounded
towards −∞ to a multiple of 256 (`decodeList_encodeList`). -/
def quantize : SampleFormat → Int → Int
  | .u8, x => Sample.clamp x / 256 * 256
  | .s16le, x => Sample.clamp x

/-- The format carries a value exactly: it is a sample, and for `u8` a multiple of 256. -/
def Carries (f : SampleFormat) (x : Int) : Prop :=
  Sample.InRange x ∧ (f = .u8 → x % 256 = 0)

instance (f : SampleFormat) (x : Int) : Decidable (f.Carries x) := by
  unfold Carries; infer_instance

/-- The bytes of a list of values, one after the other. A specification: buffers are built
with `encodeSamples` (`toList_encodeSamples`). -/
def encodeList (f : SampleFormat) (xs : List Int) : List UInt8 := xs.flatMap f.encode

/-- The samples of a list of bytes; a tail shorter than one sample is not a sample. A
specification: buffers are read with `decodeAt` (`decodeAt_eq_getD`). -/
def decodeList : SampleFormat → List UInt8 → List Int
  | .u8, bs => bs.map Sample.decodeU8
  | .s16le, bs => decodePairs bs

/-- Sample `k` of a byte buffer, or 0 past the last whole sample. For `u8` it is byte `k`;
for `s16le` it is bytes `2k` (low) and `2k + 1` (high). -/
def decodeAt : SampleFormat → ByteArray → Nat → Int
  | .u8, b, k => if h : k < b.size then Sample.decodeU8 b[k] else 0
  | .s16le, b, k =>
    if h : 2 * k + 1 < b.size then
      Sample.decodeS16 (b[2 * k]'(Nat.lt_of_succ_lt h)) (b[2 * k + 1]'h)
    else 0

/-- The bytes of a list of values, in one buffer: a tail-recursive fold that pushes each
value's bytes onto a buffer of the right capacity. -/
def encodeSamples (f : SampleFormat) (xs : List Int) : ByteArray :=
  xs.foldl f.push (ByteArray.emptyWithCapacity (xs.length * f.width))

/-! ### Single values -/

/-- A value takes `width` bytes. -/
@[simp] theorem length_encode (f : SampleFormat) (x : Int) : (f.encode x).length = f.width := by
  cases f <;> rfl

/-- A quantised value is a sample. -/
theorem quantize_inRange (f : SampleFormat) (x : Int) : Sample.InRange (f.quantize x) := by
  cases f <;> simp only [quantize, Sample.InRange, Sample.clamp] <;> omega

/-- Quantising changes exactly the values the format does not carry. -/
theorem quantize_eq_self_iff (f : SampleFormat) (x : Int) : f.quantize x = x ↔ f.Carries x := by
  cases f <;> simp only [quantize, Carries, Sample.InRange, Sample.clamp] <;> simp <;> omega

/-- Quantising is the identity on the values the format carries. -/
theorem quantize_of_carries {f : SampleFormat} {x : Int} (h : f.Carries x) : f.quantize x = x :=
  (f.quantize_eq_self_iff x).mpr h

/-- The format carries every quantised value. -/
theorem carries_quantize (f : SampleFormat) (x : Int) : f.Carries (f.quantize x) := by
  cases f <;> simp only [quantize, Carries, Sample.InRange, Sample.clamp] <;> simp <;> omega

/-- Quantising twice is quantising once. -/
@[simp] theorem quantize_quantize (f : SampleFormat) (x : Int) :
    f.quantize (f.quantize x) = f.quantize x :=
  quantize_of_carries (f.carries_quantize x)

/-- Signed 16-bit carries every sample. -/
theorem carries_s16le {x : Int} (h : Sample.InRange x) : SampleFormat.s16le.Carries x :=
  ⟨h, fun e => by cases e⟩

/-- A value a format carries is a sample. -/
theorem Carries.inRange {f : SampleFormat} {x : Int} (h : f.Carries x) : Sample.InRange x := h.1

/-- Every format carries silence. -/
theorem carries_zero (f : SampleFormat) : f.Carries 0 := ⟨Sample.inRange_zero, fun _ => rfl⟩

/-- Quantising silence changes nothing. -/
@[simp] theorem quantize_zero (f : SampleFormat) : f.quantize 0 = 0 :=
  quantize_of_carries f.carries_zero

/-- Unsigned 8-bit loses less than one of its steps, downwards: the quantised sample is at
most the sample and more than the sample less 256. -/
theorem quantize_u8_bounds {x : Int} (h : Sample.InRange x) :
    SampleFormat.u8.quantize x ≤ x ∧ x < SampleFormat.u8.quantize x + 256 := by
  simp only [quantize, Sample.InRange, Sample.clamp] at *; omega

/-- Silence encodes to the silence byte, `width` times. -/
theorem encode_zero (f : SampleFormat) : f.encode 0 = List.replicate f.width f.silenceByte := by
  cases f <;> decide

/-! ### Lists of values -/

/-- No values take no bytes. -/
@[simp] theorem encodeList_nil (f : SampleFormat) : f.encodeList [] = [] := rfl

/-- The bytes of a list start with the bytes of its first value. -/
theorem encodeList_cons (f : SampleFormat) (x : Int) (xs : List Int) :
    f.encodeList (x :: xs) = f.encode x ++ f.encodeList xs := by
  simp [encodeList]

/-- The bytes of two lists, one after the other. -/
theorem encodeList_append (f : SampleFormat) (xs ys : List Int) :
    f.encodeList (xs ++ ys) = f.encodeList xs ++ f.encodeList ys := by
  simp [encodeList]

/-- `n` values take `n · width` bytes. -/
theorem length_encodeList (f : SampleFormat) (xs : List Int) :
    (f.encodeList xs).length = xs.length * f.width := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [encodeList_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- `n` bytes hold `n / width` whole samples. -/
theorem length_decodeList (f : SampleFormat) (bs : List UInt8) :
    (f.decodeList bs).length = bs.length / f.width := by
  cases f
  · simp [decodeList, width]
  · simp [decodeList, width, length_decodePairs]

/-- Every decoded sample is in range. -/
theorem inRange_of_mem_decodeList (f : SampleFormat) (bs : List UInt8) :
    ∀ x ∈ f.decodeList bs, Sample.InRange x := by
  cases f
  · intro x hx
    simp only [decodeList, List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact Sample.decodeU8_inRange b
  · exact inRange_of_mem_decodePairs bs

/-- The format carries every decoded sample. -/
theorem carries_of_mem_decodeList (f : SampleFormat) (bs : List UInt8) :
    ∀ x ∈ f.decodeList bs, f.Carries x := by
  intro x hx
  refine ⟨f.inRange_of_mem_decodeList bs x hx, ?_⟩
  rintro rfl
  simp only [decodeList, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact Sample.decodeU8_emod b

/-- After a whole number of samples, the samples of what follows are simply appended. -/
theorem decodeList_append (f : SampleFormat) {bs : List UInt8} (h : bs.length % f.width = 0)
    (cs : List UInt8) : f.decodeList (bs ++ cs) = f.decodeList bs ++ f.decodeList cs := by
  cases f
  · simp [decodeList]
  · exact decodePairs_append h cs

/-- The first `k` samples are in the first `k · width` bytes. -/
theorem decodeList_take (f : SampleFormat) (bs : List UInt8) (k : Nat) :
    f.decodeList (bs.take (k * f.width)) = (f.decodeList bs).take k := by
  cases f
  · simp [decodeList, width, List.map_take]
  · exact decodePairs_take bs k

/-- The samples after the first `k` are in the bytes after the first `k · width`. -/
theorem decodeList_drop (f : SampleFormat) (bs : List UInt8) (k : Nat) :
    f.decodeList (bs.drop (k * f.width)) = (f.decodeList bs).drop k := by
  cases f
  · simp [decodeList, width, List.map_drop]
  · exact decodePairs_drop bs k

/-- Encoding then decoding a list quantises each value. -/
theorem decodeList_encodeList (f : SampleFormat) (xs : List Int) :
    f.decodeList (f.encodeList xs) = xs.map f.quantize := by
  induction xs with
  | nil => cases f <;> rfl
  | cons x xs ih =>
    cases f
    · simp only [decodeList] at ih
      simp [encodeList_cons, decodeList, encode, quantize, Sample.decodeU8_encodeU8, ih]
    · simp only [decodeList] at ih
      simp [encodeList_cons, decodeList, encode, quantize, decodePairs,
        Sample.decodeS16_encodeS16, ih]

/-- M-1: decoding then encoding is the identity on every whole number of samples. -/
theorem encodeList_decodeList (f : SampleFormat) {bs : List UInt8}
    (h : bs.length % f.width = 0) : f.encodeList (f.decodeList bs) = bs := by
  cases f
  · induction bs with
    | nil => rfl
    | cons b bs ih =>
      have ih' := ih (Nat.mod_one _)
      simp only [decodeList] at ih'
      simp [decodeList, encodeList_cons, encode, ih']
  · induction bs using pairs_induction with
    | nil => rfl
    | single a => simp [width] at h
    | step a b l ih =>
      have h' : l.length % SampleFormat.s16le.width = 0 := by
        simp only [List.length_cons, width] at h ⊢; omega
      have ih' := ih h'
      simp only [decodeList] at ih'
      simp [decodeList, decodePairs, encodeList_cons, encode, ih']

/-- Silence, encoded, is the silence byte throughout. -/
theorem encodeList_replicate_zero (f : SampleFormat) (n : Nat) :
    f.encodeList (List.replicate n 0) = List.replicate (n * f.width) f.silenceByte := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, encodeList_cons, ih, encode_zero, List.replicate_append_replicate,
      Nat.succ_mul, Nat.add_comm]

/-- Pushing a value appends its bytes. -/
theorem toList_push (f : SampleFormat) (b : ByteArray) (x : Int) :
    (f.push b x).data.toList = b.data.toList ++ f.encode x := by
  cases f <;> simp [push, encode, ByteArray.data_push]

/-- Folding `push` over a list appends the bytes of the list. -/
theorem toList_foldl_push (f : SampleFormat) (xs : List Int) (b : ByteArray) :
    (xs.foldl f.push b).data.toList = b.data.toList ++ f.encodeList xs := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, toList_push, encodeList_cons, List.append_assoc]

/-- The buffer `encodeSamples` builds holds exactly the bytes of the list. -/
theorem toList_encodeSamples (f : SampleFormat) (xs : List Int) :
    (f.encodeSamples xs).data.toList = f.encodeList xs := by
  unfold encodeSamples
  rw [toList_foldl_push]
  rfl

/-- `n` values make a buffer of `n · width` bytes. -/
theorem size_encodeSamples (f : SampleFormat) (xs : List Int) :
    (f.encodeSamples xs).size = xs.length * f.width := by
  rw [← length_data_toList, toList_encodeSamples, length_encodeList]

/-- Reading sample `k` of a buffer is reading index `k` of its decoded list. -/
theorem decodeAt_eq_getD (f : SampleFormat) (b : ByteArray) (k : Nat) :
    f.decodeAt b k = (f.decodeList b.data.toList).getD k 0 := by
  have hs := length_data_toList b
  cases f
  · simp only [decodeAt, decodeList]
    by_cases h : k < b.size
    · simp [h, List.getD_eq_getElem?_getD, ByteArray.getElem_eq_getElem_data]
    · simp [h, List.getD_eq_getElem?_getD]
  · simp only [decodeAt, decodeList, getD_decodePairs, hs]
    by_cases h : 2 * k + 1 < b.size
    · have h1 : 2 * k < b.size := by omega
      simp [h, h1, List.getD_eq_getElem?_getD, ByteArray.getElem_eq_getElem_data]
    · simp [h]

end SampleFormat

/-! ## Filling -/

/-- A buffer of `n` bytes, each `v`: one pre-sized allocation filled by a tail-recursive
fold. -/
def fillBytes (n : Nat) (v : UInt8) : ByteArray :=
  Fold.range 0 n (ByteArray.emptyWithCapacity n) fun b _ => b.push v

/-- Pushing `v` once for each element of a list appends that many copies of `v`. -/
theorem toList_foldl_push_const (v : UInt8) (l : List Nat) (b : ByteArray) :
    (l.foldl (fun b _ => b.push v) b).data.toList =
      b.data.toList ++ List.replicate l.length v := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [ByteArray.data_push, List.replicate_succ]

/-- `fillBytes n v` is `n` copies of `v`. -/
theorem toList_fillBytes (n : Nat) (v : UInt8) :
    (fillBytes n v).data.toList = List.replicate n v := by
  unfold fillBytes
  rw [Fold.range_eq_list_foldl, toList_foldl_push_const]
  have e : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl
  simp [e]

/-- `fillBytes n v` has `n` bytes. -/
@[simp] theorem size_fillBytes (n : Nat) (v : UInt8) : (fillBytes n v).size = n := by
  rw [← length_data_toList, toList_fillBytes, List.length_replicate]

/-! ## Buffers of whole frames -/

/-- A PCM buffer of whole frames: the stream format, the interleaved bytes as an app writes
them (frame by frame; in a stereo frame left, then right; in a signed 16-bit sample low byte,
then high byte), and the proof that the bytes are a whole number of frames. The rate is part
of the format, although no byte depends on it (see the module doc). -/
@[ext] structure Pcm where
  /-- Rate, channel layout and sample encoding. -/
  spec : Spec
  /-- The interleaved bytes. -/
  bytes : ByteArray
  /-- The bytes are a whole number of frames. -/
  whole : spec.WholeFrames bytes.size

namespace Pcm

/-- Buffers are equal exactly when their formats and their bytes are. -/
instance : DecidableEq Pcm := fun p q =>
  decidable_of_iff (p.spec = q.spec ∧ p.bytes = q.bytes)
    ⟨fun h => Pcm.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-! ### Sizes -/

/-- The frames in the buffer. -/
def frames (p : Pcm) : Nat := p.spec.framesOfBytes p.bytes.size

/-- The samples in the buffer: one per channel for each frame. -/
def sampleCount (p : Pcm) : Nat := p.frames * p.spec.channels.count

/-- A buffer has exactly the bytes of its frames. -/
theorem size_eq (p : Pcm) : p.bytes.size = p.spec.bytesOfFrames p.frames :=
  ((p.spec.wholeFrames_iff _).mp p.whole).symm

/-- M-1 for buffers: `bytes = frames · channels · width`. -/
theorem size_eq_frames_channels_width (p : Pcm) :
    p.bytes.size = p.frames * p.spec.channels.count * p.spec.format.width := by
  rw [size_eq, Spec.bytesOfFrames_eq]

/-- A buffer has `width` bytes for each of its samples. -/
theorem size_eq_sampleCount (p : Pcm) : p.bytes.size = p.sampleCount * p.spec.format.width :=
  p.size_eq_frames_channels_width

/-- A buffer with the bytes of `n` frames has `n` frames. -/
theorem frames_eq_of_size {p : Pcm} {n : Nat} (h : p.bytes.size = p.spec.bytesOfFrames n) :
    p.frames = n := by
  unfold frames
  rw [h, Spec.framesOfBytes_bytesOfFrames]

/-- The bytes of a buffer are a whole number of samples. -/
theorem size_mod_width (p : Pcm) : p.bytes.size % p.spec.format.width = 0 := by
  rw [size_eq_sampleCount]; exact Nat.mul_mod_left _ _

/-- A sample count that is a whole number of frames takes a whole number of frames in
bytes. -/
theorem wholeFrames_mul_width (s : Spec) {n : Nat} (h : n % s.channels.count = 0) :
    s.WholeFrames (n * s.format.width) := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  rw [Spec.wholeFrames_iff_exists]
  refine ⟨q, ?_⟩
  rw [hq, Spec.bytesOfFrames_eq, Nat.mul_comm s.channels.count q]

/-! ### The checked constructor -/

/-- The error `ofBytes` gives for bytes that end inside a frame. Its offset is where the
partial frame starts. -/
def partialFrame (s : Spec) (size : Nat) : Error :=
  .malformed "pcm" (s.bytesOfFrames (s.framesOfBytes size))
    s!"{s.tailBytes size} bytes after the last whole frame; a frame is {s.frameBytes} bytes"

/-- The checked constructor for untrusted bytes: `.ok` with the bytes unchanged exactly when
their size is within the limit `kind` of `lim` and is a whole number of frames of `s`
(`ofBytes_eq_ok_iff`). A size above the limit is `Error.limitExceeded kind size bound`
(`ofBytes_of_size_gt`); otherwise a partial frame is `partialFrame` (`ofBytes_of_partial`).
Nothing is truncated or padded. The caller names the limit: `LimitKind.audioWrite` for a
write request, `LimitKind.audioClip` for a sound file. -/
def ofBytes (lim : Limits) (kind : LimitKind) (s : Spec) (b : ByteArray) : Result Pcm := do
  lim.check kind b.size
  if h : s.WholeFrames b.size then .ok ⟨s, b, h⟩ else .error (partialFrame s b.size)

/-- `ofBytes` in closed form: the limit is tested first, then the frame boundary. -/
theorem ofBytes_eq (lim : Limits) (kind : LimitKind) (s : Spec) (b : ByteArray) :
    ofBytes lim kind s b =
      if lim.get kind < b.size then .error (.limitExceeded kind b.size (lim.get kind))
      else if h : s.WholeFrames b.size then .ok ⟨s, b, h⟩
      else .error (partialFrame s b.size) := by
  unfold ofBytes Limits.check
  by_cases h : b.size ≤ lim.get kind
  · have h' : ¬ lim.get kind < b.size := by omega
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : lim.get kind < b.size := by omega
    simp only [h, h', ↓reduceIte]
    rfl

/-- `ofBytes` succeeds exactly on a whole number of frames within the limit, and the buffer
it returns has the given format and the given bytes. -/
theorem ofBytes_eq_ok_iff (lim : Limits) (kind : LimitKind) (s : Spec) (b : ByteArray)
    (p : Pcm) :
    ofBytes lim kind s b = .ok p ↔
      b.size ≤ lim.get kind ∧ s.WholeFrames b.size ∧ p.spec = s ∧ p.bytes = b := by
  rw [ofBytes_eq]
  by_cases h1 : lim.get kind < b.size
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · by_cases h2 : s.WholeFrames b.size
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Except.ok.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨by omega, rfl, rfl⟩
      · rintro ⟨_, hs, hb⟩; exact (Pcm.ext hs hb).symm
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, reduceCtorEq, false_iff]
      intro h; exact h.2.1

/-- Bytes above the limit are refused with an error that names the limit, the size and the
bound. -/
theorem ofBytes_of_size_gt {lim : Limits} {kind : LimitKind} {b : ByteArray} (s : Spec)
    (h : lim.get kind < b.size) :
    ofBytes lim kind s b = .error (.limitExceeded kind b.size (lim.get kind)) := by
  rw [ofBytes_eq]; simp only [h, ↓reduceIte]

/-- Bytes within the limit that end inside a frame are refused with `partialFrame`. -/
theorem ofBytes_of_partial {lim : Limits} {kind : LimitKind} {s : Spec} {b : ByteArray}
    (hle : b.size ≤ lim.get kind) (h : ¬ s.WholeFrames b.size) :
    ofBytes lim kind s b = .error (partialFrame s b.size) := by
  have h1 : ¬ lim.get kind < b.size := by omega
  rw [ofBytes_eq]; simp only [h1, h, ↓reduceIte, ↓reduceDIte]

/-- Whole frames within the limit are accepted unchanged. -/
theorem ofBytes_of_whole {lim : Limits} {kind : LimitKind} {s : Spec} {b : ByteArray}
    (hle : b.size ≤ lim.get kind) (h : s.WholeFrames b.size) :
    ofBytes lim kind s b = .ok ⟨s, b, h⟩ :=
  (ofBytes_eq_ok_iff lim kind s b _).mpr ⟨hle, h, rfl, rfl⟩

/-! ### Construction and slices -/

/-- The buffer with no frames. -/
def empty (s : Spec) : Pcm := ⟨s, ByteArray.empty, s.wholeFrames_zero⟩

/-- `p` followed by `q`. Both must have the same format, rate included. -/
def append (p q : Pcm) (h : q.spec = p.spec) : Pcm :=
  ⟨p.spec, p.bytes ++ q.bytes, by
    rw [ByteArray.size_append]
    exact p.whole.add (h ▸ q.whole)⟩

/-- A slice of whole frames ends on a frame boundary. -/
theorem wholeFrames_extract (p : Pcm) (start stop : Nat) :
    p.spec.WholeFrames
      (p.bytes.extract (p.spec.bytesOfFrames start) (p.spec.bytesOfFrames stop)).size := by
  rw [ByteArray.size_extract, p.size_eq]
  unfold Spec.bytesOfFrames
  by_cases h : stop ≤ p.frames
  · rw [Nat.min_eq_left (Nat.mul_le_mul_right _ h), ← Nat.sub_mul]
    exact p.spec.wholeFrames_bytesOfFrames _
  · rw [Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega)), ← Nat.sub_mul]
    exact p.spec.wholeFrames_bytesOfFrames _

/-- The frames from `start` up to but not including `stop`; frames past the end are not
there, so the slice is shorter (`frames_extract`). -/
def extract (p : Pcm) (start stop : Nat) : Pcm :=
  ⟨p.spec, p.bytes.extract (p.spec.bytesOfFrames start) (p.spec.bytesOfFrames stop),
    p.wholeFrames_extract start stop⟩

/-- The first `n` frames, or the whole buffer when it has fewer. -/
def take (p : Pcm) (n : Nat) : Pcm := p.extract 0 n

/-- The buffer without its first `n` frames; empty when it has no more than `n`. -/
def drop (p : Pcm) (n : Nat) : Pcm := p.extract n p.frames

/-- `n` frames of silence: byte 128 throughout for `u8`, zero bytes for `s16le`. -/
def silence (s : Spec) (n : Nat) : Pcm :=
  ⟨s, fillBytes (s.bytesOfFrames n) s.format.silenceByte, by
    rw [size_fillBytes]
    exact s.wholeFrames_bytesOfFrames n⟩

/-- The buffer that holds the given values, encoded in order (frame by frame, channel by
channel). The list must be a whole number of frames; each value is saturated and, for `u8`,
loses its low byte (`samples_ofSamples`). -/
def ofSamples (s : Spec) (xs : List Int) (h : xs.length % s.channels.count = 0) : Pcm :=
  ⟨s, s.format.encodeSamples xs, by
    rw [SampleFormat.size_encodeSamples]
    exact wholeFrames_mul_width s h⟩

/-- The buffer of `n` frames whose sample of frame `f` and channel `c` is `g f c`, encoded
(`sample_ofFn`). -/
def ofFn (s : Spec) (n : Nat) (g : Nat → Nat → Int) : Pcm :=
  ofSamples s
    ((List.range (n * s.channels.count)).map fun k =>
      g (k / s.channels.count) (k % s.channels.count))
    (by rw [List.length_map, List.length_range]; exact Nat.mul_mod_left _ _)

/-- The empty buffer has the given format. -/
@[simp] theorem spec_empty (s : Spec) : (empty s).spec = s := rfl

/-- Appending keeps the format of the first buffer, which is also that of the second. -/
@[simp] theorem spec_append (p q : Pcm) (h : q.spec = p.spec) : (p.append q h).spec = p.spec :=
  rfl

/-- A slice keeps the format. -/
@[simp] theorem spec_extract (p : Pcm) (a b : Nat) : (p.extract a b).spec = p.spec := rfl

/-- `take` keeps the format. -/
@[simp] theorem spec_take (p : Pcm) (n : Nat) : (p.take n).spec = p.spec := rfl

/-- `drop` keeps the format. -/
@[simp] theorem spec_drop (p : Pcm) (n : Nat) : (p.drop n).spec = p.spec := rfl

/-- Silence has the given format. -/
@[simp] theorem spec_silence (s : Spec) (n : Nat) : (silence s n).spec = s := rfl

/-- A buffer made from samples has the given format. -/
@[simp] theorem spec_ofSamples (s : Spec) (xs : List Int) (h : xs.length % s.channels.count = 0) :
    (ofSamples s xs h).spec = s := rfl

/-- A tabulated buffer has the given format. -/
@[simp] theorem spec_ofFn (s : Spec) (n : Nat) (g : Nat → Nat → Int) : (ofFn s n g).spec = s :=
  rfl

/-! ### Frame counts -/

/-- The empty buffer has no frames. -/
@[simp] theorem frames_empty (s : Spec) : (empty s).frames = 0 :=
  frames_eq_of_size (by simp [empty])

/-- Appending adds the frame counts. -/
@[simp] theorem frames_append (p q : Pcm) (h : q.spec = p.spec) :
    (p.append q h).frames = p.frames + q.frames :=
  frames_eq_of_size (by
    show (p.bytes ++ q.bytes).size = p.spec.bytesOfFrames (p.frames + q.frames)
    rw [ByteArray.size_append, p.size_eq, q.size_eq, h, Spec.bytesOfFrames_add])

/-- A slice has the frames between its bounds that exist. -/
theorem frames_extract (p : Pcm) (start stop : Nat) :
    (p.extract start stop).frames = min stop p.frames - start :=
  frames_eq_of_size (by
    show (p.bytes.extract _ _).size = p.spec.bytesOfFrames (min stop p.frames - start)
    rw [ByteArray.size_extract, p.size_eq]
    unfold Spec.bytesOfFrames
    by_cases h : stop ≤ p.frames
    · rw [Nat.min_eq_left (Nat.mul_le_mul_right _ h), Nat.min_eq_left h, Nat.sub_mul]
    · rw [Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega)), Nat.min_eq_right (by omega),
        Nat.sub_mul])

/-- `take n` has `n` frames, or all of them when there are fewer. -/
theorem frames_take (p : Pcm) (n : Nat) : (p.take n).frames = min n p.frames := by
  unfold take; rw [frames_extract]; omega

/-- `drop n` has the frames after the first `n`. -/
theorem frames_drop (p : Pcm) (n : Nat) : (p.drop n).frames = p.frames - n := by
  unfold drop; rw [frames_extract]; omega

/-- `silence s n` has `n` frames. -/
@[simp] theorem frames_silence (s : Spec) (n : Nat) : (silence s n).frames = n :=
  frames_eq_of_size (size_fillBytes _ _)

/-- A buffer made from samples has one frame for every `channels` samples. -/
theorem frames_ofSamples (s : Spec) (xs : List Int) (h : xs.length % s.channels.count = 0) :
    (ofSamples s xs h).frames = xs.length / s.channels.count :=
  frames_eq_of_size (by
    show (s.format.encodeSamples xs).size = _
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    rw [SampleFormat.size_encodeSamples, hq, Nat.mul_div_cancel_left _ s.channels.count_pos,
      Spec.bytesOfFrames_eq, Nat.mul_comm s.channels.count q]
    rfl)

/-- `ofFn s n g` has `n` frames. -/
@[simp] theorem frames_ofFn (s : Spec) (n : Nat) (g : Nat → Nat → Int) :
    (ofFn s n g).frames = n := by
  unfold ofFn
  rw [frames_ofSamples, List.length_map, List.length_range,
    Nat.mul_div_cancel _ s.channels.count_pos]

/-! ### The reference view: samples -/

/-- Sample `k` of the buffer in stream order (frame by frame, channel by channel), or 0 past
the end. -/
def sampleAt (p : Pcm) (k : Nat) : Int := p.spec.format.decodeAt p.bytes k

/-- The sample of frame `f` and channel `c` (0 is the only channel of mono and the left
channel of stereo, 1 is the right channel); 0 for a frame or a channel that is not there. -/
def sample (p : Pcm) (f c : Nat) : Int :=
  if c < p.spec.channels.count then p.sampleAt (f * p.spec.channels.count + c) else 0

/-- The samples of the buffer in stream order: frame by frame, and within a frame channel
by channel. This is the reference view that gain, mixing, resampling and conversion are
defined on. A tail-recursive map over the sample indices. -/
def samples (p : Pcm) : List Int := (List.range p.sampleCount).map p.sampleAt

/-- There are `frames · channels` samples. -/
@[simp] theorem length_samples (p : Pcm) : p.samples.length = p.sampleCount := by
  simp [samples]

/-- The samples are a whole number of frames. -/
theorem length_samples_mod (p : Pcm) : p.samples.length % p.spec.channels.count = 0 := by
  rw [length_samples]; exact Nat.mul_mod_left _ _

/-- The decoded bytes of a buffer are as many as its samples. -/
theorem length_decodeList_bytes (p : Pcm) :
    (p.spec.format.decodeList p.bytes.data.toList).length = p.sampleCount := by
  rw [SampleFormat.length_decodeList, length_data_toList, size_eq_sampleCount,
    Nat.mul_div_cancel _ p.spec.format.width_pos]

/-- The samples are the bytes, decoded in order. -/
theorem samples_eq_decodeList (p : Pcm) :
    p.samples = p.spec.format.decodeList p.bytes.data.toList := by
  have h := map_range_getD (p.spec.format.decodeList p.bytes.data.toList) 0
  rw [length_decodeList_bytes] at h
  have e : p.sampleAt = fun k => (p.spec.format.decodeList p.bytes.data.toList).getD k 0 :=
    funext fun k => p.spec.format.decodeAt_eq_getD p.bytes k
  unfold samples
  rw [e]
  exact h

/-- M-1: the bytes are the samples, encoded in order. Decoding a buffer and encoding the
result gives back every byte. -/
theorem toList_bytes (p : Pcm) : p.bytes.data.toList = p.spec.format.encodeList p.samples := by
  rw [samples_eq_decodeList, SampleFormat.encodeList_decodeList]
  rw [length_data_toList]
  exact p.size_mod_width

/-- Sample `k` in stream order is element `k` of `samples`. -/
theorem sampleAt_eq_getD (p : Pcm) (k : Nat) : p.sampleAt k = p.samples.getD k 0 := by
  rw [samples_eq_decodeList]
  exact p.spec.format.decodeAt_eq_getD p.bytes k

/-- Past the last sample, `sampleAt` is 0. -/
theorem sampleAt_of_le {p : Pcm} {k : Nat} (h : p.sampleCount ≤ k) : p.sampleAt k = 0 := by
  rw [sampleAt_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [length_samples]; exact h)]
  rfl

/-- Element `k` of `samples` is sample `k` in stream order. -/
theorem getElem_samples (p : Pcm) (k : Nat) (h : k < p.samples.length) :
    p.samples[k] = p.sampleAt k := by
  simp [samples]

/-- The sample of frame `f` and channel `c` is element `f · channels + c` of `samples`. -/
theorem sample_eq_getD (p : Pcm) (f : Nat) {c : Nat} (hc : c < p.spec.channels.count) :
    p.sample f c = p.samples.getD (f * p.spec.channels.count + c) 0 := by
  unfold sample
  rw [sampleAt_eq_getD]
  simp [hc]

/-- A channel that is not there reads as 0. -/
theorem sample_of_channel_ge {p : Pcm} (f : Nat) {c : Nat} (hc : p.spec.channels.count ≤ c) :
    p.sample f c = 0 := by
  unfold sample
  simp [Nat.not_lt.mpr hc]

/-- A frame that is not there reads as 0. -/
theorem sample_of_frame_ge {p : Pcm} {f : Nat} (c : Nat) (hf : p.frames ≤ f) :
    p.sample f c = 0 := by
  unfold sample
  by_cases hc : c < p.spec.channels.count
  · simp only [hc, ↓reduceIte]
    apply sampleAt_of_le
    unfold sampleCount
    exact Nat.le_trans (Nat.mul_le_mul_right _ hf) (Nat.le_add_right _ _)
  · simp [hc]

/-- Every sample of a buffer is in `[−32768, 32767]`. -/
theorem inRange_of_mem_samples (p : Pcm) : ∀ x ∈ p.samples, Sample.InRange x := by
  rw [samples_eq_decodeList]
  exact p.spec.format.inRange_of_mem_decodeList _

/-- The format of a buffer carries every one of its samples. -/
theorem carries_of_mem_samples (p : Pcm) : ∀ x ∈ p.samples, p.spec.format.Carries x := by
  rw [samples_eq_decodeList]
  exact p.spec.format.carries_of_mem_decodeList _

/-- The format of a buffer carries whatever `sampleAt` reads. -/
theorem carries_sampleAt (p : Pcm) (k : Nat) : p.spec.format.Carries (p.sampleAt k) := by
  rw [sampleAt_eq_getD, List.getD_eq_getElem?_getD]
  by_cases h : k < p.samples.length
  · rw [List.getElem?_eq_getElem h]
    exact p.carries_of_mem_samples _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]
    exact p.spec.format.carries_zero

/-- Whatever `sampleAt` reads is in `[−32768, 32767]`. -/
theorem sampleAt_inRange (p : Pcm) (k : Nat) : Sample.InRange (p.sampleAt k) :=
  (p.carries_sampleAt k).inRange

/-- The format of a buffer carries whatever `sample` reads. -/
theorem carries_sample (p : Pcm) (f c : Nat) : p.spec.format.Carries (p.sample f c) := by
  unfold sample
  by_cases hc : c < p.spec.channels.count
  · simp only [hc, ↓reduceIte]; exact p.carries_sampleAt _
  · simp only [hc, ↓reduceIte]; exact p.spec.format.carries_zero

/-- Whatever `sample` reads is in `[−32768, 32767]`. -/
theorem sample_inRange (p : Pcm) (f c : Nat) : Sample.InRange (p.sample f c) :=
  (p.carries_sample f c).inRange

/-- Quantising the samples of a buffer in its own format changes nothing. -/
theorem map_quantize_samples (p : Pcm) : p.samples.map p.spec.format.quantize = p.samples := by
  have h : ∀ x ∈ p.samples, p.spec.format.quantize x = id x := fun x hx =>
    SampleFormat.quantize_of_carries (p.carries_of_mem_samples x hx)
  rw [List.map_congr_left h, List.map_id]

/-- Two buffers of the same format with the same samples are the same buffer: no byte
pattern is lost by decoding. -/
theorem ext_samples {p q : Pcm} (hs : p.spec = q.spec) (h : p.samples = q.samples) : p = q :=
  Pcm.ext hs (byteArray_eq_of_toList (by rw [toList_bytes, toList_bytes, hs, h]))

/-- Two buffers of the same format and length with the same sample in every frame and
channel are the same buffer. -/
theorem ext_sample {p q : Pcm} (hs : p.spec = q.spec) (hf : p.frames = q.frames)
    (h : ∀ f c, f < p.frames → c < p.spec.channels.count → p.sample f c = q.sample f c) :
    p = q := by
  apply ext_samples hs
  have hc := p.spec.channels.count_pos
  apply List.ext_getElem
  · simp [sampleCount, hs, hf]
  · intro k h1 h2
    rw [getElem_samples, getElem_samples]
    have hk : k < p.frames * p.spec.channels.count := by
      rw [length_samples] at h1; exact h1
    have hd : k / p.spec.channels.count < p.frames := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact hk)
    have hm : k % p.spec.channels.count < p.spec.channels.count := Nat.mod_lt _ hc
    have := h _ _ hd hm
    unfold sample at this
    rw [← hs] at this
    simp only [hm, ↓reduceIte, Nat.div_add_mod'] at this
    exact this

/-! ### Samples of each operation -/

/-- The empty buffer has no samples. -/
@[simp] theorem samples_empty (s : Spec) : (empty s).samples = [] := by
  simp [samples, sampleCount]

/-- Encoding then decoding quantises each value: saturated, and for `u8` without its low
byte. -/
theorem samples_ofSamples (s : Spec) (xs : List Int) (h : xs.length % s.channels.count = 0) :
    (ofSamples s xs h).samples = xs.map s.format.quantize := by
  rw [samples_eq_decodeList]
  show s.format.decodeList (s.format.encodeSamples xs).data.toList = _
  rw [SampleFormat.toList_encodeSamples, SampleFormat.decodeList_encodeList]

/-- M-1: encoding then decoding is the identity on every list of samples the format
carries. -/
theorem samples_ofSamples_of_carries (s : Spec) (xs : List Int)
    (h : xs.length % s.channels.count = 0) (hx : ∀ x ∈ xs, s.format.Carries x) :
    (ofSamples s xs h).samples = xs := by
  have h' : ∀ x ∈ xs, s.format.quantize x = id x := fun x hm =>
    SampleFormat.quantize_of_carries (hx x hm)
  rw [samples_ofSamples, List.map_congr_left h', List.map_id]

/-- M-1: decoding then encoding is the identity on every buffer. -/
theorem ofSamples_samples (p : Pcm) : ofSamples p.spec p.samples p.length_samples_mod = p :=
  ext_samples rfl (by rw [samples_ofSamples]; exact p.map_quantize_samples)

/-- The bytes of a buffer made from samples are the encoded samples, in order. -/
theorem toList_bytes_ofSamples (s : Spec) (xs : List Int)
    (h : xs.length % s.channels.count = 0) :
    (ofSamples s xs h).bytes.data.toList = s.format.encodeList xs :=
  s.format.toList_encodeSamples xs

/-- The samples of `p` followed by `q` are the samples of `p` followed by those of `q`. -/
theorem samples_append (p q : Pcm) (h : q.spec = p.spec) :
    (p.append q h).samples = p.samples ++ q.samples := by
  simp only [samples_eq_decodeList]
  show p.spec.format.decodeList (p.bytes ++ q.bytes).data.toList = _
  rw [ByteArray.data_append, Array.toList_append, SampleFormat.decodeList_append, h]
  rw [length_data_toList]
  exact p.size_mod_width

/-- The samples of a slice are the samples of its frames. -/
theorem samples_extract (p : Pcm) (start stop : Nat) :
    (p.extract start stop).samples =
      (p.samples.drop (start * p.spec.channels.count)).take
        ((stop - start) * p.spec.channels.count) := by
  simp only [samples_eq_decodeList]
  show p.spec.format.decodeList (p.bytes.extract _ _).data.toList = _
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Spec.bytesOfFrames_eq, Spec.bytesOfFrames_eq, ← Nat.sub_mul, ← Nat.sub_mul,
    SampleFormat.decodeList_take, SampleFormat.decodeList_drop]

/-- The samples of the first `n` frames. -/
theorem samples_take (p : Pcm) (n : Nat) :
    (p.take n).samples = p.samples.take (n * p.spec.channels.count) := by
  unfold take
  rw [samples_extract]
  simp

/-- The samples after the first `n` frames. -/
theorem samples_drop (p : Pcm) (n : Nat) :
    (p.drop n).samples = p.samples.drop (n * p.spec.channels.count) := by
  unfold drop
  rw [samples_extract]
  apply List.take_of_length_le
  rw [List.length_drop, length_samples, sampleCount, Nat.sub_mul]
  exact Nat.le_refl _

/-- Every sample of silence is 0, in both formats. -/
theorem samples_silence (s : Spec) (n : Nat) :
    (silence s n).samples = List.replicate (n * s.channels.count) 0 := by
  rw [samples_eq_decodeList]
  show s.format.decodeList (fillBytes _ _).data.toList = _
  rw [toList_fillBytes, Spec.bytesOfFrames_eq, ← SampleFormat.encodeList_replicate_zero,
    SampleFormat.decodeList_encodeList, List.map_replicate, SampleFormat.quantize_zero]

/-- The samples of a tabulated buffer: sample `k` in stream order is the quantised value of
frame `k / channels` and channel `k % channels`. -/
theorem samples_ofFn (s : Spec) (n : Nat) (g : Nat → Nat → Int) :
    (ofFn s n g).samples =
      (List.range (n * s.channels.count)).map fun k =>
        s.format.quantize (g (k / s.channels.count) (k % s.channels.count)) := by
  unfold ofFn
  rw [samples_ofSamples, List.map_map]
  rfl

/-- The sample of frame `f` and channel `c` of a tabulated buffer is the quantised value
`g f c`. -/
theorem sample_ofFn {s : Spec} {n : Nat} (g : Nat → Nat → Int) {f c : Nat} (hf : f < n)
    (hc : c < s.channels.count) : (ofFn s n g).sample f c = s.format.quantize (g f c) := by
  have hk : f * s.channels.count + c < n * s.channels.count :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hf)
  have hd : (f * s.channels.count + c) / s.channels.count = f := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ s.channels.count_pos, Nat.div_eq_of_lt hc,
      Nat.zero_add]
  have hm : (f * s.channels.count + c) % s.channels.count = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [sample_eq_getD _ _ (by exact hc), samples_ofFn, List.getD_eq_getElem?_getD]
  simp [hk, hd, hm]

/-- Sample `k` of two appended buffers is in the first when it has that many samples, and
otherwise in the second. -/
theorem sampleAt_append (p q : Pcm) (h : q.spec = p.spec) (k : Nat) :
    (p.append q h).sampleAt k =
      if k < p.sampleCount then p.sampleAt k else q.sampleAt (k - p.sampleCount) := by
  simp only [sampleAt_eq_getD, samples_append, List.getD_eq_getElem?_getD]
  by_cases hk : k < p.sampleCount
  · rw [List.getElem?_append_left (by rw [length_samples]; exact hk)]
    simp [hk]
  · rw [List.getElem?_append_right (by rw [length_samples]; omega)]
    simp [hk]

/-- A frame of two appended buffers is a frame of the first when it has that many frames,
and otherwise a frame of the second. -/
theorem sample_append (p q : Pcm) (h : q.spec = p.spec) (f c : Nat) :
    (p.append q h).sample f c =
      if f < p.frames then p.sample f c else q.sample (f - p.frames) c := by
  unfold sample
  rw [spec_append, h]
  by_cases hc : c < p.spec.channels.count
  · simp only [hc, ↓reduceIte, sampleAt_append]
    by_cases hf : f < p.frames
    · have hk : f * p.spec.channels.count + c < p.sampleCount :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hf)
      simp only [hf, hk, ↓reduceIte]
    · have hle : p.frames * p.spec.channels.count ≤ f * p.spec.channels.count :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hf)
      have hk : ¬ f * p.spec.channels.count + c < p.sampleCount := by
        unfold sampleCount; omega
      have e : f * p.spec.channels.count + c - p.sampleCount =
          (f - p.frames) * p.spec.channels.count + c := by
        unfold sampleCount
        rw [Nat.sub_mul]; omega
      simp only [hf, hk, ↓reduceIte, e]
  · simp only [hc, ↓reduceIte, ite_self]

/-- Every frame of silence reads as 0. -/
@[simp] theorem sample_silence (s : Spec) (n f c : Nat) : (silence s n).sample f c = 0 := by
  unfold sample
  split
  · rw [sampleAt_eq_getD, samples_silence, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · rfl

/-! ### Laws of the slices -/

/-- Appending the empty buffer changes nothing. -/
theorem append_empty (p : Pcm) (s : Spec) (h : (empty s).spec = p.spec) :
    p.append (empty s) h = p :=
  ext_samples rfl (by rw [samples_append, samples_empty, List.append_nil])

/-- Appending to the empty buffer changes nothing. -/
theorem empty_append (s : Spec) (p : Pcm) (h : p.spec = (empty s).spec) :
    (empty s).append p h = p :=
  ext_samples h.symm (by rw [samples_append, samples_empty, List.nil_append])

/-- Appending is associative. -/
theorem append_assoc (p q r : Pcm) (h1 : q.spec = p.spec) (h2 : r.spec = q.spec)
    (h3 : r.spec = (p.append q h1).spec) (h4 : (q.append r h2).spec = p.spec) :
    (p.append q h1).append r h3 = p.append (q.append r h2) h4 :=
  ext_samples rfl (by simp only [samples_append, List.append_assoc])

/-- The first `n` frames followed by the rest are the whole buffer: a cut at a frame
boundary loses nothing. -/
theorem take_append_drop (p : Pcm) (n : Nat) (h : (p.drop n).spec = (p.take n).spec) :
    (p.take n).append (p.drop n) h = p :=
  ext_samples rfl (by rw [samples_append, samples_take, samples_drop, List.take_append_drop])

/-- Taking the frames of the first of two appended buffers gives it back. -/
theorem take_append (p q : Pcm) (h : q.spec = p.spec) : (p.append q h).take p.frames = p :=
  ext_samples rfl (by
    rw [samples_take, samples_append]
    show List.take p.sampleCount _ = _
    rw [← length_samples, List.take_left])

/-- Dropping the frames of the first of two appended buffers gives the second. -/
theorem drop_append (p q : Pcm) (h : q.spec = p.spec) : (p.append q h).drop p.frames = q :=
  ext_samples h.symm (by
    rw [samples_drop, samples_append]
    show List.drop p.sampleCount _ = _
    rw [← length_samples, List.drop_left])

/-- Silence is the buffer made from zeros. -/
theorem silence_eq_ofSamples (s : Spec) (n : Nat) :
    silence s n =
      ofSamples s (List.replicate (n * s.channels.count) 0)
        (by rw [List.length_replicate]; exact Nat.mul_mod_left _ _) :=
  ext_samples rfl (by
    rw [samples_silence, samples_ofSamples, List.map_replicate, SampleFormat.quantize_zero])

/-- Silence of no frames is the empty buffer. -/
theorem silence_zero (s : Spec) : silence s 0 = empty s :=
  ext_samples rfl (by rw [samples_silence, samples_empty, Nat.zero_mul, List.replicate_zero])

/-- Silence followed by silence is silence. -/
theorem silence_append (s : Spec) (a b : Nat) (h : (silence s b).spec = (silence s a).spec) :
    (silence s a).append (silence s b) h = silence s (a + b) :=
  ext_samples rfl (by
    rw [samples_append, samples_silence, samples_silence, samples_silence,
      List.replicate_append_replicate, Nat.add_mul])

/-! ### Mapping samples -/

/-- Apply `f` to every sample and encode the results in the same format. Each result is
saturated and, for `u8`, loses its low byte (`samples_map`). -/
def map (f : Int → Int) (p : Pcm) : Pcm := ofFn p.spec p.frames fun fr c => f (p.sample fr c)

/-- Mapping keeps the format. -/
@[simp] theorem spec_map (f : Int → Int) (p : Pcm) : (p.map f).spec = p.spec := rfl

/-- Mapping keeps the frame count. -/
@[simp] theorem frames_map (f : Int → Int) (p : Pcm) : (p.map f).frames = p.frames :=
  frames_ofFn _ _ _

/-- A mapped sample is the quantised image of the sample. -/
theorem sample_map (f : Int → Int) (p : Pcm) {fr c : Nat} (hf : fr < p.frames)
    (hc : c < p.spec.channels.count) :
    (p.map f).sample fr c = p.spec.format.quantize (f (p.sample fr c)) :=
  sample_ofFn _ hf hc

/-- The samples of a mapped buffer are the quantised images of the samples. -/
theorem samples_map (f : Int → Int) (p : Pcm) :
    (p.map f).samples = p.samples.map fun x => p.spec.format.quantize (f x) := by
  have hc := p.spec.channels.count_pos
  unfold map
  rw [samples_ofFn]
  apply List.ext_getElem
  · simp [sampleCount]
  · intro k h1 h2
    have hk : k < p.frames * p.spec.channels.count := by simpa using h1
    have hm : k % p.spec.channels.count < p.spec.channels.count := Nat.mod_lt _ hc
    simp only [List.getElem_map, List.getElem_range, getElem_samples]
    unfold sample
    simp only [hm, ↓reduceIte, Nat.div_add_mod']

/-- Mapping a function that fixes every sample of the buffer changes nothing, bit for
bit. -/
theorem map_eq_self {f : Int → Int} {p : Pcm} (h : ∀ x ∈ p.samples, f x = x) : p.map f = p :=
  ext_samples rfl (by
    rw [samples_map]
    have h' : ∀ x ∈ p.samples, p.spec.format.quantize (f x) = id x := fun x hx => by
      rw [h x hx]
      exact SampleFormat.quantize_of_carries (p.carries_of_mem_samples x hx)
    rw [List.map_congr_left h', List.map_id])

end Pcm

end LeanGtk.Audio
