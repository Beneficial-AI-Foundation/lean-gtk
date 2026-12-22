import LeanGtk.Audio.Pcm
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# PCM buffer suite (task 20.3; Plan.md §4.15 M-1, §5.10)

Fixed byte vectors and property tests for the sample codec (`Audio.Sample`), the buffer of
whole frames (`Audio.Pcm`), its checked constructor, its slices and its reference view
(`samples`, `sample`, `ofSamples`, `ofFn`, `map`). The properties are proved in
`LeanGtk/Proofs/Correctness/Pcm.lean`; these tests exercise the compiled code. Conversions
are in `Tests/Audio/Convert.lean`.
-/

namespace Tests.Audio.Pcm

open LeanGtk LeanGtk.Audio Tests.Kit

/-- A byte buffer from numbers (each taken modulo 256). -/
def bytesOf (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

/-- The bytes of a buffer as numbers. -/
def nats (b : ByteArray) : List Nat := b.toList.map UInt8.toNat

/-- A spec from raw test material. -/
def mkSpec (rate : Nat) (stereo s16 : Bool) : Audio.Spec :=
  { rate, channels := if stereo then .stereo else .mono, format := if s16 then .s16le else .u8 }

/-- The four combinations of layout and format. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The checked constructor under the default limit for one write. -/
def fromBytes (s : Audio.Spec) (xs : List Nat) : Result Pcm :=
  Pcm.ofBytes Limits.default .audioWrite s (bytesOf xs)

/-- The samples of checked bytes, or `none` when they are refused. -/
def samplesOf (s : Audio.Spec) (xs : List Nat) : Option (List Int) :=
  (fromBytes s xs).toOption.map Pcm.samples

/-- A buffer from raw numbers: a tail shorter than one frame is cut off first, so the
checked constructor always accepts. -/
def mk (s : Audio.Spec) (raw : List Nat) : Pcm :=
  match fromBytes s (raw.take (raw.length / s.frameBytes * s.frameBytes)) with
  | .ok p => p
  | .error _ => Pcm.empty s

/-- The buffer of the given values, or `none` when they are not whole frames. -/
def encoded (s : Audio.Spec) (xs : List Int) : Option Pcm :=
  if h : xs.length % s.channels.count = 0 then some (Pcm.ofSamples s xs h) else none

/-- Is the value in the sample range? -/
def inRange (x : Int) : Bool := decide (-32768 ≤ x ∧ x ≤ 32767)

/-- Saturation, written out independently of the library. -/
def sat (x : Int) : Int := if x < -32768 then -32768 else if x > 32767 then 32767 else x

/-- Is the result a "malformed pcm" error at the given offset? -/
def isPartialAt (r : Result Pcm) (offset : Nat) : Bool :=
  match r with
  | .error (.malformed "pcm" o _) => o == offset
  | _ => false

/-- Is the result exactly this limit error? -/
def isLimit (r : Result Pcm) (kind : LimitKind) (value bound : Nat) : Bool :=
  match r with
  | .error e => e == .limitExceeded kind value bound
  | .ok _ => false

/-- The default limits with the limit for one write replaced. -/
def limitsWithWrite (n : Nat) : Limits := { Limits.default with audioWrite := n }

/-- Raw material for a buffer: a layout, a format and bytes. -/
def genRaw (maxLen : Nat := 48) : Gen ((Bool × Bool) × List Nat) :=
  Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.listOf maxLen (Gen.nat 255))

/-- A value that is out of range one time in four, and on a boundary one time in four. -/
def genValue : Gen Int := fun r =>
  let (mode, r) := Gen.nat 7 r
  match mode with
  | 0 => Gen.intRange (-70000) 70000 r
  | 1 => Gen.intRange 32000 34000 r
  | 2 => (-32768, r)
  | 3 => (32767, r)
  | _ => Gen.intRange (-32768) 32767 r

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "u8: decode then encode is the identity on every byte"
    (Gen.nat 255)
    (fun n =>
      let b := UInt8.ofNat n
      Sample.encodeU8 (Sample.decodeU8 b) == b &&
        Sample.decodeU8 b == ((n : Int) - 128) * 256 && inRange (Sample.decodeU8 b))
    (trials := trials))
  fails := fails + (← check "s16le: decode then encode is the identity on every two bytes"
    (Gen.pair (Gen.nat 255) (Gen.nat 255))
    (fun (lo, hi) =>
      let x := Sample.decodeS16 (UInt8.ofNat lo) (UInt8.ofNat hi)
      Sample.encodeS16Lo x == UInt8.ofNat lo && Sample.encodeS16Hi x == UInt8.ofNat hi &&
        inRange x &&
        x == (if hi < 128 then (lo + 256 * hi : Int) else (lo + 256 * hi : Int) - 65536))
    (trials := trials))
  fails := fails + (← check "s16le: encode then decode saturates, identity in range" genValue
    (fun x =>
      Sample.decodeS16 (Sample.encodeS16Lo x) (Sample.encodeS16Hi x) == sat x &&
        Sample.clamp x == sat x && SampleFormat.s16le.quantize x == sat x)
    (trials := trials))
  fails := fails + (← check "u8: encode then decode saturates and clears the low byte" genValue
    (fun x =>
      let y := Sample.decodeU8 (Sample.encodeU8 x)
      y == sat x / 256 * 256 && SampleFormat.u8.quantize x == y &&
        decide (y ≤ sat x ∧ sat x < y + 256) && y % 256 == 0)
    (trials := trials))
  fails := fails + (← check "bytes = frames · channels · width; samples counted and in range"
    genRaw
    (fun ((st, s16), raw) =>
      let s := mkSpec 44100 st s16
      let p := mk s raw
      p.bytes.size == p.frames * s.channels.count * s.format.width &&
        p.bytes.size == raw.length / s.frameBytes * s.frameBytes &&
        p.samples.length == p.frames * s.channels.count &&
        p.sampleCount == p.samples.length && p.samples.all inRange)
    (trials := trials))
  fails := fails + (← check "decode then encode is the identity on every buffer" genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 48000 st s16) raw
      Pcm.ofSamples p.spec p.samples p.length_samples_mod == p &&
        p.map id == p && Pcm.ofFn p.spec p.frames p.sample == p)
    (trials := trials))
  fails := fails + (← check "the byte layout on lists agrees with the buffer" genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 48000 st s16) raw
      let f := p.spec.format
      p.samples == f.decodeList p.bytes.toList && p.bytes.toList == f.encodeList p.samples &&
        -- A tail shorter than one sample is not a sample.
        (f.decodeList (raw.map UInt8.ofNat)).length == raw.length / f.width)
    (trials := trials))
  fails := fails + (← check "encode then decode saturates each value and keeps the frames"
    (Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.listOf 24 genValue))
    (fun ((st, s16), xs) =>
      let s := mkSpec 8000 st s16
      -- Cut to whole frames; an odd stereo list is refused, never padded.
      let whole := xs.take (xs.length / s.channels.count * s.channels.count)
      let want := whole.map fun x => if s16 then sat x else sat x / 256 * 256
      (match encoded s whole with
        | some p => p.samples == want && p.frames == whole.length / s.channels.count &&
            p.spec == s
        | none => false) &&
        ((encoded s xs).isSome == (xs.length % s.channels.count == 0)))
    (trials := trials))
  fails := fails + (← check "sample f c is element f · channels + c of samples" genRaw
    (fun ((st, s16), raw) =>
      let s := mkSpec 48000 st s16
      let p := mk s raw
      let n := s.channels.count
      ((List.range p.frames).all fun f => (List.range n).all fun c =>
          p.sample f c == p.samples.getD (f * n + c) 0 && p.sample f c == p.sampleAt (f * n + c)) &&
        -- A frame or a channel that is not there reads as 0.
        p.sample p.frames 0 == 0 && p.sample 0 n == 0 && p.sampleAt p.sampleCount == 0)
    (trials := trials))
  fails := fails + (← check "append appends frames, samples and bytes; take and drop undo it"
    (Gen.pair genRaw (Gen.listOf 48 (Gen.nat 255)))
    (fun (((st, s16), raw), raw2) =>
      let s := mkSpec 48000 st s16
      let p := mk s raw
      let q := mk s raw2
      if h : q.spec = p.spec then
        let r := p.append q h
        r.frames == p.frames + q.frames && r.samples == p.samples ++ q.samples &&
          nats r.bytes == nats p.bytes ++ nats q.bytes && r.spec == p.spec &&
          r.take p.frames == p && r.drop p.frames == q
      else false)
    (trials := trials))
  fails := fails + (← check "a cut at any frame loses nothing; slices hold their frames"
    (Gen.pair genRaw (Gen.pair (Gen.nat 20) (Gen.nat 20)))
    (fun (((st, s16), raw), (a, b)) =>
      let s := mkSpec 48000 st s16
      let p := mk s raw
      let n := s.channels.count
      let t := p.take a
      let d := p.drop a
      let e := p.extract a b
      (if h : d.spec = t.spec then t.append d h == p else false) &&
        t.frames == min a p.frames && d.frames == p.frames - a &&
        t.samples == p.samples.take (a * n) && d.samples == p.samples.drop (a * n) &&
        e.frames == min b p.frames - a &&
        e.samples == (p.samples.drop (a * n)).take ((b - a) * n) &&
        nats e.bytes == ((nats p.bytes).drop (a * s.frameBytes)).take ((b - a) * s.frameBytes))
    (trials := trials))
  fails := fails + (← check "ofBytes accepts exactly whole frames within the limit"
    (Gen.pair genRaw (Gen.nat 48))
    (fun (((st, s16), raw), limit) =>
      let s := mkSpec 48000 st s16
      let b := bytesOf raw
      let r := Pcm.ofBytes (limitsWithWrite limit) .audioWrite s b
      let whole := raw.length % s.frameBytes == 0
      if limit < raw.length then isLimit r .audioWrite raw.length limit
      else if whole then
        (match r with
          | .ok p => p.spec == s && nats p.bytes == raw && p.frames == raw.length / s.frameBytes
          | .error _ => false)
      else isPartialAt r (raw.length / s.frameBytes * s.frameBytes))
    (trials := trials))
  fails := fails + (← check "silence is zeros in samples and the silence byte in bytes"
    (Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.nat 40))
    (fun ((st, s16), n) =>
      let s := mkSpec 48000 st s16
      let p := Pcm.silence s n
      p.frames == n && p.samples == List.replicate (n * s.channels.count) 0 &&
        nats p.bytes == List.replicate (n * s.frameBytes) (if s16 then 0 else 128) &&
        p.spec == s)
    (trials := trials))
  return fails

/-- Fixed examples: byte order, extremes, interleaving, refusals, empty buffers. -/
def examples : IO Nat := do
  let mut fails := 0
  let monoU8 := mkSpec 8000 false false
  let monoS16 := mkSpec 44100 false true
  let stereoU8 := mkSpec 22050 true false
  let stereoS16 := mkSpec 48000 true true
  -- Signed 16-bit is little-endian: the low byte comes first.
  fails := fails + (← expect "s16le: bytes 34 12 are the sample 0x1234"
    (samplesOf monoS16 [0x34, 0x12] == some [0x1234]))
  fails := fails + (← expect "s16le: bytes 12 34 are the sample 0x3412"
    (samplesOf monoS16 [0x12, 0x34] == some [0x3412]))
  fails := fails + (← expect "s16le: the extremes and the values next to zero"
    (samplesOf monoS16 [0x00, 0x80, 0xff, 0x7f, 0x00, 0x00, 0xff, 0xff, 0x01, 0x00, 0x00, 0xff]
      == some [-32768, 32767, 0, -1, 1, -256]))
  fails := fails + (← expect "s16le: encoding gives the same bytes back"
    ((encoded monoS16 [-32768, 32767, 0, -1, 1, -256]).map (fun p => nats p.bytes) ==
      some [0x00, 0x80, 0xff, 0x7f, 0x00, 0x00, 0xff, 0xff, 0x01, 0x00, 0x00, 0xff]))
  fails := fails + (← expect "s16le: single samples"
    (Sample.decodeS16 0x00 0x80 == -32768 && Sample.decodeS16 0xff 0x7f == 32767 &&
      Sample.decodeS16 0xff 0xff == -1 && Sample.decodeS16 0 0 == 0 &&
      Sample.encodeS16Lo (-2) == 0xfe && Sample.encodeS16Hi (-2) == 0xff &&
      Sample.encodeS16Lo 258 == 0x02 && Sample.encodeS16Hi 258 == 0x01))
  -- Unsigned 8-bit: silence is 128.
  fails := fails + (← expect "u8: bytes 0, 127, 128, 255 are -32768, -256, 0, 32512"
    (samplesOf monoU8 [0, 127, 128, 255] == some [-32768, -256, 0, 32512]))
  fails := fails + (← expect "u8: encoding gives the same bytes back"
    ((encoded monoU8 [-32768, -256, 0, 32512]).map (fun p => nats p.bytes) ==
      some [0, 127, 128, 255]))
  fails := fails + (← expect "u8: single samples"
    (Sample.decodeU8 0 == -32768 && Sample.decodeU8 127 == -256 && Sample.decodeU8 128 == 0 &&
      Sample.decodeU8 255 == 32512 && Sample.encodeU8 0 == 128 && Sample.encodeU8 (-32768) == 0 &&
      Sample.encodeU8 32767 == 255 && Sample.encodeU8 (-1) == 127 && Sample.encodeU8 255 == 128 &&
      Sample.encodeU8 256 == 129))
  fails := fails + (← expect "u8: the low byte is dropped, downwards"
    ((encoded monoU8 [300, -1, 32767, -32768, 255, 256]).map (fun p => (nats p.bytes, p.samples))
      == some ([129, 127, 255, 0, 128, 129], [256, -256, 32512, -32768, 0, 256])))
  -- Out of range values are saturated, never wrapped.
  fails := fails + (← expect "s16le: 40000 and -40000 saturate"
    ((encoded monoS16 [40000, -40000, 32768, -32769, 5]).map Pcm.samples ==
      some [32767, -32768, 32767, -32768, 5]))
  fails := fails + (← expect "u8: 40000 and -40000 saturate"
    ((encoded monoU8 [40000, -40000]).map (fun p => nats p.bytes) == some [255, 0]))
  fails := fails + (← expect "clamp at the boundaries"
    ([-32769, -32768, 0, 32767, 32768].map Sample.clamp == [-32768, -32768, 0, 32767, 32767]))
  fails := fails + (← expect "Carries: u8 carries multiples of 256 in range only"
    ([0, 256, -32768, 32512, 1, 32767, 32768, -32769].map
        (fun x => decide (SampleFormat.u8.Carries x)) ==
      [true, true, true, true, false, false, false, false] &&
     [0, 1, -32768, 32767, 32768, -32769].map (fun x => decide (SampleFormat.s16le.Carries x)) ==
      [true, true, true, true, false, false]))
  -- Stereo is interleaved: left, then right.
  let st := fromBytes stereoS16 [0x01, 0x00, 0x02, 0x00, 0x03, 0x00, 0x04, 0x00]
  fails := fails + (← expect "stereo s16le: samples are L0 R0 L1 R1"
    (st.toOption.map Pcm.samples == some [1, 2, 3, 4]))
  fails := fails + (← expect "stereo s16le: sample by frame and channel"
    (st.toOption.map (fun p => [p.sample 0 0, p.sample 0 1, p.sample 1 0, p.sample 1 1, p.frames])
      == some [1, 2, 3, 4, 2]))
  fails := fails + (← expect "stereo s16le: a frame or channel that is not there reads as 0"
    (st.toOption.map (fun p => [p.sample 2 0, p.sample 0 2, p.sample 1 2, p.sampleAt 4]) ==
      some [0, 0, 0, 0]))
  fails := fails + (← expect "stereo u8: samples are L0 R0 L1 R1"
    (samplesOf stereoU8 [128, 129, 127, 0] == some [0, 256, -256, -32768]))
  fails := fails + (← expect "stereo s16le: encoding interleaves left then right"
    ((encoded stereoS16 [1, -1, 256, -256]).map (fun p => nats p.bytes) ==
      some [0x01, 0x00, 0xff, 0xff, 0x00, 0x01, 0x00, 0xff]))
  fails := fails + (← expect "stereo: an odd number of samples is not whole frames"
    ((encoded stereoS16 [1, 2, 3]).isNone && (encoded stereoU8 [1]).isNone &&
      (encoded monoS16 [1, 2, 3]).isSome))
  -- A partial frame is refused, never truncated.
  fails := fails + (← expect "stereo s16le: 6 bytes are refused at offset 4"
    (isPartialAt (fromBytes stereoS16 [1, 2, 3, 4, 5, 6]) 4))
  fails := fails + (← expect "stereo s16le: 1, 2 and 3 bytes are refused at offset 0"
    ([[1], [1, 2], [1, 2, 3]].all fun xs => isPartialAt (fromBytes stereoS16 xs) 0))
  fails := fails + (← expect "mono s16le: 3 bytes are refused at offset 2"
    (isPartialAt (fromBytes monoS16 [1, 2, 3]) 2))
  fails := fails + (← expect "stereo u8: 3 bytes are refused at offset 2"
    (isPartialAt (fromBytes stereoU8 [1, 2, 3]) 2))
  fails := fails + (← expect "mono u8: every byte count is accepted"
    ((List.range 9).all fun n => (samplesOf monoU8 (List.replicate n 128)) ==
      some (List.replicate n 0)))
  fails := fails + (← expect "the partial-frame message names the tail and the frame size"
    (toString (Pcm.partialFrame stereoS16 6) ==
      "malformed pcm at byte 4: 2 bytes after the last whole frame; a frame is 4 bytes"))
  -- The limit the caller names.
  let small := limitsWithWrite 8
  fails := fails + (← expect "limit 8: 8 bytes are accepted unchanged"
    ((Pcm.ofBytes small .audioWrite stereoS16 (bytesOf [1, 2, 3, 4, 5, 6, 7, 8])).toOption.map
      (fun p => nats p.bytes) == some [1, 2, 3, 4, 5, 6, 7, 8]))
  fails := fails + (← expect "limit 8: 12 bytes exceed it"
    (isLimit (Pcm.ofBytes small .audioWrite stereoS16 (bytesOf (List.replicate 12 0)))
      .audioWrite 12 8))
  fails := fails + (← expect "limit 8: 9 bytes exceed it (the limit is tested first)"
    (isLimit (Pcm.ofBytes small .audioWrite stereoS16 (bytesOf (List.replicate 9 0)))
      .audioWrite 9 8))
  fails := fails + (← expect "the caller names the limit: the clip limit still accepts 12 bytes"
    ((Pcm.ofBytes small .audioClip stereoS16 (bytesOf (List.replicate 12 0))).toOption.map
      Pcm.frames == some 3))
  fails := fails + (← expect "default write limit: one byte more than 1 MiB is refused"
    (isLimit (Pcm.ofBytes Limits.default .audioWrite monoU8 (fillBytes 1048577 128))
      .audioWrite 1048577 1048576))
  fails := fails + (← expect "default write limit: exactly 1 MiB is accepted"
    ((Pcm.ofBytes Limits.default .audioWrite stereoS16 (fillBytes 1048576 0)).toOption.map
      Pcm.frames == some 262144))
  -- Empty buffers.
  fails := fails + (← expect "the empty buffer has no frames, samples or bytes, for every shape"
    (shapes.all fun (stereo, s16) =>
      let s := mkSpec 48000 stereo s16
      let e := Pcm.empty s
      e.frames == 0 && e.samples == [] && e.bytes.size == 0 && e.spec == s &&
        (fromBytes s []).toOption == some e && encoded s [] == some e &&
        Pcm.silence s 0 == e && e.take 3 == e && e.drop 3 == e && e.extract 1 2 == e &&
        e.sample 0 0 == 0 && e.map (· + 1) == e && Pcm.ofFn s 0 (fun _ _ => 7) == e))
  -- Silence.
  fails := fails + (← expect "u8 silence is byte 128"
    (nats (Pcm.silence stereoU8 3).bytes == [128, 128, 128, 128, 128, 128]))
  fails := fails + (← expect "s16le silence is zero bytes"
    (nats (Pcm.silence stereoS16 2).bytes == [0, 0, 0, 0, 0, 0, 0, 0]))
  fails := fails + (← expect "silence has the asked frames and zero samples"
    ((Pcm.silence monoS16 5).frames == 5 && (Pcm.silence stereoU8 3).samples == [0, 0, 0, 0, 0, 0]))
  fails := fails + (← expect "fillBytes makes n bytes of one value"
    (nats (fillBytes 5 7) == [7, 7, 7, 7, 7] && (fillBytes 0 7).size == 0))
  -- Slices by frame.
  let three := mk stereoS16 [1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0]
  fails := fails + (← expect "take 2 of 3 stereo frames is the first 8 bytes"
    (nats (three.take 2).bytes == [1, 0, 2, 0, 3, 0, 4, 0] && (three.take 2).frames == 2))
  fails := fails + (← expect "drop 2 of 3 stereo frames is the last 4 bytes"
    (nats (three.drop 2).bytes == [5, 0, 6, 0] && (three.drop 2).samples == [5, 6]))
  fails := fails + (← expect "extract 1 2 is the middle frame"
    ((three.extract 1 2).samples == [3, 4] && (three.extract 1 2).frames == 1))
  fails := fails + (← expect "slices past the end are short, not padded"
    (three.take 5 == three && (three.drop 5).frames == 0 && (three.extract 2 9).samples == [5, 6] &&
      (three.extract 2 1).frames == 0 && (three.extract 7 9).frames == 0))
  fails := fails + (← expect "take 0 is empty and drop 0 is the buffer"
    (three.take 0 == Pcm.empty stereoS16 && three.drop 0 == three))
  -- Tabulating and mapping.
  fails := fails + (← expect "ofFn lays out frame by frame, channel by channel"
    ((Pcm.ofFn stereoS16 2 fun f c => (100 * f + c : Nat)).samples == [0, 1, 100, 101]))
  fails := fails + (← expect "ofFn saturates and quantises"
    ((Pcm.ofFn monoU8 3 fun f _ => (40000 * f : Nat) - 300).samples == [-512, 32512, 32512]))
  fails := fails + (← expect "map applies the function to every sample"
    ((three.map (fun x => -x)).samples == [-1, -2, -3, -4, -5, -6] &&
      (three.map (fun x => x * 10000)).samples == [10000, 20000, 30000, 32767, 32767, 32767] &&
      (three.map (fun x => x)) == three && (three.map (fun x => -x)).frames == 3))
  -- Equality compares the format and the bytes.
  fails := fails + (← expect "buffers with the same bytes and different rates differ"
    (mk (mkSpec 44100 true true) [1, 0, 2, 0] != mk (mkSpec 48000 true true) [1, 0, 2, 0] &&
      mk stereoS16 [1, 0, 2, 0] == mk stereoS16 [1, 0, 2, 0, 9] &&
      mk stereoS16 [1, 0, 2, 0] != mk stereoS16 [1, 0, 3, 0]))
  return fails

/-- The PCM buffer suite. -/
def suite : Suite where
  name := "audio.pcm"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Pcm
