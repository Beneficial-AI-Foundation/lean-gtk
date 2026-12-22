import LeanGtk.Audio.Wav
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# WAV suite (task 20.6; Plan.md §4.15 M-4)

Fixed files, one test for each doubtful case in the module doc of `LeanGtk/Audio/Wav.lean`,
round trips, and deterministic mutations of good files. The files are built here byte by byte
(`file`, `chunk`, `fmt`), not with the library's `riff`, so a mistake in the layout cannot
cancel out. The properties are proved in `LeanGtk/Proofs/Stability/Wav.lean`; these tests
exercise the compiled code. The long fuzz campaign is task 20.18.
-/

namespace Tests.Audio.Wav

open LeanGtk LeanGtk.Audio LeanGtk.Audio.Wav Tests.Kit

/-! ## Building files -/

/-- Bytes from numbers (each taken modulo 256). -/
def bytesOf (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

/-- A little-endian number of `n` bytes. -/
def le (n x : Nat) : List Nat := (List.range n).map fun i => x / 256 ^ i % 256

/-- The codes of an ASCII word. -/
def word (s : String) : List Nat := s.toList.map Char.toNat

/-- A chunk whose size field says `size`, with no pad byte. -/
def rawChunk (name : String) (size : Nat) (body : List Nat) : List Nat :=
  word name ++ le 4 size ++ body

/-- A chunk with the right size and pad byte. -/
def chunk (name : String) (body : List Nat) : List Nat :=
  rawChunk name body.length (body ++ List.replicate (body.length % 2) 0)

/-- The 16 bytes of a format chunk body, every field given. -/
def fmtRaw (tag channels rate byteRate align bits : Nat) : List Nat :=
  le 2 tag ++ le 2 channels ++ le 4 rate ++ le 4 byteRate ++ le 2 align ++ le 2 bits

/-- A consistent PCM format chunk. -/
def fmt (channels rate bits : Nat) : List Nat :=
  chunk "fmt " (fmtRaw 1 channels rate (rate * channels * (bits / 8)) (channels * (bits / 8)) bits)

/-- The sub-format identifier of PCM. -/
def pcmGuid : List Nat := [1, 0, 0, 0, 0, 0, 0x10, 0, 0x80, 0, 0, 0xaa, 0, 0x38, 0x9b, 0x71]

/-- An extensible format chunk for 48 000 Hz, stereo, 16 bits. -/
def fmtExt (extra validBits : Nat) (guid : List Nat) : List Nat :=
  chunk "fmt " (fmtRaw 0xfffe 2 48000 192000 4 16 ++ le 2 extra ++ le 2 validBits ++ le 4 3 ++ guid)

/-- A file whose RIFF size is `size`. -/
def fileSized (size : Nat) (chunks : List Nat) : ByteArray :=
  bytesOf (word "RIFF" ++ le 4 size ++ word "WAVE" ++ chunks)

/-- A file with the right RIFF size. -/
def file (chunks : List Nat) : ByteArray := fileSized (4 + chunks.length) chunks

/-- The 32-bit size a streaming writer leaves. -/
@[noinline] def unknownSize : Nat := 0xffffffff

/-! ## Reading results -/

/-- `decode` under the default limits. -/
def dec (b : ByteArray) : Result Pcm := decode Limits.default b

/-- Rate, channels, bits and bytes of an accepted file. -/
def shown (r : Result Pcm) : Option (Nat × Nat × Nat × List Nat) :=
  r.toOption.map fun p =>
    (p.spec.rate, p.spec.channels.count, 8 * p.spec.format.width, p.bytes.toList.map UInt8.toNat)

/-- Is the result a "malformed wav" error at this offset? -/
def badAt (r : Result Pcm) (offset : Nat) : Bool :=
  match r with
  | .error (.malformed "wav" o _) => o == offset
  | _ => false

/-- Is the result an "unsupported" error? -/
def isUnsupported {α : Type} (r : Result α) : Bool :=
  match r with
  | .error (.unsupported _) => true
  | _ => false

/-- Is the result exactly this limit error? -/
def isLimit {α : Type} (r : Result α) (kind : LimitKind) (value bound : Nat) : Bool :=
  match r with
  | .error e => e == .limitExceeded kind value bound
  | .ok _ => false

/-- The default limits with another clip limit. -/
def limitsWithClip (n : Nat) : Limits := { Limits.default with audioClip := n }

/-- A clip from raw material; a partial last frame is cut off. -/
def mkClip (rate : Nat) (stereo s16 : Bool) (raw : List Nat) : Pcm :=
  let s : Audio.Spec :=
    { rate, channels := if stereo then .stereo else .mono, format := if s16 then .s16le else .u8 }
  let b := bytesOf (raw.take (raw.length / s.frameBytes * s.frameBytes))
  if h : s.WholeFrames b.size then ⟨s, b, h⟩ else Pcm.empty s

/-! ## Fixed files -/

/-- Four bytes of stereo 16-bit data used below: one frame. -/
def frame : List Nat := [1, 0, 2, 0]

/-- The clip most accepted files below hold. -/
def oneFrame : Option (Nat × Nat × Nat × List Nat) := some (48000, 2, 16, frame)

/-- The format chunk most files below use. -/
def fmtStd : List Nat := fmt 2 48000 16

/-- The canonical file of `oneFrame`, every byte written out. -/
def golden : List Nat :=
  [0x52, 0x49, 0x46, 0x46, 40, 0, 0, 0, 0x57, 0x41, 0x56, 0x45,
   0x66, 0x6d, 0x74, 0x20, 16, 0, 0, 0, 1, 0, 2, 0, 0x80, 0xbb, 0, 0, 0, 0xee, 2, 0, 4, 0, 16, 0,
   0x64, 0x61, 0x74, 0x61, 4, 0, 0, 0, 1, 0, 2, 0]

/-- Files that are accepted. -/
def accepted : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "the canonical file, byte for byte"
    (shown (dec (bytesOf golden)) == oneFrame &&
      (encode Limits.default (mkClip 48000 true true frame)).toOption == some (bytesOf golden) &&
      file (fmtStd ++ chunk "data" frame) == bytesOf golden))
  fails := fails + (← expect "every layout and width"
    (shown (dec (file (fmt 1 8000 8 ++ chunk "data" [9, 8]))) == some (8000, 1, 8, [9, 8]) &&
      shown (dec (file (fmt 2 22050 8 ++ chunk "data" [9, 8]))) == some (22050, 2, 8, [9, 8]) &&
      shown (dec (file (fmt 1 44100 16 ++ chunk "data" [9, 8]))) == some (44100, 1, 16, [9, 8]) &&
      shown (dec (file (fmt 2 192000 16 ++ chunk "data" frame))) == some (192000, 2, 16, frame)))
  fails := fails + (← expect "unknown chunks are skipped before, between and after"
    (let list := chunk "LIST" (word "INFOISFT" ++ [1, 2, 3])
     [list ++ fmtStd ++ chunk "data" frame, fmtStd ++ list ++ chunk "data" frame,
      fmtStd ++ chunk "data" frame ++ list,
      list ++ list ++ fmtStd ++ list ++ chunk "data" frame ++ list ++ chunk "id3 " []].all
        fun cs => shown (dec (file cs)) == oneFrame))
  fails := fails + (← expect "names are compared exactly: `Data` and `fmt0` are unknown"
    (shown (dec (file (chunk "fmt0" [1] ++ fmtStd ++ chunk "Data" [7, 7] ++ chunk "data" frame)))
      == oneFrame))
  fails := fails + (← expect "odd data: with its pad byte, without it, and with it not counted"
    (let cs := fmt 1 8000 8 ++ rawChunk "data" 3 [5, 6, 7]
     let want := some (8000, 1, 8, [5, 6, 7])
     shown (dec (file (cs ++ [0]))) == want && shown (dec (file cs)) == want &&
       shown (dec (fileSized (4 + cs.length) (cs ++ [0]))) == want &&
       shown (dec (file (cs ++ [99]))) == want))
  fails := fails + (← expect "no data bytes: a clip with no frames"
    (shown (dec (file (fmtStd ++ chunk "data" []))) == some (48000, 2, 16, [])))
  fails := fails + (← expect "a longer format chunk: the extra bytes are ignored"
    (let longer := chunk "fmt " (fmtRaw 1 2 48000 192000 4 16 ++ [0, 0])
     shown (dec (file (longer ++ chunk "data" frame))) == oneFrame))
  fails := fails + (← expect "extensible PCM"
    (shown (dec (file (fmtExt 22 16 pcmGuid ++ chunk "data" frame))) == oneFrame))
  return fails

/-- Files that are refused, each with its reason. -/
def refused : IO Nat := do
  let mut fails := 0
  let data := chunk "data" frame
  let good := fmtStd ++ data
  fails := fails + (← expect "the limit is tested first, from the size alone"
    ((decode (limitsWithClip 48) (bytesOf golden)).isOk &&
      isLimit (decode (limitsWithClip 47) (bytesOf golden)) .audioClip 48 47 &&
      isLimit (decode (limitsWithClip 5) (bytesOf [1, 2, 3, 4, 5, 6])) .audioClip 6 5))
  fails := fails + (← expect "every proper prefix of a file is refused"
    ((List.range golden.length).all fun n => !(dec (bytesOf (golden.take n))).isOk))
  fails := fails + (← expect "not RIFF, and RIFF but not WAVE"
    (badAt (dec (bytesOf (word "RIFX" ++ golden.drop 4))) 0 &&
      badAt (dec (bytesOf (word "RF64" ++ golden.drop 4))) 0 &&
      badAt (dec (bytesOf (golden.take 8 ++ word "AVI " ++ golden.drop 12))) 8))
  -- With 39 the last byte is the pad byte of an odd size, so it is the data chunk that overruns.
  fails := fails + (← expect "RIFF size: too large, too small, 0 and 0xFFFFFFFF"
    (badAt (dec (fileSized 41 good)) 0 && badAt (dec (fileSized 39 good)) 36 &&
      badAt (dec (fileSized 38 good)) 46 && badAt (dec (fileSized 0 good)) 8 &&
      badAt (dec (fileSized unknownSize good)) 0))
  fails := fails + (← expect "trailing bytes"
    (badAt (dec (bytesOf (golden ++ [0]))) 48 && badAt (dec (bytesOf (golden ++ golden))) 48))
  fails := fails + (← expect "streaming writer: data size 0 or 0xFFFFFFFF with samples after it"
    (badAt (dec (fileSized 36 (fmtStd ++ rawChunk "data" 0 frame))) 44 &&
      badAt (dec (file (fmtStd ++ rawChunk "data" unknownSize frame))) 36))
  fails := fails + (← expect "a chunk that runs past the end by one byte"
    (badAt (dec (file (fmtStd ++ rawChunk "data" 5 frame))) 36 &&
      badAt (dec (file (good ++ rawChunk "LIST" 3 [1, 2]))) 48))
  fails := fails + (← expect "1 to 7 bytes left where a chunk should start"
    ((List.range 7).all fun n => !(dec (file (good ++ List.replicate (n + 1) 0))).isOk))
  fails := fails + (← expect "a missing pad byte before another chunk"
    (!(dec (file (fmt 1 8000 8 ++ rawChunk "data" 3 [5, 6, 7] ++ chunk "LIST" [1, 2]))).isOk))
  fails := fails + (← expect "chunks twice, out of order or missing"
    (badAt (dec (file (fmtStd ++ fmtStd ++ data))) 44 && badAt (dec (file (good ++ fmtStd))) 56 &&
      badAt (dec (file (good ++ data))) 56 && badAt (dec (file (data ++ fmtStd))) 20 &&
      badAt (dec (file data)) 20 && badAt (dec (file fmtStd)) 12 && badAt (dec (file [])) 12 &&
      badAt (dec (file (chunk "LIST" []))) 12))
  fails := fails + (← expect "data that is not whole frames is never cut"
    ([1, 2, 3, 5, 6, 7].all fun n =>
      badAt (dec (file (fmtStd ++ chunk "data" (List.replicate n 1)))) 44))
  fails := fails + (← expect "a short format chunk"
    ((List.range 16).all fun n =>
      !(dec (file (chunk "fmt " ((fmtRaw 1 2 48000 192000 4 16).take n) ++ data))).isOk))
  let withFmt := fun (body : List Nat) => dec (file (chunk "fmt " body ++ data))
  fails := fails + (← expect "other encodings, layouts and widths are unsupported"
    ([fmtRaw 3 2 48000 384000 8 32, fmtRaw 6 2 48000 96000 2 8, fmtRaw 0 2 48000 192000 4 16,
      fmtRaw 1 0 48000 0 0 16, fmtRaw 1 6 48000 576000 12 16, fmtRaw 1 2 48000 288000 6 24,
      fmtRaw 1 2 48000 0 0 0, fmtRaw 1 1 48000 48000 1 4].all fun f => isUnsupported (withFmt f)))
  fails := fails + (← expect "block size and byte rate must agree with the other fields"
    (badAt (withFmt (fmtRaw 1 2 48000 192000 2 16)) 32 &&
      badAt (withFmt (fmtRaw 1 2 48000 191999 4 16)) 28 &&
      badAt (withFmt (fmtRaw 1 2 48000 0 4 16)) 28))
  fails := fails + (← expect "the rate must be in scope"
    (isLimit (dec (file (fmt 2 192001 16 ++ data))) .audioRate 192001 192000 &&
      isUnsupported (dec (file (fmt 2 7999 16 ++ data))) &&
      isUnsupported (dec (file (fmt 2 0 16 ++ data)))))
  fails := fails + (← expect "extensible: not PCM, padded samples, short extension"
    (isUnsupported (dec (file (fmtExt 22 16 (3 :: pcmGuid.drop 1) ++ data))) &&
      isUnsupported (dec (file (fmtExt 22 16 (pcmGuid.take 15 ++ [0x72]) ++ data))) &&
      isUnsupported (dec (file (fmtExt 22 12 pcmGuid ++ data))) &&
      badAt (dec (file (fmtExt 21 16 pcmGuid ++ data))) 36 &&
      !(dec (file (fmtExt 22 16 (pcmGuid.take 15) ++ data))).isOk &&
      !(withFmt (fmtRaw 0xfffe 2 48000 192000 4 16)).isOk))
  -- Half a million empty chunks named by four zero bytes: one step each, in constant stack.
  let zeros := 4194304
  let many := bytesOf (word "RIFF" ++ le 4 (4 + zeros) ++ word "WAVE") ++ fillBytes zeros 0
  let (r, steps) := decodeCounted Limits.default many
  fails := fails + (← expect "many empty chunks: one step for every eight bytes"
    (badAt r 12 && steps == zeros / 8))
  return fails

/-- The encoder's own refusals, and the pad byte. -/
def encoder : IO Nat := do
  let mut fails := 0
  let clip := mkClip 48000 true true frame
  fails := fails + (← expect "encode: exactly at the limit, and one byte below it"
    ((encode (limitsWithClip 48) clip).isOk &&
      isLimit (encode (limitsWithClip 47) clip) .audioClip 48 47))
  fails := fails + (← expect "encode: the pad byte counts towards the limit"
    (let odd := mkClip 8000 false false [1, 2, 3]
     ((encode (limitsWithClip 48) odd).toOption.map (·.toList.map UInt8.toNat |>.drop 40)) ==
         some [3, 0, 0, 0, 1, 2, 3, 0] &&
       isLimit (encode (limitsWithClip 47) odd) .audioClip 48 47))
  fails := fails + (← expect "encode: the rate must be in scope"
    (isUnsupported (encode Limits.default (mkClip 7999 true true frame)) &&
      isLimit (encode Limits.default (mkClip 192001 true true frame)) .audioRate 192001 192000))
  let wide := { Limits.default with audioRate := unknownSize }
  fails := fails + (← expect "encode: the byte rate must fit its field"
    (isUnsupported (encode wide (mkClip 1073741824 true true frame)) &&
      (match encode wide (mkClip 1073741823 true true frame) with
        | .ok b => (decode wide b).toOption == some (mkClip 1073741823 true true frame)
        | .error _ => false)))
  return fails

/-! ## Properties -/

/-- Raw material for a clip. -/
def genClip : Gen ((Bool × Bool) × (Nat × List Nat)) :=
  Gen.pair (Gen.pair Gen.bool Gen.bool)
    (Gen.pair (Gen.natRange 8000 192000) (Gen.listOf 40 (Gen.nat 255)))

/-- What every result must satisfy, checked without the library's lemmas: an accepted clip is
whole frames at a rate in scope, and its bytes stand in the file right after a data header with
their size. The counter agrees and stays within its bound. -/
def sound (b : ByteArray) : Bool :=
  let (counted, steps) := decodeCounted Limits.default b
  steps ≤ b.size / 8 &&
    match dec b with
    | .error e => (match counted with | .error e' => e == e' | .ok _ => false)
    | .ok p =>
      let n := p.bytes.size
      let head := bytesOf (word "data" ++ le 4 n)
      counted.toOption == some p &&
        n % (p.spec.channels.count * p.spec.format.width) == 0 &&
        8000 ≤ p.spec.rate && p.spec.rate ≤ 192000 &&
        (List.range (b.size + 1)).any fun i =>
          b.extract i (i + 8) == head && b.extract (i + 8) (i + 8 + n) == p.bytes

/-- The good files the mutations start from. -/
def seeds : Array ByteArray := #[
  bytesOf golden,
  file (fmt 1 8000 8 ++ chunk "LIST" [1, 2, 3] ++ chunk "data" [5, 6, 7] ++ chunk "id3 " [4]),
  file (fmtExt 22 16 pcmGuid ++ chunk "data" (frame ++ frame) ++ chunk "LIST" [])]

/-- One change to a file: a byte replaced (by any value, or one that is often a boundary), a
byte inserted, a byte removed, or the end cut off. -/
def mutate (b : ByteArray) : (Nat × Nat) × (Nat × Nat) → ByteArray
  | ((kind, pos), (value, pick)) =>
    let i := pos % (b.size + 1)
    let v := UInt8.ofNat (if pick < 8 then [0, 1, 2, 4, 8, 16, 0x7f, 0xff].getD pick 0 else value)
    match kind with
    | 0 => b.extract 0 i ++ ⟨#[v]⟩ ++ b.extract i b.size
    | 1 => b.extract 0 i ++ b.extract (i + 1) b.size
    | 2 => b.extract 0 i
    | _ => if i < b.size then b.extract 0 i ++ ⟨#[v]⟩ ++ b.extract (i + 1) b.size else b

/-- Raw material for one change; most replace a byte. -/
def genMutation : Gen ((Nat × Nat) × (Nat × Nat)) :=
  Gen.pair (Gen.pair (Gen.nat 15) (Gen.nat 9999)) (Gen.pair (Gen.nat 255) (Gen.nat 15))

/-- Property checks. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "decode (encode clip) = clip" genClip
    (fun ((st, s16), (rate, raw)) =>
      let p := mkClip rate st s16 raw
      match encode Limits.default p with
      | .error _ => false
      | .ok b => b.size == 44 + p.bytes.size + p.bytes.size % 2 &&
          (dec b).toOption == some p && sound b)
    (trials := trials))
  fails := fails + (← check "an unknown chunk anywhere changes nothing"
    (Gen.pair genClip (Gen.pair (Gen.nat 2) (Gen.listOf 9 (Gen.nat 255))))
    (fun (((st, s16), (rate, raw)), (place, body)) =>
      let p := mkClip rate st s16 raw
      let f := fmt p.spec.channels.count rate (if s16 then 16 else 8)
      let d := chunk "data" (p.bytes.toList.map UInt8.toNat)
      let x := chunk "junk" body
      let cs := match place with
        | 0 => x ++ f ++ d
        | 1 => f ++ x ++ d
        | _ => f ++ d ++ x
      (dec (file cs)).toOption == some p)
    (trials := trials))
  fails := fails + (← check "mutated files: an error, or whole frames that stand in the file"
    (Gen.pair (Gen.nat 2) (Gen.pair genMutation (Gen.listOf 3 genMutation)))
    (fun (which, (m, ms)) => sound ((m :: ms).foldl mutate (seeds.getD which ByteArray.empty)))
    (trials := 6 * trials))
  fails := fails + (← check "bytes that are not a file" (Gen.listOf 60 (Gen.nat 255))
    (fun raw => sound (bytesOf raw) && !(dec (bytesOf raw)).isOk)
    (trials := trials))
  return fails

/-- Every byte of every seed file replaced by each of eight values: all are sound, and both
outcomes occur, so the mutations reach past the first checks. -/
def sweep : IO Nat := do
  let mut good := 0
  let mut bad := 0
  let mut unsound := 0
  for b in seeds do
    for i in [0:b.size] do
      for v in [0, 1, 2, 4, 8, 16, 0x7f, 0xff] do
        let m := b.extract 0 i ++ bytesOf [v] ++ b.extract (i + 1) b.size
        if !sound m then unsound := unsound + 1
        if (dec m).isOk then good := good + 1 else bad := bad + 1
  expect s!"byte sweep: {good} accepted, {bad} refused, {unsound} unsound"
    (unsound == 0 && good > 100 && bad > 100)

/-- The WAV suite. -/
def suite : Suite where
  name := "audio.wav"
  run := do
    return (← accepted) + (← refused) + (← encoder) + (← props) + (← sweep)

end Tests.Audio.Wav
