import LeanGtk.Audio.Wav
import Tests.Kit.Prop

/-!
# WAV files, damaged by somebody who knows the format (Plan.md §4.15 M-4, §9)

`lake exe fuzz wav [cases [seed [start]]]`. A case is a small file described in parts (`Case`):
chunks with their names, bodies, size fields and pad bytes, and then edits of single bytes. The
generator starts from a file that should be accepted and spoils it in up to three places: size
fields (off by one, zero, a streaming writer's `0xFFFFFFFF`), the order and number of chunks,
odd sizes with and without a pad byte, fields of the format chunk that disagree or wrap at 32
bits, extensible formats, files cut short or continued, files at and just above the limit, and
plain random bytes.

**What the checker adds to the theorems.** M-4 is proved of `Wav.decode` as it is written. Here
the compiled code runs, and what it says is compared with `judge`, a second reading of the table
of doubtful files in the module doc of `LeanGtk/Audio/Wav.lean`. `judge` works on plain offsets
and `Nat`s and shares no code with the library, so it also checks that the definitions say what
the table says. For every case:

* the file is accepted exactly when `judge` accepts it, with the same rate, layout and sample
  format, and the sound is the bytes of the data chunk;
* a refusal has the kind `judge` expects (malformed, unsupported, over a limit), and the offset of
  a malformed file lies in the chunk that is wrong;
* `decodeCounted` agrees with `decode` and reads exactly the chunks `judge` reads, at most one for
  every eight bytes: a loop would show here and not only as a campaign that does not end;
* an accepted clip is encoded to the canonical file, which is built here byte by byte (`canonical`)
  and must be equal, and decoding that gives the clip back; under a limit one byte smaller the
  encoder refuses.

A failing case is reduced with the shrinking loop of the test kit and printed as a hex dump.
-/

namespace Tests.Fuzz.Wav
open LeanGtk Tests.Kit
open LeanGtk.Audio (Pcm)

/-- Low limits, so that the generated files reach them. The size is odd: only then can a file
without its last pad byte be accepted although its canonical form is one byte too large. -/
def limits : Limits := { Limits.default with audioClip := 2047, audioRate := 96000 }

/-! ## A second reading of the format -/

/-- What a file should give. -/
inductive Verdict where
  /-- A clip: its format, and where its sound is in the file. -/
  | clip (rate channels bits start size : Nat)
  /-- Malformed, at an offset between these two. -/
  | malformed (low high : Nat)
  /-- An encoding out of scope. -/
  | unsupported
  /-- The file is larger than the limit. -/
  | tooLarge
  /-- The rate is above the limit. -/
  | tooFast (rate : Nat)
  /-- The rate is below 8000 Hz. -/
  | tooSlow (rate : Nat)
  deriving Repr, BEq

private def at_ (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

private def le2 (b : ByteArray) (i : Nat) : Nat := at_ b i + 256 * at_ b (i + 1)

private def le4 (b : ByteArray) (i : Nat) : Nat := le2 b i + 65536 * le2 b (i + 2)

private def named (b : ByteArray) (i : Nat) (name : String) : Bool :=
  (List.range 4).all fun k => at_ b (i + k) == (name.toList[k]?.getD ' ').toNat

private def pcmGuid : List Nat :=
  [1, 0, 0, 0, 0, 0, 0x10, 0, 0x80, 0, 0, 0xaa, 0, 0x38, 0x9b, 0x71]

/-- The format chunk with `n` bytes of body at `p`: rate, channels and bits, or what is wrong. -/
private def judgeFormat (b : ByteArray) (p n : Nat) : Except Verdict (Nat × Nat × Nat) := do
  let bad := Verdict.malformed p (p + n)
  if n < 16 then throw bad
  let tag := le2 b p
  let channels := le2 b (p + 2)
  let rate := le4 b (p + 4)
  let bits := le2 b (p + 14)
  if tag == 0xfffe then
    if n < 40 || le2 b (p + 16) < 22 then throw bad
    unless (List.range 16).all fun i => some (at_ b (p + 24 + i)) == pcmGuid[i]? do
      throw .unsupported
    if le2 b (p + 18) != bits then throw .unsupported
  else if tag != 1 then throw .unsupported
  unless (channels == 1 || channels == 2) && (bits == 8 || bits == 16) do throw .unsupported
  let frame := channels * (bits / 8)
  if le2 b (p + 12) != frame || le4 b (p + 8) != rate * frame then throw bad
  if rate > limits.audioRate then throw (.tooFast rate)
  if rate < 8000 then throw (.tooSlow rate)
  return (rate, channels, bits)

/-- What the file should give, and how many chunks have to be read inside the outer one. -/
def judge (b : ByteArray) : Verdict × Nat := Id.run do
  let size := b.size
  if size > limits.audioClip then return (.tooLarge, 0)
  if size < 12 || !named b 0 "RIFF" || !named b 8 "WAVE" then return (.malformed 0 size, 0)
  let stop := 8 + le4 b 4
  -- The outer chunk is the whole file; only its own pad byte may follow.
  if stop < 12 || !(stop == size || (stop + 1 == size && stop % 2 == 1)) then
    return (.malformed 0 size, 0)
  let mut p := 12
  let mut chunks := 0
  let mut format : Option (Nat × Nat × Nat) := none
  let mut data : Option (Nat × Nat) := none
  for _ in [:size] do
    if p == stop then break
    chunks := chunks + 1
    let n := le4 b (p + 4)
    if stop < p + 8 || stop < p + 8 + n then return (.malformed p stop, chunks)
    let body := p + 8
    let bad := Verdict.malformed p (body + n)
    if named b p "fmt " then
      if format.isSome then return (bad, chunks)
      match judgeFormat b body n with
      | .error v => return (v, chunks)
      | .ok f => format := some f
    else if named b p "data" then
      match format with
      | none => return (bad, chunks)
      | some (_, channels, bits) =>
        if data.isSome || n % (channels * (bits / 8)) != 0 then return (bad, chunks)
        data := some (body, n)
    p := min stop (body + n + n % 2)
  match format, data with
  | some (rate, channels, bits), some (start, n) =>
    return (.clip rate channels bits start n, chunks)
  | _, _ => return (.malformed 0 size, chunks)

/-! ## Building files -/

private def bytesOf (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

private def le (n x : Nat) : List Nat := (List.range n).map fun i => x / 256 ^ i % 256

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def formatBody (tag channels rate byteRate align bits : Nat) : List Nat :=
  le 2 tag ++ le 2 channels ++ le 4 rate ++ le 4 byteRate ++ le 2 align ++ le 2 bits

/-- The one file the encoder may write for a clip. -/
def canonical (rate channels bits : Nat) (sound : ByteArray) : ByteArray :=
  let frame := channels * (bits / 8)
  let pad := sound.size % 2
  bytesOf (ascii "RIFF" ++ le 4 (36 + sound.size + pad) ++ ascii "WAVEfmt " ++ le 4 16 ++
    formatBody 1 channels rate (rate * frame) frame bits ++ ascii "data" ++ le 4 sound.size) ++
    sound ++ bytesOf (List.replicate pad 0)

/-- One chunk of a file. -/
structure Part where
  /-- Its name; four characters. -/
  name : String
  /-- Its body. -/
  body : ByteArray
  /-- What its size field says, if not the size of the body. -/
  says : Option Nat := none
  /-- The bytes after the body, if not the right padding. -/
  pad : Option (List Nat) := none

/-- A file in parts. -/
structure Case where
  /-- The chunks after `WAVE`. -/
  parts : List Part
  /-- What the outer size field says, if not the right size. -/
  says : Option Nat := none
  /-- Bytes after the outer chunk. -/
  tail : List Nat := []
  /-- Only so many bytes of the file are there. -/
  cut : Option Nat := none
  /-- Bytes replaced at the end, by position (modulo the size) and value. -/
  edits : List (Nat × Nat) := []

private def Part.bytes (p : Part) : ByteArray :=
  bytesOf (ascii p.name ++ le 4 (p.says.getD p.body.size)) ++ p.body ++
    bytesOf (p.pad.getD (List.replicate (p.body.size % 2) 0))

/-- The bytes of the file. -/
def Case.bytes (c : Case) : ByteArray :=
  let body := c.parts.foldl (fun b p => b ++ p.bytes) (bytesOf (ascii "WAVE"))
  let whole := bytesOf (ascii "RIFF" ++ le 4 (c.says.getD body.size)) ++ body ++ bytesOf c.tail
  let whole := match c.cut with
    | some n => whole.extract 0 n
    | none => whole
  c.edits.foldl (fun b (i, x) =>
    let i := i % max 1 b.size
    if h : i < b.size then b.set i (UInt8.ofNat x) else b) whole

/-! ## Generating -/

private def pick {α : Type} (first : α) (more : List α) : Gen α :=
  Gen.oneOf (pure first) (more.map pure)

private def noise (n : Nat) : Gen ByteArray := do
  return ⟨((← Gen.vector n Gen.uint64).map UInt64.toUInt8).toArray⟩

private def rates : Gen Nat := do
  match ← Gen.nat 7 with
  | 0 => Gen.nat 96100
  | 1 => pick 7999 [0, 96001, 0x40000000, 0x80000000, 0xffffffff]
  | _ => pick 48000 [8000, 11025, 22050, 44100, 96000]

/-- Where a 32-bit field wraps. -/
@[noinline] private def wrap : Nat := 4294967296

private def formatPart (channels bits : Nat) : Gen Part := do
  let rate ← rates
  let frame := channels * (bits / 8)
  -- The byte rate wraps at 32 bits, as a careless writer would leave it.
  let byteRate := rate * frame % wrap
  let body ← match ← Gen.nat 5 with
    | 0 => pure (formatBody 0xfffe channels rate byteRate frame bits ++
        le 2 (← pick 22 [22, 22, 21, 0, 40]) ++ le 2 (← pick bits [bits, bits, bits - 1]) ++
        le 4 (← Gen.nat 3) ++ pcmGuid)
    | 1 =>
      let extra ← Gen.nat 5
      pure (formatBody 1 channels rate byteRate frame bits ++ List.replicate extra 9)
    | _ => pure (formatBody 1 channels rate byteRate frame bits)
  return { name := "fmt ", body := bytesOf body }

private def otherPart : Gen Part := do
  let name ← pick "LIST" ["fact", "Data", "fmt\x00", "RIFF", "WAVE", "cue "]
  return { name, body := ← noise (← Gen.nat 9) }

/-- A file that should be accepted, unless its rate or its size is out of range. -/
private def good : Gen Case := do
  let channels ← Gen.natRange 1 2
  let bits ← pick 8 [16]
  let frame := channels * (bits / 8)
  let format ← formatPart channels bits
  let before ← Gen.listOf 1 otherPart
  let between ← Gen.listOf 2 otherPart
  let after ← Gen.listOf 1 otherPart
  let used := (before ++ between ++ after ++ [format]).foldl (fun n p => n + p.bytes.size) 20
  let room := limits.audioClip - used
  let frames ← match ← Gen.nat 19 with
    | 0 => pure (room / frame)
    | 1 => pure (room / frame + 1)
    | 2 | 3 => pure 0
    | 4 | 5 => Gen.nat 200
    | _ => Gen.nat 12
  -- A file that ends with odd data may lack the pad byte.
  let pad := if after.isEmpty && (← Gen.nat 3) == 0 then some [] else none
  let data : Part := { name := "data", body := ← noise (frames * frame), pad }
  return { parts := before ++ [format] ++ between ++ [data] ++ after }

private def wrongSize (n : Nat) : Gen Nat := do
  match ← Gen.nat 8 with
  | 0 => return 0
  | 1 => return 0xffffffff
  | 2 => return n + 1
  | 3 => return n - 1
  | 4 => return n + 8
  | 5 => return 0x80000000 + n
  | 6 => return 0xfffffff8
  | 7 => return n + 2
  | _ => Gen.nat (2 * n + 8)

private def atPart (c : Case) (f : Part → Gen Part) : Gen Case := do
  let i ← Gen.nat (c.parts.length - 1)
  match c.parts[i]? with
  | none => return c
  | some p => return { c with parts := c.parts.set i (← f p) }

private def replace (b : ByteArray) (i : Nat) (xs : List Nat) : ByteArray :=
  b.extract 0 i ++ bytesOf xs ++ b.extract (i + xs.length) b.size

/-- One piece of damage. -/
private def damage (c : Case) : Gen Case := do
  let size := c.bytes.size
  match ← Gen.nat 15 with
  | 0 | 1 => atPart c fun p => do return { p with says := some (← wrongSize p.body.size) }
  | 2 => return { c with says := some (← wrongSize (size - 8)) }
  | 3 => return { c with cut := some (← Gen.nat size) }
  | 4 => return { c with tail := (← Gen.vector (← Gen.natRange 1 9) (Gen.nat 255)) }
  | 5 => atPart c fun p => do return { p with pad := ← pick (some []) [some [7], some [0, 0]] }
  | 6 => return { c with parts := c.parts.reverse }
  | 7 =>
    let i ← Gen.nat (c.parts.length - 1)
    return { c with parts := c.parts ++ (c.parts.drop i).take 1 }
  | 8 =>
    let i ← Gen.nat (c.parts.length - 1)
    return { c with parts := c.parts.take i ++ c.parts.drop (i + 1) }
  | 9 | 10 =>
    -- One field of the format chunk.
    let (i, n) ← pick (0, 2) [(2, 2), (4, 4), (8, 4), (12, 2), (14, 2), (16, 2), (18, 2), (24, 2)]
    let value ← match ← Gen.nat 2 with
      | 0 => Gen.nat 32
      | 1 => pick 0xffff [0, 0xfffe, 0x10001, 24, 32, 0x80000000]
      | _ => rates
    return { c with parts := c.parts.map fun p =>
      if p.name == "fmt " then { p with body := replace p.body i (le n value) } else p }
  | 11 => atPart c fun p => do
      -- One byte more or less in a body, with a size field that agrees.
      if ← Gen.bool then return { p with body := p.body.push 1 }
      else return { p with body := p.body.extract 0 (p.body.size - 1) }
  | 12 => atPart c fun p => do return { p with name := ← pick "data" ["fmt ", "FMT ", "LIST"] }
  | 13 => return { c with edits := c.edits ++ [(← Gen.nat 11, ← Gen.nat 255)] }
  | _ =>
    let edit := do return (← Gen.nat (size + 7), ← Gen.nat 255)
    return { c with edits := c.edits ++ (← Gen.vector (← Gen.natRange 1 3) edit) }

/-- Two chunks and sound up to the limit or just above it, with or without the pad byte. -/
private def full : Gen Case := do
  let format ← formatPart 1 8
  let room := limits.audioClip - 20 - format.body.size - 8
  let pad ← pick none [some []]
  return { parts := [format, { name := "data", body := ← noise (room + (← Gen.nat 1)), pad }] }

/-- A file that should be accepted, spoiled in up to three places, or noise. -/
def gen : Gen Case := do
  let kind ← Gen.nat 39
  if kind == 0 then return { parts := [], tail := (← noise 40).toList.map (·.toNat) }
  if kind == 1 then return ← full
  let mut c ← good
  for _ in [:← pick 0 [1, 1, 1, 2, 3]] do
    c ← damage c
  return c

/-! ## Checking -/

/-- How many cases ended how. -/
structure Stats where
  /-- Accepted, and equal to its canonical file. -/
  canonical : Nat := 0
  /-- Accepted in another form. -/
  accepted : Nat := 0
  /-- Of the accepted ones, those without sound. -/
  silent : Nat := 0
  /-- Accepted, but the canonical file is one byte too large. -/
  unencodable : Nat := 0
  /-- Malformed in the outer chunk. -/
  outer : Nat := 0
  /-- Malformed inside. -/
  malformed : Nat := 0
  /-- Out of scope. -/
  unsupported : Nat := 0
  /-- Larger than the limit. -/
  tooLarge : Nat := 0
  /-- A rate out of range. -/
  rate : Nat := 0
  /-- The most chunks read in one file. -/
  maxChunks : Nat := 0
  deriving Repr

/-- Every outcome was reached, and each case has one. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  let kinds := [s.canonical, s.accepted, s.unencodable, s.outer, s.malformed, s.unsupported,
    s.tooLarge, s.rate]
  kinds.foldl (· + ·) 0 == count && (count < 100000 || (0 < s.silent && kinds.all (0 < ·)))

private def shows (v : Verdict) : String :=
  (toString (repr v)).replace "Tests.Fuzz.Wav.Verdict." ""

private def say (r : Result Pcm) : String :=
  match r with
  | .ok p => s!"a clip of {p.bytes.size} bytes, {repr p.spec}"
  | .error e => s!"the error '{e}'"

/-- Whether the decoder said what `judge` expects. -/
private def agrees (b : ByteArray) (v : Verdict) (r : Result Pcm) : Bool :=
  match v, r with
  | .clip rate channels bits start size, .ok p =>
    p.spec.rate == rate && p.spec.channels == (if channels == 1 then .mono else .stereo) &&
      p.spec.format == (if bits == 8 then .u8 else .s16le) &&
      p.bytes == b.extract start (start + size)
  | .malformed low high, .error (.malformed source offset _) =>
    source == "wav" && low ≤ offset && offset ≤ high && offset ≤ b.size
  | .unsupported, .error (.unsupported _) => true
  | .tooLarge, .error e => e == .limitExceeded .audioClip b.size limits.audioClip
  | .tooFast rate, .error e => e == .limitExceeded .audioRate rate limits.audioRate
  | .tooSlow rate, .error e => e == Audio.Spec.rateTooLow rate
  | _, _ => false

/-- Checks one file against everything the module doc lists. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let (v, chunks) := judge b
  let r := Audio.Wav.decode limits b
  unless agrees b v r do throw s!"expected {shows v}, but got {say r}"
  let (again, steps) := Audio.Wav.decodeCounted limits b
  unless agrees b v again && steps == chunks && 8 * steps ≤ b.size do
    throw s!"the counting decoder gave {say again} after {steps} chunks instead of {chunks}"
  let stats := { stats with maxChunks := max stats.maxChunks chunks }
  match v, r with
  | .clip rate channels bits start size, .ok p =>
    let want := canonical rate channels bits (b.extract start (start + size))
    let stats := if size == 0 then { stats with silent := stats.silent + 1 } else stats
    let tight := { limits with audioClip := want.size - 1 }
    match Audio.Wav.encode tight p with
    | .ok _ => throw "encoded above the limit"
    | .error e =>
      unless e == .limitExceeded .audioClip want.size tight.audioClip do
        throw s!"above the limit the encoder said '{e}'"
    match Audio.Wav.encode limits p with
    | .error e =>
      unless want.size > limits.audioClip do throw s!"not encoded: '{e}'"
      return { stats with unencodable := stats.unencodable + 1 }
    | .ok file =>
      if want.size > limits.audioClip then throw "encoded above the limit"
      unless file == want do throw "the encoder wrote another file than the canonical one"
      match Audio.Wav.decode limits file with
      | .error e => throw s!"the encoded file is refused: '{e}'"
      | .ok q =>
        unless q.spec == p.spec && q.bytes == p.bytes do throw "the encoded file is another clip"
      if file == b then return { stats with canonical := stats.canonical + 1 }
      return { stats with accepted := stats.accepted + 1 }
  | .malformed .., _ =>
    if chunks == 0 then return { stats with outer := stats.outer + 1 }
    return { stats with malformed := stats.malformed + 1 }
  | .unsupported, _ => return { stats with unsupported := stats.unsupported + 1 }
  | .tooLarge, _ => return { stats with tooLarge := stats.tooLarge + 1 }
  | _, _ => return { stats with rate := stats.rate + 1 }

/-! ## Reducing and running -/

private def shrinkBody (b : ByteArray) : List ByteArray :=
  (shrinkNat b.size).map (b.extract 0 ·)

private def Part.shrink (p : Part) : List Part :=
  (if p.says.isSome then [{ p with says := none }] else []) ++
    (if p.pad.isSome then [{ p with pad := none }] else []) ++
    (shrinkBody p.body).map ({ p with body := · })

/-- Simpler cases: without some chunks, some damage or some bytes. -/
def Case.shrink (c : Case) : List Case :=
  (if c.says.isSome then [{ c with says := none }] else []) ++
    (if c.cut.isSome then [{ c with cut := none }] else []) ++
    (if c.tail.isEmpty then [] else [{ c with tail := [] }]) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkList Part.shrink c.parts).map ({ c with parts := · })

private def hex (b : ByteArray) : String :=
  let digit (n : Nat) : Char := (Nat.toDigits 16 n).headD '0'
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

private def passes (c : Case) : Bool := (check c.bytes {}).toBool

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  let c := gen.sample (mix64 (seed.toUInt64 + index.toUInt64 * goldenGamma)).toNat
  match check c.bytes stats with
  | .ok stats => .ok stats
  | .error reason =>
    let (small, steps) := shrinkLoop Case.shrink passes shrinkFuel c 0
    let what := match check small.bytes {} with
      | .error e => e
      | .ok _ => reason
    .error s!"{what}\n  reduced in {steps} steps to {small.bytes.size} bytes: {hex small.bytes}\n "

end Tests.Fuzz.Wav
