import LeanGtk.Graphics.Checksum
import LeanGtk.Graphics.Deflate
import LeanGtk.Graphics.Png.Encode
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Checksum, DEFLATE and PNG encoder tests (task 1.8)

* Known answers: CRC-32 (`"123456789"` → `0xCBF43926`, the `IEND` chunk CRC `0xAE426082`),
  Adler-32 (`"Wikipedia"` → `0x11E60398`), and Python's `zlib.compress(b"hello", 0)`.
* The compiled checksums (`@[csimp]`: table CRC, division-free Adler) against the bitwise /
  RFC folds written out here, on random data.
* The fast fixed-Huffman encoder against safe-pdf's reference `Deflate.Ref.deflateFixed`,
  byte for byte, on random inputs of several byte distributions, around the window and
  block sizes.
* Stored blocks decoded by a tiny reference inflater written here (stored blocks only) for
  a round trip, through the zlib wrapper with the Adler-32 checked.
* PNG files walked chunk by chunk (signature, lengths, CRCs, `IHDR` fields, chunk order);
  with stored compression the image data is inflated here and compared with
  `Rgba.toStraight (s.get x y)` pixel by pixel; the file size equals the closed formula
  (no golden needed).
* A 1024 × 768 surface encodes within a generous time bound.

The independent decoder is `scripts/png-check.py` (Python `zlib`); the golden-image suite of
task 1.11 runs it.
-/

namespace Tests.Graphics.Png

open LeanGtk Tests.Kit

/-! ## Helpers -/

/-- `n` pseudo-random bytes from `seed`, over the first `k` byte values (`k = 0`: runs of a
random byte). -/
def bytesOf (n k seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := seed % 2147483648
  let mut run := 0
  let mut v : UInt8 := 0
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    if k = 0 then
      if run = 0 then
        v := ((x / 65536) % 256).toUInt8
        run := (x / 256) % 300 + 1
      run := run - 1
      b := b.push v
    else
      b := b.push ((x / 65536) % k).toUInt8
  return b

/-- Big-endian 32-bit number at `i` (total: `0` past the end). -/
def be32At (b : ByteArray) (i : Nat) : Nat :=
  (b[i]?.getD 0).toNat * 16777216 + (b[i + 1]?.getD 0).toNat * 65536 +
    (b[i + 2]?.getD 0).toNat * 256 + (b[i + 3]?.getD 0).toNat

/-- Little-endian 16-bit number at `i`. -/
def le16At (b : ByteArray) (i : Nat) : Nat :=
  (b[i]?.getD 0).toNat + (b[i + 1]?.getD 0).toNat * 256

/-- Bitwise CRC-32 written out (the specification, not the `@[csimp]` table). -/
def crcBitwise (b : ByteArray) : UInt32 :=
  ~~~ (b.data.toList.foldl Checksum.crcByte 0xFFFFFFFF)

/-- Adler-32 as the RFC fold written out. -/
def adlerFold (b : ByteArray) : Nat :=
  let st := b.data.toList.foldl Checksum.adlerStep (1, 0)
  st.2 * 65536 + st.1

/-! ## A reference inflater for stored blocks only -/

/-- Decode raw DEFLATE made of stored blocks from byte `pos`: `some (output, end)`, or
`none` on anything else (a non-stored block, a bad `NLEN`, truncation). At most `fuel`
blocks. -/
def inflateStored (b : ByteArray) : Nat → Nat → ByteArray → Option (ByteArray × Nat)
  | 0, _, _ => none
  | fuel + 1, pos, out =>
    match b[pos]? with
    | none => none
    | some hdr =>
      if hdr.toNat &&& 6 != 0 then none   -- BTYPE must be 00
      else
        let len := le16At b (pos + 1)
        let nlen := le16At b (pos + 3)
        if len + nlen != 65535 || pos + 5 + len > b.size then none
        else
          let out := out ++ b.extract (pos + 5) (pos + 5 + len)
          if hdr.toNat &&& 1 == 1 then some (out, pos + 5 + len)
          else inflateStored b fuel (pos + 5 + len) out

/-- Decode a zlib stream with stored blocks: header `78 01`, blocks, Adler-32 checked, nothing
after it. -/
def zlibInflateStored (z : ByteArray) : Option ByteArray :=
  if z[0]? != some 0x78 || z[1]? != some 0x01 then none
  else
    match inflateStored z (z.size + 1) 2 ByteArray.empty with
    | none => none
    | some (out, e) =>
      if e + 4 == z.size && be32At z e == adlerFold out then some out else none

/-! ## A PNG chunk walker -/

/-- One chunk: type (as text), data. -/
structure Chunk where
  /-- The four type characters. -/
  type : String
  /-- The data. -/
  data : ByteArray

/-- Walk the chunks from byte `pos`, checking each length and CRC; stops after `IEND`, which
must be the last bytes. `none` on any error. -/
def walk (b : ByteArray) : Nat → Nat → Array Chunk → Option (Array Chunk)
  | 0, _, _ => none
  | fuel + 1, pos, acc =>
    if pos + 12 > b.size then none
    else
      let len := be32At b pos
      if pos + 12 + len > b.size then none
      else
        let typeBytes := b.extract (pos + 4) (pos + 8)
        let data := b.extract (pos + 8) (pos + 8 + len)
        let crc := be32At b (pos + 8 + len)
        if crc != (crcBitwise (typeBytes ++ data)).toNat then none
        else
          let type := String.fromUTF8? typeBytes |>.getD "????"
          let acc := acc.push ⟨type, data⟩
          if type == "IEND" then
            if pos + 12 + len == b.size then some acc else none
          else walk b fuel (pos + 12 + len) acc

/-- What the walker learns from a PNG: width, height, the concatenated `IDAT` data. Checks the
signature, `IHDR` first with RGBA8 / non-interlaced fields, consecutive `IDAT`s, `IEND` last
and empty, and no other chunks. -/
def parsePng (b : ByteArray) : Option (Nat × Nat × ByteArray) := do
  if (b.extract 0 8).data != #[137, 80, 78, 71, 13, 10, 26, 10] then none
  let cs ← walk b (b.size + 1) 8 #[]
  let ihdr ← cs[0]?
  if ihdr.type != "IHDR" || ihdr.data.size != 13 then none
  let w := be32At ihdr.data 0
  let h := be32At ihdr.data 4
  if (ihdr.data.extract 8 13).data != #[8, 6, 0, 0, 0] || w == 0 || h == 0 then none
  let last ← cs.back?
  if last.type != "IEND" || last.data.size != 0 || cs.size < 3 then none
  let mid := cs.extract 1 (cs.size - 1)
  if !mid.all (·.type == "IDAT") then none
  return (w, h, mid.foldl (fun z c => z ++ c.data) ByteArray.empty)

/-! ## Surfaces -/

/-- A premultiplied colour from a seed: opaque, transparent or translucent. -/
def colourOf (n : Nat) : Rgba :=
  let a := match n % 4 with
    | 0 => 255
    | 1 => 0
    | _ => (n / 4) % 256
  match Rgba.mk? (UInt8.ofNat ((n / 7) % (a + 1))) (UInt8.ofNat ((n / 131) % (a + 1)))
      (UInt8.ofNat ((n / 2311) % (a + 1))) (UInt8.ofNat a) with
  | some c => c
  | none => Rgba.transparent

/-- A `w × h` surface whose pixel `(x, y)` is `colourOf (seed + x·37 + y·101)`. -/
def surfaceOf (w h seed : Nat) : Surface :=
  let s : Surface := match Surface.new Limits.default w h with
    | .ok s => s
    | .error _ => ⟨0, 0, ByteArray.empty, rfl⟩
  (List.range h).foldl (fun s (y : Nat) => (List.range w).foldl (fun s (x : Nat) =>
    s.set x y (colourOf (seed + x * 37 + y * 101))) s) s

/-- The straight RGBA bytes the PNG must hold: `Rgba.toStraight (s.get x y)`, row-major. -/
def expectedPixels (s : Surface) : ByteArray :=
  (List.range s.h).foldl (fun b (y : Nat) => (List.range s.w).foldl (fun b (x : Nat) =>
    let c := Rgba.toStraight (s.get x y)
    ((b.push c.r).push c.g |>.push c.b).push c.a) b) ByteArray.empty

/-- Drop the filter byte of every scanline (which must be `0`). -/
def unfilterNone (w h : Nat) (raw : ByteArray) : Option ByteArray :=
  if raw.size != h * (1 + 4 * w) then none
  else (List.range h).foldlM (fun b y =>
    if raw[y * (1 + 4 * w)]? != some 0 then none
    else some (b ++ raw.extract (y * (1 + 4 * w) + 1) ((y + 1) * (1 + 4 * w)))) ByteArray.empty

/-! ## Checks -/

/-- Known answers. -/
def knownAnswers : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "CRC-32 of \"123456789\" is 0xCBF43926"
    ((Checksum.crc32 "123456789".toUTF8).toNat == 0xCBF43926))
  fails := fails + (← expect "CRC-32 of the empty string is 0"
    ((Checksum.crc32 ByteArray.empty).toNat == 0))
  fails := fails + (← expect "CRC-32 of \"IEND\" is 0xAE426082"
    ((Checksum.crc32 "IEND".toUTF8).toNat == 0xAE426082))
  fails := fails + (← expect "Adler-32 of \"Wikipedia\" is 0x11E60398"
    (Checksum.adler32 "Wikipedia".toUTF8 == 0x11E60398))
  fails := fails + (← expect "Adler-32 of the empty string is 1"
    (Checksum.adler32 ByteArray.empty == 1))
  fails := fails + (← expect "zlibStored \"hello\" = Python zlib.compress(b\"hello\", 0)"
    ((Deflate.zlibStored "hello".toUTF8).data ==
      #[0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff, 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x06, 0x2c,
        0x02, 0x15]))
  fails := fails + (← expect "an empty input is one empty final stored block"
    ((Deflate.deflateStored ByteArray.empty).data == #[1, 0, 0, 0xff, 0xff]))
  fails := fails + (← expect "a fixed block of nothing is 03 00"
    ((Deflate.deflateFixed ByteArray.empty).data == #[3, 0]))
  fails := fails + (← expect "64 KiB of zeros compress below 1000 bytes"
    ((Deflate.deflateFixed (bytesOf 65536 1 0)).size < 1000))
  -- Exhaustive small cases of the base lookups against the reference.
  fails := fails + (← expect "length symbols agree with Ref.findBase for 3 … 257"
    ((List.range' 3 255).all fun l =>
      Deflate.scanDown Deflate.lenBase l 27 == Deflate.Ref.findBase Deflate.lenBase 28 l))
  fails := fails + (← expect "distance symbols agree with Ref.findBase for 1 … 32768"
    ((List.range' 1 32768).all fun d =>
      Deflate.scanDown Deflate.distBase d 29 == Deflate.Ref.findBase Deflate.distBase 30 d))
  let s := surfaceOf 3 2 7
  fails := fails + (← expect "encode rejects a 0-wide surface"
    (match Png.encode (surfaceOf 0 4 0) with | .error _ => true | .ok _ => false))
  fails := fails + (← expect "encode rejects a 0-high surface"
    (match Png.encode (surfaceOf 4 0 0) with | .error _ => true | .ok _ => false))
  fails := fails + (← expect "encoding is deterministic"
    (match Png.encode s, Png.encode s with
     | .ok a, .ok b => a.data == b.data
     | _, _ => false))
  return fails

/-- Random inputs: `(size, (distribution, seed))`. -/
def genInput : Gen (Nat × Nat × Nat) := do
  let n ← Gen.frequency (Gen.nat 300) [(3, Gen.nat 300), (2, Gen.nat 5000),
    (1, Gen.natRange 32700 33000), (1, Gen.natRange 65530 65540), (1, Gen.nat 140000)]
  let k ← Gen.oneOf (Gen.pure 256) [Gen.pure 0, Gen.pure 1, Gen.pure 2, Gen.pure 7, Gen.pure 64]
  let seed ← Gen.nat 1000000
  return (n, k, seed)

/-- The compiled checksums equal the folds. -/
def checksumsOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf i.1 i.2.1 i.2.2
  Checksum.crc32 b == crcBitwise b && Checksum.adler32 b == adlerFold b

/-- The fast fixed encoder equals the reference, with and without LZ77. -/
def fixedOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf (i.1 % 75000) i.2.1 i.2.2
  (Deflate.deflateFixed b).data == (Deflate.Ref.deflateFixed b).data &&
    (Deflate.deflateFixed b false).data == (Deflate.Ref.deflateFixed b false).data

/-- Stored zlib round trip through the reference inflater, and the exact size. -/
def storedOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf i.1 i.2.1 i.2.2
  let z := Deflate.zlibStored b
  let blocks := if b.size = 0 then 1 else (b.size + 65534) / 65535
  (match zlibInflateStored z with
   | some out => out.data == b.data
   | none => false) && z.size == b.size + 5 * blocks + 6

/-- Random surfaces: `(w, (h, seed))`, sides 1 … 12. -/
def genSurface : Gen (Nat × Nat × Nat) := do
  let w ← Gen.natRange 1 12
  let h ← Gen.natRange 1 12
  let seed ← Gen.nat 1000000
  return (w, h, seed)

/-- A stored-compression PNG walks, decodes to `toStraight ∘ get`, and has the formula's
size; a fixed-compression PNG walks with the same header. -/
def pngOk (i : Nat × Nat × Nat) : Bool :=
  let s := surfaceOf i.1 i.2.1 i.2.2
  let n := s.h * (1 + 4 * s.w)
  let z := n + 5 * (if n = 0 then 1 else (n + 65534) / 65535) + 6
  match Png.encode s .stored, Png.encode s .fixed with
  | .ok p, .ok q =>
    (match parsePng p, parsePng q with
     | some (w, h, zs), some (w', h', _) =>
       w == s.w && h == s.h && w' == s.w && h' == s.h &&
         (match zlibInflateStored zs >>= unfilterNone w h with
          | some px => px.data == (expectedPixels s).data
          | none => false)
     | _, _ => false) &&
      p.size == 8 + 25 + (z + 12) + 12
  | _, _ => false

/-- A large image: 1024 × 768, opaque gradient with a translucent band; fixed compression. In
the compiled test binary this takes well under a second. -/
def largeImage : IO Nat := do
  let start ← IO.monoMsNow
  let r ← IO.lazyPure fun _ =>
    let s := match Surface.new Limits.default 1024 768 with
      | .ok s => s
      | .error _ => ⟨0, 0, ByteArray.empty, rfl⟩
    let s := (List.range 768).foldl (fun s (y : Nat) =>
      s.fillRect ⟨0, y, 1024, y + 1⟩ (Rgba.ofRgb (UInt8.ofNat y) 40 200)) s
    let s := s.fillRect ⟨100, 100, 900, 300⟩ (colourOf 6)
    Png.encode s
  let ms := (← IO.monoMsNow) - start
  match r with
  | .ok p =>
    let ok := match parsePng p with
      | some (w, h, _) => w == 1024 && h == 768
      | none => false
    expect s!"1024 × 768 PNG ({p.size} bytes, {ms} ms)" (ok && ms < 10000)
  | .error e => expect s!"1024 × 768 PNG: {e}" false

/-- The PNG suite. -/
def suite : Suite where
  name := "Graphics.Png"
  run := do
    let mut fails := 0
    fails := fails + (← knownAnswers)
    fails := fails + (← checkWith "CRC-32 table / Adler-32 loop = their folds" genInput
      (fun _ => []) checksumsOk (trials := 60))
    fails := fails + (← checkWith "fast fixed-Huffman encoder = safe-pdf reference" genInput
      (fun _ => []) fixedOk (trials := 40))
    fails := fails + (← checkWith "stored zlib round trip and exact size" genInput
      (fun _ => []) storedOk (trials := 60))
    fails := fails + (← checkWith "PNG chunks, pixels (toStraight ∘ get) and exact size"
      genSurface (fun _ => []) pngOk (trials := 100))
    fails := fails + (← largeImage)
    return fails

end Tests.Graphics.Png
