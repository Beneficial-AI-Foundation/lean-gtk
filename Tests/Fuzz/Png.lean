import LeanGtk.Graphics.Png.RoundTrip
import Tests.Fuzz.Common

/-!
# PNG files, damaged by somebody who knows the format (Plan.md §3.4, §4.1 S-7, §9)

`lake exe fuzz png [cases [seed [start]]]`. A case is a small picture described in chunks
(`Case`). The generator draws scanlines for every colour type, bit depth and interlace method,
compresses them with its own DEFLATE writer (stored, fixed and dynamic blocks, with random
complete Huffman codes and random back-references), splits the stream over several `IDAT`
chunks and mixes in other chunks. Then it spoils up to three things: sizes, checksums, the order
and number of chunks, header fields, palettes and transparency, filter types, single bytes
of the compressed stream under a correct CRC, the length of the scanlines, files cut short or
continued, and sides at and above the limits. Some cases are plain random bytes.

**What the checker adds to the theorems.** The library proves bounds and the stored round trip.
Fixed and dynamic Huffman decoding, filters, Adam7 and colour conversion are proved total and
bounded, not correct. Here every file is also read by `judge`, a second decoder on plain offsets
and `Nat`s that shares no code with the library (Huffman codes as a list of pairs, Adam7 from
the 8 × 8 matrix of the standard, checksums bit by bit). For every case:

* the file is accepted exactly when `judge` accepts it, with the same size and the same pixels;
* a refusal has the expected kind (malformed, unsupported, over which limit), an error in the
  container lies in the chunk that is wrong, and every offset lies in the input;
* an accepted picture survives both encoders, and `judge` reads what they wrote;
* an accepted file cut short is refused.
-/

namespace Tests.Fuzz.Png
open LeanGtk Tests.Kit Tests.Fuzz.Common

/-- Low limits, so that the generated headers reach them. The two sides differ: the decoder has
to check both. -/
def limits : Limits := { Limits.default with imageSide := 40, side := 36 }

/-! ## A second reading: checksums -/

/-- CRC-32 of PNG annex D, one bit at a time. -/
def crc (b : ByteArray) : Nat :=
  let step (c : UInt32) : UInt32 := if c % 2 == 1 then (c / 2) ^^^ 0xedb88320 else c / 2
  let c := b.foldl (fun c x => (List.range 8).foldl (fun c _ => step c) (c ^^^ x.toUInt32))
    0xffffffff
  (c ^^^ 0xffffffff).toNat

/-- Adler-32 of RFC 1950. -/
def adler (b : ByteArray) : Nat :=
  let (s, t) := b.foldl (fun (s, t) x => ((s + x.toNat) % 65521, (t + s + x.toNat) % 65521)) (1, 0)
  t * 65536 + s

/-! ## A second reading: DEFLATE -/

private abbrev Read := Except Refusal

/-- `n` bits from bit `p` on, the first one lowest. -/
private def bits (b : ByteArray) (p n : Nat) : Read Nat :=
  if p + n > 8 * b.size then .error .bad
  else .ok ((List.range n).foldl (fun acc k =>
    acc + (byte b ((p + k) / 8) / 2 ^ ((p + k) % 8) % 2) * 2 ^ k) 0)

/-- The canonical code of RFC 1951 §3.2.2 as (length, code, symbol). -/
private def canonical (lengths : List Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  let mut code := 0
  for n in [1:16] do
    code := 2 * code
    for (l, symbol) in lengths.zipIdx do
      if l == n then
        out := (n, code, symbol) :: out
        code := code + 1
  return out.reverse

/-- A set of lengths that zlib accepts: a complete code, or at most one one-bit code. -/
private def usable (strict : Bool) (lengths : List Nat) : Bool :=
  let used := lengths.filter (0 < ·)
  let space := used.foldl (fun n l => n + 2 ^ (15 - l)) 0
  space == 32768 || (!strict && (used.isEmpty || used == [1]))

/-- One symbol, and the position after it. -/
private def symbol (b : ByteArray) (code : List (Nat × Nat × Nat)) (p : Nat) :
    Read (Nat × Nat) := do
  let mut acc := 0
  for n in [1:16] do
    acc := 2 * acc + (← bits b (p + n - 1) 1)
    if let some (_, _, s) := code.find? fun (l, c, _) => l == n && c == acc then return (s, p + n)
  throw .bad

private def lengthExtra : List Nat :=
  List.replicate 8 0 ++ [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

private def distanceExtra : List Nat := (List.range 30).map fun i => i / 2 - 1

/-- (first value, extra bits) of each symbol: every symbol goes on where the last one ends. -/
private def ranges (first : Nat) (extra : List Nat) : List (Nat × Nat) :=
  (extra.foldl (fun (rev, at_) e => ((at_, e) :: rev, at_ + 2 ^ e)) ([], first)).1.reverse

/-- Lengths 3 to 258. The last symbol means 258, which the one before could also reach. -/
private def lengthRanges : List (Nat × Nat) := (ranges 3 lengthExtra).take 28 ++ [(258, 0)]

private def distanceRanges : List (Nat × Nat) := ranges 1 distanceExtra

private def fixedLengths : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

private def fixedCodes : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  (canonical fixedLengths, canonical (List.replicate 32 5))

private def lengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

private def tooLong : Refusal := .limit .imageSide

/-- The two codes of a dynamic block, and the position after them. -/
private def dynamicCodes (b : ByteArray) (p : Nat) :
    Read (List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × Nat) := do
  let literals := 257 + (← bits b p 5)
  let distances := 1 + (← bits b (p + 5) 5)
  let given := 4 + (← bits b (p + 10) 4)
  if literals > 286 || distances > 30 then throw .bad
  let mut lengths := Array.replicate 19 0
  for (s, i) in (lengthOrder.take given).zipIdx do
    lengths := lengths.set! s (← bits b (p + 14 + 3 * i) 3)
  unless usable true lengths.toList do throw .bad
  let code := canonical lengths.toList
  let mut q := p + 14 + 3 * given
  let mut all : Array Nat := #[]
  for _ in [:literals + distances] do
    if all.size ≥ literals + distances then break
    let (s, next) ← symbol b code q
    if s < 16 then
      all := all.push s
      q := next
    else
      let width := if s == 16 then 2 else if s == 17 then 3 else 7
      let times := (if s == 18 then 11 else 3) + (← bits b next width)
      if s == 16 && all.isEmpty then throw .bad
      all := all ++ Array.replicate times (if s == 16 then all.back?.getD 0 else 0)
      if all.size > literals + distances then throw .bad
      q := next + width
  let first := all.toList.take literals
  let second := all.toList.drop literals
  if first.getD 256 0 == 0 || !usable false first || !usable false second then throw .bad
  return (canonical first, canonical second, q)

/-- Everything after the zlib header, for an output of at most `limit` bytes. -/
private def inflate (b : ByteArray) (limit : Nat) : Read (ByteArray × Nat) := do
  let mut p := 16
  let mut out := ByteArray.empty
  for _ in [:8 * b.size + 1] do
    let final ← bits b p 1
    let kind ← bits b (p + 1) 2
    p := p + 3
    if kind == 0 then
      let i := (p + 7) / 8
      if i + 4 > b.size then throw .bad
      let n := number false b i 2
      if n + number false b (i + 2) 2 != 65535 || i + 4 + n > b.size then throw .bad
      if out.size + n > limit then throw tooLong
      out := out ++ b.extract (i + 4) (i + 4 + n)
      p := 8 * (i + 4 + n)
    else
      let (literal, distance, q) ← match kind with
        | 1 => pure (fixedCodes.1, fixedCodes.2, p)
        | 2 => dynamicCodes b p
        | _ => throw .bad
      p := q
      for _ in [:limit + 1] do
        let (s, q) ← symbol b literal p
        p := q
        if s == 256 then break
        if s < 256 then
          if out.size + 1 > limit then throw tooLong
          out := out.push (UInt8.ofNat s)
        else
          let some (first, extra) := lengthRanges[s - 257]? | throw .bad
          let n := first + (← bits b p extra)
          let (s, q) ← symbol b distance (p + extra)
          let some (first, extra) := distanceRanges[s]? | throw .bad
          let d := first + (← bits b q extra)
          p := q + extra
          if d > out.size then throw .bad
          if out.size + n > limit then throw tooLong
          for _ in [:n] do out := out.push (UInt8.ofNat (byte out (out.size - d)))
    if final == 1 then return (out, p)
  throw .bad

/-- A zlib stream. What follows the checksum is ignored. -/
private def unzip (b : ByteArray) (limit : Nat) : Read ByteArray := do
  if b.size < 2 then throw .bad
  let first := byte b 0
  let second := byte b 1
  if first % 16 != 8 || first / 16 > 7 || (256 * first + second) % 31 != 0 then throw .bad
  if second / 32 % 2 == 1 then throw .unsupported
  let (out, p) ← inflate b limit
  let i := (p + 7) / 8
  if i + 4 > b.size || number true b i 4 != adler out then throw .bad
  return out

/-! ## A second reading: pictures -/

/-- The header and the chunks that matter. -/
private structure Picture where
  w : Nat
  h : Nat
  depth : Nat
  colour : Nat
  adam7 : Bool
  palette : ByteArray := {}
  clear : ByteArray := {}
  data : ByteArray := {}

/-- Which of the seven passes a pixel belongs to (PNG §8.2). -/
private def matrix : List (List Nat) :=
  [[1, 6, 4, 6, 2, 6, 4, 6], [7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 5, 6, 5, 6, 5, 6],
   [7, 7, 7, 7, 7, 7, 7, 7], [3, 6, 4, 6, 3, 6, 4, 6], [7, 7, 7, 7, 7, 7, 7, 7],
   [5, 6, 5, 6, 5, 6, 5, 6], [7, 7, 7, 7, 7, 7, 7, 7]]

/-- The scanlines in file order: pass, row and columns. -/
private def lines (w h : Nat) (adam7 : Bool) : List (Nat × Nat × List Nat) :=
  let all := List.range w
  if !adam7 then (List.range h).map fun y => (0, y, all)
  else (List.range 7).flatMap fun pass => (List.range h).filterMap fun y =>
    let xs := all.filter fun x => (matrix.getD (y % 8) []).getD (x % 8) 0 == pass + 1
    if xs.isEmpty then none else some (pass, y, xs)

private def samples (colour : Nat) : Nat :=
  match colour with
  | 2 => 3
  | 4 => 2
  | 6 => 4
  | _ => 1

private def lineBytes (colour depth n : Nat) : Nat := (n * samples colour * depth + 7) / 8

private def predict (kind a b c : Nat) : Nat :=
  match kind with
  | 1 => a
  | 2 => b
  | 3 => (a + b) / 2
  | 4 =>
    let p : Int := (a : Int) + b - c
    let far (x : Nat) := (p - x).natAbs
    if far a ≤ far b && far a ≤ far c then a else if far b ≤ far c then b else c
  | _ => 0

/-- The straight colour of a pixel from its samples, with alpha. -/
private def colourOf (p : Picture) (v : List Nat) : Read (List Nat) := do
  let top := 2 ^ p.depth - 1
  let scale (x : Nat) := (2 * x * 255 + top) / (2 * top)
  let key := (List.range (p.clear.size / 2)).map fun i => number true p.clear (2 * i) 2 % (top + 1)
  let alpha := if !key.isEmpty && key == v then 0 else 255
  match p.colour, v with
  | 0, [x] => return [scale x, scale x, scale x, alpha]
  | 2, [r, g, b] => return [scale r, scale g, scale b, alpha]
  | 3, [i] =>
    if 3 * i + 3 > p.palette.size then throw .bad
    return (List.range 3).map (fun k => byte p.palette (3 * i + k)) ++
      [if i < p.clear.size then byte p.clear i else 255]
  | 4, [x, a] => return [scale x, scale x, scale x, scale a]
  | _, v => return v.map scale

/-- Undoes the filters and paints the pixels, premultiplied. -/
private def paint (p : Picture) (raw : ByteArray) : Read ByteArray := do
  let mut out := fill (4 * p.w * p.h) 0
  let mut at_ := 0
  let mut above := ByteArray.empty
  let mut last := 0
  let back := max 1 (samples p.colour * p.depth / 8)
  for (pass, y, xs) in lines p.w p.h p.adam7 do
    if pass != last then above := {}
    last := pass
    let n := lineBytes p.colour p.depth xs.length
    let kind := byte raw at_
    if kind > 4 then throw Refusal.bad
    let mut line := ByteArray.empty
    for i in [:n] do
      let left (b : ByteArray) := if i < back then 0 else byte b (i - back)
      let x := byte raw (at_ + 1 + i) + predict kind (left line) (byte above i) (left above)
      line := line.push (UInt8.ofNat x)
    for (x, i) in xs.zipIdx do
      let v := (List.range (samples p.colour)).map fun k =>
        let j := i * samples p.colour + k
        if p.depth ≥ 8 then number true line (j * p.depth / 8) (p.depth / 8)
        else byte line (j * p.depth / 8) / 2 ^ (8 - p.depth - j * p.depth % 8) % 2 ^ p.depth
      let c ← colourOf p v
      let a := c.getD 3 0
      for k in [:4] do
        let x' := c.getD k 0
        out := out.set! (4 * (y * p.w + x) + k)
          (UInt8.ofNat (if k == 3 then a else (x' * a + 127) / 255))
    above := line
    at_ := at_ + 1 + n
  return out

/-- What a file should give. -/
inductive Verdict where
  /-- A picture with these premultiplied pixels. -/
  | picture (w h : Nat) (pixels : ByteArray)
  /-- Refused in the container, for a malformed file at an offset between these two. -/
  | container (why : Refusal) (low high : Nat)
  /-- Refused in the compressed data or in the scanlines. -/
  | content (why : Refusal)

private def isName (b : ByteArray) (p : Nat) : Bool :=
  let upper (c : Nat) := 65 ≤ c && c ≤ 90
  (List.range 4).all (fun k => upper (byte b (p + k)) || upper (byte b (p + k) - 32)) &&
    upper (byte b (p + 2))

private def depths (colour : Nat) : List Nat :=
  match colour with
  | 0 => [1, 2, 4, 8, 16]
  | 3 => [1, 2, 4, 8]
  | 2 | 4 | 6 => [8, 16]
  | _ => []

/-- The chunk at `p`: its name and the size of its body. -/
private def chunkAt (b : ByteArray) (p : Nat) : Option (String × Nat) := do
  let n := number true b p 4
  guard (p + 12 ≤ b.size && n < 2 ^ 31 && p + 12 + n ≤ b.size && isName b (p + 4))
  guard (crc (b.extract (p + 4) (p + 8 + n)) == number true b (p + 8 + n) 4)
  return (String.ofList ((List.range 4).map fun k => Char.ofNat (byte b (p + 4 + k))), n)

private def container (b : ByteArray) : Except Verdict Picture := do
  let whole := Verdict.container .bad 0 b.size
  if (List.range 8).any fun i => i ≥ b.size || byte b i != [137, 80, 78, 71, 13, 10, 26, 10].getD i 0 then
    throw whole
  let some ("IHDR", 13) := chunkAt b 8 | throw whole
  let w := number true b 16 4
  let h := number true b 20 4
  if w == 0 || h == 0 || w ≥ 2 ^ 31 || h ≥ 2 ^ 31 then throw whole
  if w > limits.imageSide || h > limits.imageSide then throw (.container (.limit .imageSide) 0 0)
  let depth := byte b 24
  let colour := byte b 25
  if !(depths colour).contains depth || byte b 26 != 0 || byte b 27 != 0 || byte b 28 > 1 then
    throw whole
  let mut s : Picture := { w, h, depth, colour, adam7 := byte b 28 == 1 }
  let mut p := 33
  -- The names of the chunks so far, the latest one first.
  let mut seen : List String := []
  for _ in [:b.size] do
    let some (name, n) := chunkAt b p | throw (.container .bad p b.size)
    let bad := Verdict.container .bad p (p + 12 + n)
    let body := b.extract (p + 8) (p + 8 + n)
    p := p + 12 + n
    match name with
    | "IHDR" => throw bad
    | "PLTE" =>
      if ["PLTE", "tRNS", "IDAT"].any seen.contains then throw bad
      if n == 0 || n % 3 != 0 || n > 768 || colour == 0 || colour == 4 then throw bad
      if colour == 3 && n / 3 > 2 ^ depth then throw bad
      s := { s with palette := body }
    | "tRNS" =>
      if ["tRNS", "IDAT"].any seen.contains then throw bad
      let fits := match colour with
        | 0 => n == 2
        | 2 => n == 6
        | 3 => seen.contains "PLTE" && n ≤ s.palette.size / 3
        | _ => false
      if !fits then throw bad
      s := { s with clear := body }
    | "IDAT" =>
      if seen.contains "IDAT" && seen.head? != some "IDAT" then throw bad
      if colour == 3 && !seen.contains "PLTE" then throw bad
      s := { s with data := s.data ++ body }
    | "IEND" =>
      if !seen.contains "IDAT" || n != 0 then throw bad
      if p != b.size then throw (.container .bad p b.size)
      return s
    | _ => if (name.toList.headD 'a').isUpper then throw (.container .unsupported 0 0)
    seen := name :: seen
  throw whole

/-- What the file should give. -/
def judge (b : ByteArray) : Verdict :=
  match container b with
  | .error v => v
  | .ok p =>
    if p.w > limits.side || p.h > limits.side then .container (.limit .side) 0 0
    else
      let size := (lines p.w p.h p.adam7).foldl (fun n (_, _, xs) =>
        n + 1 + lineBytes p.colour p.depth xs.length) 0
      let pixels := do
        let raw ← unzip p.data size
        if raw.size != size then throw Refusal.bad
        paint p raw
      match pixels with
      | .ok pixels => .picture p.w p.h pixels
      | .error why => .content why

/-! ## Building files -/

/-- One chunk of a file. -/
structure Chunk where
  /-- Its name; four characters. -/
  name : String
  /-- Its body. -/
  body : ByteArray := {}
  /-- What its size field says, if not the size of the body. -/
  says : Option Nat := none
  /-- Added to its checksum. -/
  off : Nat := 0

/-- A file in chunks. -/
structure Case where
  /-- The chunks after the signature. -/
  chunks : List Chunk
  /-- Plain bytes in place of the signature and the chunks. -/
  plain : Option ByteArray := none
  /-- Bytes after the last chunk. -/
  tail : ByteArray := {}
  /-- Only so many bytes of the file are there. -/
  cut : Option Nat := none
  /-- Bytes replaced at the end, by position (modulo the size) and value. -/
  edits : List (Nat × Nat) := []

private def Chunk.bytes (c : Chunk) : ByteArray :=
  let named := c.name.toUTF8 ++ c.body
  put true 4 (c.says.getD c.body.size) ++ named ++ put true 4 (crc named + c.off)

/-- The bytes of the file. -/
def Case.bytes (c : Case) : ByteArray :=
  let whole := c.plain.getD (c.chunks.foldl (fun b k => b ++ k.bytes)
    (bytesOf [137, 80, 78, 71, 13, 10, 26, 10])) ++ c.tail
  edit (match c.cut with
    | some n => whole.extract 0 n
    | none => whole) c.edits

/-! ## Compressing -/

private structure Bits where
  out : ByteArray := {}
  acc : Nat := 0
  used : Nat := 0

private def Bits.add (w : Bits) (x n : Nat) : Bits := Id.run do
  let mut w := w
  for k in [:n] do
    let acc := w.acc + x / 2 ^ k % 2 * 2 ^ w.used
    w := if w.used == 7 then { out := w.out.push (UInt8.ofNat acc) }
      else { w with acc, used := w.used + 1 }
  return w

private def Bits.pad (w : Bits) : Bits := if w.used == 0 then w else w.add 0 (8 - w.used)

/-- A Huffman code goes out with its highest bit first. -/
private def Bits.code (w : Bits) (code : List (Nat × Nat × Nat)) (s : Nat) : Bits :=
  match code.find? (·.2.2 == s) with
  | none => w
  | some (n, c, _) => (List.range n).foldl (fun w k => w.add (c / 2 ^ (n - 1 - k)) 1) w

private inductive Token where
  | literal (x : Nat)
  | copy (length distance : Nat)

/-- Splits bytes `start` to `stop` into literals and back-references to anything before. -/
private def tokens (raw : ByteArray) (start stop : Nat) : Gen (List Token) := do
  let mut out := #[]
  let mut i := start
  for _ in [start:stop] do
    if i ≥ stop then break
    let mut best := (0, 0)
    if i > 0 then
      for _ in [:3] do
        let d ← Gen.oneOf (Gen.natRange 1 (min i 4)) [Gen.natRange 1 i]
        let mut n := 0
        for k in [:min 258 (stop - i)] do
          if raw[i + k]? != raw[i + k - d]? then break
          n := n + 1
        if n > best.1 then best := (n, d)
    if best.1 ≥ 3 then
      let n ← Gen.oneOf (pure best.1) [Gen.natRange 3 best.1]
      out := out.push (Token.copy n best.2)
      i := i + n
    else
      out := out.push (Token.literal (byte raw i))
      i := i + 1
  return out.toList

/-- The symbol of a value, its extra bits and their number. -/
private def symbolOf (table : List (Nat × Nat)) (x : Nat) : Nat × Nat × Nat :=
  let i := (table.takeWhile (·.1 ≤ x)).length - 1
  let (first, extra) := table.getD i (0, 0)
  (i, x - first, extra)

private def Bits.tokens (w : Bits) (literal distance : List (Nat × Nat × Nat))
    (ts : List Token) : Bits :=
  let w := ts.foldl (fun w t => match t with
    | .literal x => w.code literal x
    | .copy n d =>
      let (s, x, extra) := symbolOf lengthRanges n
      let w := (w.code literal (257 + s)).add x extra
      let (s, x, extra) := symbolOf distanceRanges d
      (w.code distance s).add x extra) w
  w.code literal 256

/-- Lengths of a random complete code for these symbols, none above `most`. -/
private def randomLengths (count most : Nat) (symbols : List Nat) : Gen (List Nat) := do
  let rec split : Nat → Nat → List Nat → Gen (List (Nat × Nat))
    | 0, depth, xs => return xs.map (·, depth)
    | room + 1, depth, xs => do
      if xs.length ≤ 1 then return xs.map (·, depth)
      let n := xs.length
      let low := max 1 (n - 2 ^ room)
      let high := min (n - 1) (2 ^ room)
      let k ← Gen.oneOf (pure (max low (min high (n / 2)))) [Gen.natRange low high]
      return (← split room (depth + 1) (xs.take k)) ++ (← split room (depth + 1) (xs.drop k))
  -- One symbol alone still needs a bit.
  let symbols ← match symbols with
    | [s] =>
      if ← Gen.bool then return (List.range count).map fun i => if i == s then 1 else 0
      pure [s, (s + 1) % count]
    | xs => pure xs
  let turn ← Gen.nat symbols.length
  let given ← split most 0 (symbols.drop turn ++ symbols.take turn)
  return (List.range count).map fun i => (given.lookup i).getD 0

/-- Code lengths in the run-length form of a dynamic header: symbol, extra bits, their number. -/
private def runs (lengths : List Nat) : Gen (List (Nat × Nat × Nat)) := do
  let xs := lengths.toArray
  let mut out := #[]
  let mut i := 0
  for _ in [:xs.size] do
    if i ≥ xs.size then break
    let x := xs[i]?.getD 0
    let run := ((xs.toList.drop i).takeWhile (· == x)).length
    let again := if i > 0 && xs[i - 1]? == some x then run else 0
    if x == 0 && run ≥ 11 then
      let n := min run 138
      out := out.push (18, n - 11, 7)
      i := i + n
    else if x == 0 && run ≥ 3 then
      let n ← Gen.natRange 3 (min run 10)
      out := out.push (17, n - 3, 3)
      i := i + n
    else if again ≥ 3 && (← Gen.nat 3) != 0 then
      let n ← Gen.natRange 3 (min again 6)
      out := out.push (16, n - 3, 2)
      i := i + n
    else
      out := out.push (x, 0, 0)
      i := i + 1
  return out.toList

private def Bits.dynamic (w : Bits) (ts : List Token) : Gen Bits := do
  let literals := 256 :: ts.map fun
    | .literal x => x
    | .copy n _ => 257 + (symbolOf lengthRanges n).1
  let distances := ts.filterMap fun
    | .literal _ => none
    | .copy _ d => some (symbolOf distanceRanges d).1
  let first ← randomLengths (max 257 (literals.foldl max 0 + 1)) 15 literals.eraseDups
  let second ← if distances.isEmpty then pure [← Gen.nat 1] else
    randomLengths (max 2 (distances.foldl max 0 + 1)) 15 distances.eraseDups
  let header ← runs (first ++ second)
  let mut used := (header.map (·.1)).eraseDups
  if used.length == 1 then used := [used.headD 0, if used == [0] then 1 else 0]
  let lengths ← randomLengths 19 7 used
  let code := canonical lengths
  let ordered := lengthOrder.map (lengths.getD · 0)
  let given := max 4 (19 - (ordered.reverse.takeWhile (· == 0)).length)
  let w := ((w.add (first.length - 257) 5).add (second.length - 1) 5).add (given - 4) 4
  let w := (ordered.take given).foldl (fun w n => w.add n 3) w
  let w := header.foldl (fun w (s, x, n) => (w.code code s).add x n) w
  return w.tokens (canonical first) (canonical second) ts

/-- A zlib stream for these bytes, in blocks of all kinds. -/
private def compress (raw : ByteArray) : Gen ByteArray := do
  let mut w : Bits := { out := ← pick (bytesOf [0x78, 1]) [bytesOf [0x78, 0x9c], bytesOf [8, 0x1d]] }
  let mut i := 0
  for _ in [:4] do
    let stop ← Gen.oneOf (pure raw.size) [Gen.natRange i raw.size]
    let last := stop == raw.size
    w := w.add (if last then 1 else 0) 1
    match ← Gen.nat 4 with
    | 0 =>
      w := (w.add 0 2).pad
      w := { out := w.out ++ put false 2 (stop - i) ++ put false 2 (65535 - (stop - i)) ++
        raw.extract i stop }
    | 1 => w := (w.add 1 2).tokens fixedCodes.1 fixedCodes.2 (← tokens raw i stop)
    | _ => w ← (w.add 2 2).dynamic (← tokens raw i stop)
    i := stop
    if last then break
  -- The loop may end before the last block.
  if i < raw.size then
    w := ((w.add 1 1).add 1 2).tokens fixedCodes.1 fixedCodes.2 (← tokens raw i raw.size)
  return w.pad.out ++ put true 4 (adler raw)

/-! ## Generating -/

private def someSide : Gen Nat := do
  match ← Gen.nat 29 with
  | 0 => pick 0 [36, 37, 40, 41, 0x7fffffff, 0x80000000, 0xffffffff]
  | 1 => Gen.natRange 1 36
  | _ => Gen.natRange 1 9

/-- Scanlines with correct filter types and some repetition. -/
private def scanlines (w h colour depth : Nat) (adam7 : Bool) (top : Nat) : Gen ByteArray := do
  let mut out := ByteArray.empty
  let mut line := ByteArray.empty
  for (_, _, xs) in lines w h adam7 do
    let n := lineBytes colour depth xs.length
    if line.size != n || (← Gen.nat 2) != 0 then
      line ← match ← Gen.nat 3 with
        | 0 => pure (fill n (← Gen.nat 255))
        | 1 => do
          let tile ← noise 3
          pure ⟨(Array.range n).map fun i => tile[i % 3]?.getD 0⟩
        | _ => noise n
      -- Small indices for palettes, or most lines would be out of range.
      if top < 256 then line := ⟨line.data.map fun x => UInt8.ofNat (x.toNat % top)⟩
    out := out.push (UInt8.ofNat (← Gen.nat 4)) ++ line
  return out

private def extra : Gen Chunk := do
  return { name := ← pick "tEXt" ["gAMA", "bKGD", "zzZz", "iCCP"], body := ← noise (← Gen.nat 9) }

/-- Splits the compressed data over chunks, some of them empty. -/
private def dataChunks (z : ByteArray) : Gen (List Chunk) := do
  let sizes ← Gen.listOf 3 (Gen.oneOf (pure 0) [Gen.nat 3, Gen.nat z.size])
  return (pieces z sizes).map ({ name := "IDAT", body := · })

/-- A file that should be accepted, unless a side is out of range. `spoil` lets one of the inner
layers be wrong while everything around it is right. -/
def drawn (spoil : Bool) : Gen Case := do
  let mut w ← someSide
  let h ← someSide
  let colour ← pick 0 [2, 3, 3, 4, 6]
  let depth ← pick 8 (depths colour)
  let adam7 ← Gen.bool
  let entries ← Gen.natRange 1 (min (2 ^ depth) 40)
  let header := put true 4 w ++ put true 4 h ++
    bytesOf [depth, colour, 0, 0, if adam7 then 1 else 0]
  -- A hostile header needs no scanlines.
  if max w h > 41 || (samples colour * w * h > 1500) then w := min w 1
  let mut raw ← scanlines w (min h 41) colour depth adam7 (if colour == 3 && depth == 8 then entries else 256)
  let place ← if spoil then Gen.nat 5 else pure 9
  if place == 0 then raw := edit raw (← someEdits raw.size)
  if place == 1 then raw := raw ++ (← noise (← Gen.natRange 1 3))
  if place == 2 then raw := raw.extract 0 (← Gen.nat raw.size)
  let mut z ← compress raw
  if place == 3 || place == 4 then z := edit z (← someEdits z.size)
  if place == 5 then z := z.extract 0 (← Gen.nat z.size)
  if ← oneIn 9 then z := z ++ (← noise 3)
  let mut before := [{ name := "IHDR", body := header : Chunk }]
  if ← oneIn 4 then before := before ++ [← extra]
  if colour == 3 || (colour % 4 == 2 && (← oneIn 4)) then
    -- With fewer than eight bits the indices are not limited, so mostly give all entries.
    let n := if depth < 8 && (← Gen.nat 7) != 0 then 2 ^ depth else entries
    before := before ++ [{ name := "PLTE", body := ← noise (3 * n) }]
    if colour == 3 && (← Gen.bool) then
      before := before ++ [{ name := "tRNS", body := ← noise (← Gen.nat n) }]
  if (colour == 0 || colour == 2) && (← Gen.bool) then
    -- The colour of the first pixel, so that something becomes transparent.
    let key := if depth == 16 then raw.extract 1 (1 + 2 * samples colour) else
      (List.range (samples colour)).foldl (fun b k =>
        b ++ put true 2 (byte raw (1 + k) / 2 ^ (8 - depth))) ByteArray.empty
    before := before ++ [{ name := "tRNS", body := key }]
  let after ← Gen.listOf 1 extra
  return { chunks := before ++ (← dataChunks z) ++ after ++ [{ name := "IEND" }] }

private def atChunk (c : Case) (f : Chunk → Gen Chunk) : Gen Case := do
  let i ← Gen.nat (c.chunks.length - 1)
  match c.chunks[i]? with
  | none => return c
  | some k => return { c with chunks := c.chunks.set i (← f k) }

/-- One piece of damage to the container. -/
private def damage (c : Case) : Gen Case := do
  let size := c.bytes.size
  let i ← Gen.nat (c.chunks.length - 1)
  match ← Gen.nat 13 with
  | 0 => atChunk c fun k => do
      let n := k.body.size
      return { k with says := some (← pick 0 [n + 1, n - 1, n + 12, 0x7fffffff, 0xffffffff]) }
  | 1 => atChunk c fun k => return { k with off := ← pick 1 [256, 0xffffffff] }
  | 2 => atChunk c fun k => return { k with
      name := ← pick "IDAT" ["PLTE", "tRNS", "IEND", "IHDR", "ABCD", "idat", "IdaT", "I AT", "abCd"] }
  | 3 | 4 => atChunk c fun k => return { k with body := edit k.body (← someEdits k.body.size) }
  | 5 => atChunk c fun k => return { k with body := k.body.extract 0 (← Gen.nat k.body.size) }
  | 6 => atChunk c fun k => return { k with body := k.body ++ (← noise (← Gen.natRange 1 4)) }
  | 7 => return { c with chunks := c.chunks.take i ++ c.chunks.drop (i + 1) }
  | 8 =>
    let j ← Gen.nat c.chunks.length
    return { c with chunks := c.chunks.take j ++ (c.chunks.drop i).take 1 ++ c.chunks.drop j }
  | 9 =>
    let j ← Gen.nat c.chunks.length
    return { c with chunks := c.chunks.take j ++ [← extra] ++ c.chunks.drop j }
  | 10 => return { c with cut := some (← Gen.nat size) }
  | 11 => return { c with tail := ← noise (← Gen.natRange 1 9) }
  | 12 =>
    -- One field of the header, with a correct checksum.
    let at_ ← pick 8 [9, 10, 11, 12, 3, 7]
    let x ← Gen.oneOf (Gen.nat 17) [Gen.nat 255]
    return { c with chunks := c.chunks.map fun k =>
      if k.name == "IHDR" then { k with body := edit k.body [(at_, x)] } else k }
  | _ => return { c with edits := ← someEdits size }

/-- A picture, whole or spoiled, or noise. -/
def gen : Gen Case := do
  match ← Gen.nat 39 with
  | 0 => return { chunks := [], plain := some (← noise (← Gen.nat 60)) }
  | 1 => return { chunks := [], tail := ← noise (← Gen.nat 60) }
  | _ =>
    let mut c ← drawn (← oneIn 3)
    for _ in [:← pick 0 [0, 0, 1, 1, 2]] do c ← damage c
    return c

/-! ## Checking -/

/-- How many cases ended how. -/
structure Stats where
  /-- Accepted. -/
  pictures : Nat := 0
  /-- Of these, interlaced or with less than eight bits, or both. -/
  packed : Nat := 0
  /-- Malformed container. -/
  container : Nat := 0
  /-- Malformed data in a good container. -/
  content : Nat := 0
  /-- Out of scope. -/
  unsupported : Nat := 0
  /-- A side above a limit. -/
  sides : Nat := 0
  /-- More scanline bytes than the header allows. -/
  bombs : Nat := 0
  /-- The largest accepted file. -/
  maxFile : Nat := 0
  deriving Repr

/-- Every outcome was reached, and each case has one. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  let kinds := [s.pictures, s.container, s.content, s.unsupported, s.sides, s.bombs]
  kinds.foldl (· + ·) 0 == count && (count < 20000 || (0 < s.packed && kinds.all (0 < ·)))

private def say (r : Result Surface) : String :=
  match r with
  | .ok s => s!"a picture of {s.w} × {s.h}"
  | .error e => s!"the error '{e}'"

private def Verdict.show : Verdict → String
  | .picture w h _ => s!"a picture of {w} × {h}"
  | .container why low high => s!"{repr why} in the container at {low} to {high}"
  | .content why => s!"{repr why} in the data"

private def agrees (size : Nat) (v : Verdict) (r : Result Surface) : Bool :=
  match v, r with
  | .picture w h pixels, .ok s => s.w == w && s.h == h && s.bytes == pixels
  | .container why low high, .error e => refusal e == why && sound size e && match e with
    | .malformed source offset _ => source == "png" && low ≤ offset && offset ≤ high
    | .limitExceeded kind _ bound => bound == limits.get kind
    | _ => true
  | .content why, .error e => refusal e == why && match e with
    | .malformed source offset _ =>
      -- Offsets in the scanlines count from their start, not in the file.
      source == "png scanlines" || ((source == "zlib" || source == "inflate") && offset ≤ size)
    | .limitExceeded _ value bound => bound < value
    | _ => true
  | _, _ => false

/-- Checks one file against everything the module doc lists. -/
def check (b : ByteArray) (stats : Stats) : Except String Stats := do
  let v := judge b
  let r := Png.decode limits b
  unless agrees b.size v r do throw s!"expected {v.show}, but got {say r}"
  match v, r with
  | .picture .., .ok s =>
    for mode in [Png.Compression.stored, .fixed] do
      match Png.encode s mode with
      | .error e => throw s!"not encoded: '{e}'"
      | .ok file =>
        unless agrees file.size (.picture s.w s.h s.bytes) (Png.decode limits file) do
          throw s!"the encoded file ({repr mode}) gives {say (Png.decode limits file)}"
        let .picture _ _ pixels := judge file | throw "the encoded file is not a PNG file"
        unless pixels == s.bytes do throw "the encoded file is another picture"
    for n in [b.size - 1, b.size - 12, b.size / 2, 33, 8] do
      if (Png.decode limits (b.extract 0 (min n (b.size - 1)))).isOk then
        throw s!"accepted without its last {b.size - n} bytes"
    let fine := byte b 24 < 8 || byte b 28 == 1
    return { stats with
      pictures := stats.pictures + 1, packed := stats.packed + (if fine then 1 else 0)
      maxFile := max stats.maxFile b.size }
  | .content (.limit _), _ => return { stats with bombs := stats.bombs + 1 }
  | .container (.limit _) .., _ => return { stats with sides := stats.sides + 1 }
  | .container .unsupported .., _ | .content .unsupported, _ =>
    return { stats with unsupported := stats.unsupported + 1 }
  | .content _, _ => return { stats with content := stats.content + 1 }
  | _, _ => return { stats with container := stats.container + 1 }

/-- One line for the kept corpus: what the file gives, after all checks. -/
def verdict (b : ByteArray) : Except String String := do
  let _ ← check b {}
  match Png.decode limits b with
  | .ok s => return s!"picture {s.w}x{s.h} crc {crc s.bytes}"
  | .error e => return toString e

/-! ## Reducing and running -/

private def Chunk.shrink (k : Chunk) : List Chunk :=
  (if k.says.isSome then [{ k with says := none }] else []) ++
    (if k.off != 0 then [{ k with off := 0 }] else []) ++
    (shrinkBytes k.body).map ({ k with body := · })

/-- Simpler cases: without some chunks, some damage or some bytes. -/
def Case.shrink (c : Case) : List Case :=
  (if c.cut.isSome then [{ c with cut := none }] else []) ++
    (if c.tail.isEmpty then [] else (shrinkBytes c.tail).map ({ c with tail := · })) ++
    (match c.plain with
      | some b => (shrinkBytes b).map ({ c with plain := some · })
      | none => []) ++
    (shrinkList Shrink.shrink c.edits).map ({ c with edits := · }) ++
    (shrinkList Chunk.shrink c.chunks).map ({ c with chunks := · })

/-- The file of one case. -/
def file (seed index : Nat) : ByteArray := (gen.sample (caseSeed seed index)).bytes

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  Common.trial gen Case.bytes Case.shrink (fun c => check c.bytes) {} seed index stats

end Tests.Fuzz.Png
