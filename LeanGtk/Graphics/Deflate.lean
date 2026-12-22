import LeanGtk.Graphics.Checksum

/-!
# DEFLATE and zlib encoders (Plan.md §3.4, §9; RFC 1950, RFC 1951)

The compressor behind the PNG encoder (task 1.8, `Graphics/Png/Encode.lean`). Ported from
safe-pdf `SafePdf/Core/Filter/Deflate.lean` at `c5e694d` (and the length/distance tables of
`SafePdf/Core/Filter/Flate.lean`), where it was a test encoder for inflate. Here it is on the
snapshot path (`lgtk-snap`, golden images), so it gets fast twins:

* **Stored blocks** (RFC 1951 §3.2.4). `deflateStored` (ported unchanged; it appends blocks
  right-nested and so copies O(n²/65535) bytes) is the specification; `storedGo` appends each
  block to one accumulator in place, and `deflateStored_eq_fast` (`@[csimp]`) proves them
  equal. Size: `deflateStored_size` gives the exact output size `n + 5 · storedBlockCount n`
  (one 5-byte header per block of at most 65535 bytes; an empty input is one empty block).
* **Fixed Huffman** (RFC 1951 §3.2.6), one final block, greedy LZ77 with one hash candidate
  per position (12-bit hash of three bytes, window 32768, matches 3 … 258). The safe-pdf code
  is kept verbatim as `Deflate.Ref` (its `Nat` bit writer shifts through GMP and its base
  lookup builds a list per match). `deflateFixed` is the same algorithm with a `UInt64` bit
  writer, precomputed reversed codes and unboxed byte reads; it is **not proved** equal to
  `Ref.deflateFixed`: `Tests/Graphics/Png.lean` checks byte equality on random inputs (and
  safe-pdf's suite checked `Ref` against its inflate). Correctness of either is a round trip
  through inflate, which arrives with task 2.12.
* **zlib** (RFC 1950): header `78 01`, body, big-endian Adler-32 (`Checksum.adler32`).

Determinism: every choice (block type, block boundaries at 65535 bytes, hash, greedy
matching, zlib header) is fixed, so equal input gives equal output; nothing depends on time
or the environment.

Not here (task 2.12): safe-pdf's round-trip theorems `inflate_deflateStored` and
`zlibDecode_zlibStored` need its inflate (`Flate.blocks`, `Flate.stored`, `readBits`); they are
to be ported with it. The helper lemmas they use that do not mention inflate (`le16`, `be32`,
`shl_or_eq`, `getElem_mid`, `storedBlock_size`) are ported here.
-/

namespace LeanGtk
namespace Deflate

/-! ## Length and distance tables (RFC 1951 §3.2.5) -/

/-- Base lengths for symbols 257..285. -/
def lenBase : Array Nat :=
  #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]

/-- Extra bits for symbols 257..285. -/
def lenExtra : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- Base distances for distance symbols 0..29. -/
def distBase : Array Nat :=
  #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- Extra bits for distance symbols 0..29. -/
def distExtra : Array Nat :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
    13, 13]

/-! ## Stored blocks: the specification (ported) -/

/-- The 5-byte header of a stored block: `BFINAL`, `BTYPE = 00` (padded to a byte), then
`LEN` and `NLEN` little-endian. -/
def storedHeader (final : Bool) (len : Nat) : ByteArray :=
  ⟨#[if final then 1 else 0, (len % 256).toUInt8, (len / 256).toUInt8,
     ((65535 - len) % 256).toUInt8, ((65535 - len) / 256).toUInt8]⟩

/-- One stored block holding `chunk` (which must have at most 65535 bytes). -/
def storedBlock (final : Bool) (chunk : ByteArray) : ByteArray :=
  storedHeader final chunk.size ++ chunk

/-- Stored blocks for the bytes of `bs` from `start` on, at most 65535 bytes each; the last
one is final. -/
def deflateStoredFrom (bs : ByteArray) (start : Nat) : ByteArray :=
  if bs.size ≤ start + 65535 then storedBlock true (bs.extract start bs.size)
  else storedBlock false (bs.extract start (start + 65535)) ++ deflateStoredFrom bs (start + 65535)
termination_by bs.size - start

/-- **Specification**: raw DEFLATE of `bs` with stored blocks only. -/
def deflateStored (bs : ByteArray) : ByteArray := deflateStoredFrom bs 0

/-- Size of a stored block. -/
theorem storedBlock_size (final : Bool) (chunk : ByteArray) :
    (storedBlock final chunk).size = 5 + chunk.size := by
  simp [storedBlock, storedHeader, ByteArray.size_append]
  rfl

/-- Two little-endian bytes of `n < 65536` recombine to `n`. -/
theorem le16 (n : Nat) (h : n < 65536) : n % 256 ||| (n / 256 % 256) <<< 8 = n := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : n % 256 < 2 ^ 8),
    Nat.shiftLeft_eq]
  omega

/-- A byte of the middle part of `pre ++ s ++ post`. -/
theorem getElem_mid (pre s post : ByteArray) (k : Nat) (hk : k < s.size)
    (h : pre.size + k < (pre ++ s ++ post).size) :
    (pre ++ s ++ post)[pre.size + k] = s[k] := by
  rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega)]
  simp

/-- `y <<< k ||| x = y * 2 ^ k + x` when `x < 2 ^ k`. -/
theorem shl_or_eq (y x k : Nat) (hx : x < 2 ^ k) : y <<< k ||| x = y * 2 ^ k + x := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]

/-- Four big-endian bytes of `a < 2 ^ 32` recombine to `a` (the Adler-32 trailer). -/
theorem be32 (a : Nat) (h : a < 2 ^ 32) :
    (a / 16777216 % 256) <<< 24 ||| (a / 65536 % 256) <<< 16 ||| (a / 256 % 256) <<< 8 |||
      a % 256 = a := by
  rw [show (24 : Nat) = 8 + 16 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib,
    shl_or_eq _ _ 8 (by omega), show (16 : Nat) = 8 + 8 from rfl, Nat.shiftLeft_add,
    ← Nat.shiftLeft_or_distrib, shl_or_eq _ _ 8 (by omega), shl_or_eq _ _ 8 (by omega)]
  have : (2 : Nat) ^ 8 = 256 := rfl
  rw [this]
  omega

/-! ## Stored blocks: size -/

/-- The number of stored blocks for `n` bytes: `⌈n / 65535⌉`, and one (empty) block for an
empty input. -/
def storedBlockCount (n : Nat) : Nat := if n = 0 then 1 else (n + 65534) / 65535

/-- Size of the stored blocks from `start`: the remaining bytes plus one 5-byte header per
block. -/
theorem deflateStoredFrom_size (bs : ByteArray) (start : Nat) (hs : start ≤ bs.size) :
    (deflateStoredFrom bs start).size =
      (bs.size - start) + 5 * storedBlockCount (bs.size - start) := by
  rw [deflateStoredFrom]
  by_cases h : bs.size ≤ start + 65535
  · simp only [h, ↓reduceIte, storedBlock_size, ByteArray.size_extract]
    unfold storedBlockCount
    by_cases h0 : bs.size - start = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have : (bs.size - start + 65534) / 65535 = 1 := by omega
      omega
  · simp only [h, ↓reduceIte, ByteArray.size_append, storedBlock_size, ByteArray.size_extract]
    rw [deflateStoredFrom_size bs (start + 65535) (by omega)]
    unfold storedBlockCount
    have h1 : ¬ bs.size - start = 0 := by omega
    by_cases h2 : bs.size - (start + 65535) = 0
    · omega
    · simp only [h1, h2, ↓reduceIte]
      have : (bs.size - start + 65534) / 65535 = (bs.size - (start + 65535) + 65534) / 65535 + 1 := by
        omega
      omega
termination_by bs.size - start

/-- **Exact size of stored DEFLATE**: `n` bytes become `n + 5 · storedBlockCount n` bytes. -/
theorem deflateStored_size (bs : ByteArray) :
    (deflateStored bs).size = bs.size + 5 * storedBlockCount bs.size := by
  simpa [deflateStored] using deflateStoredFrom_size bs 0 (Nat.zero_le _)

/-- **Size bound for stored DEFLATE**: at most `n + 5 · (n / 65535 + 1)` bytes. -/
theorem deflateStored_size_le (bs : ByteArray) :
    (deflateStored bs).size ≤ bs.size + 5 * (bs.size / 65535 + 1) := by
  rw [deflateStored_size]
  unfold storedBlockCount
  split <;> omega

/-! ## Stored blocks: the fast path -/

/-- Append the stored blocks of `bs` from `start` to `acc`; tail-recursive, so a unique
`acc` grows in place. -/
def storedGo (bs : ByteArray) (start : Nat) (acc : ByteArray) : ByteArray :=
  if bs.size ≤ start + 65535 then acc ++ storedBlock true (bs.extract start bs.size)
  else storedGo bs (start + 65535) (acc ++ storedBlock false (bs.extract start (start + 65535)))
termination_by bs.size - start

/-- `storedGo` appends `deflateStoredFrom`. -/
theorem storedGo_eq (bs : ByteArray) (start : Nat) (acc : ByteArray) :
    storedGo bs start acc = acc ++ deflateStoredFrom bs start := by
  rw [storedGo, deflateStoredFrom]
  by_cases h : bs.size ≤ start + 65535
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [storedGo_eq bs (start + 65535), ByteArray.append_assoc]
termination_by bs.size - start

/-- The fast stored encoder: one pre-sized buffer. -/
def deflateStoredFast (bs : ByteArray) : ByteArray :=
  storedGo bs 0 (ByteArray.emptyWithCapacity (bs.size + 5 * (bs.size / 65535 + 1)))

/-- **Fast = specification** (`@[csimp]`). -/
@[csimp] theorem deflateStored_eq_fast : @deflateStored = @deflateStoredFast := by
  funext bs
  simp only [deflateStoredFast, storedGo_eq]
  show deflateStoredFrom bs 0 = ByteArray.empty ++ deflateStoredFrom bs 0
  simp

/-! ## Fixed Huffman: the reference (safe-pdf, verbatim) -/

namespace Ref

/-- A little-endian bit writer: whole bytes in `buf`, then `n < 8` pending bits in `acc`. -/
structure BitWriter where
  /-- Completed bytes. -/
  buf : ByteArray
  /-- Pending bits (the low `n` bits). -/
  acc : Nat
  /-- Number of pending bits. -/
  n : Nat

/-- The empty writer. -/
def BitWriter.empty : BitWriter := ⟨ByteArray.empty, 0, 0⟩

/-- Move `k` whole bytes from `acc` to `buf`. -/
def BitWriter.flush : Nat → ByteArray → Nat → ByteArray × Nat
  | 0, buf, acc => (buf, acc)
  | k + 1, buf, acc => flush k (buf.push (acc % 256).toUInt8) (acc / 256)

/-- Append the low `nbits` bits of `v`, least significant first. -/
def BitWriter.put (w : BitWriter) (v nbits : Nat) : BitWriter :=
  let acc := w.acc ||| ((v % 2 ^ nbits) <<< w.n)
  let n := w.n + nbits
  let (buf, acc) := flush (n / 8) w.buf acc
  ⟨buf, acc, n % 8⟩

/-- The bytes written, the last one padded with zero bits. -/
def BitWriter.finish (w : BitWriter) : ByteArray :=
  if w.n == 0 then w.buf else w.buf.push (w.acc % 256).toUInt8

/-- Reverse the low `len` bits of `c` (Huffman codes are sent most significant bit first). -/
def rev (c : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => ((c % 2) <<< l) ||| rev (c / 2) l

/-- Write a Huffman code `code` of length `len`. -/
def BitWriter.putCode (w : BitWriter) (code len : Nat) : BitWriter :=
  w.put (rev code len) len

/-- Write a literal/length symbol `0..287` with the fixed code (RFC 1951 §3.2.6). -/
def BitWriter.putLit (w : BitWriter) (s : Nat) : BitWriter :=
  if s < 144 then w.putCode (0x30 + s) 8
  else if s < 256 then w.putCode (0x190 + (s - 144)) 9
  else if s < 280 then w.putCode (s - 256) 7
  else w.putCode (0xC0 + (s - 280)) 8

/-- The largest index `i < n` with `table[i] ≤ v` (0 if none). -/
def findBase (table : Array Nat) (n v : Nat) : Nat :=
  (List.range n).foldl (fun best i => if table[i]?.getD 0 ≤ v then i else best) 0

/-- Write a match of length `len ∈ 3..258` at distance `d ∈ 1..32768` (fixed codes). -/
def BitWriter.putMatch (w : BitWriter) (len d : Nat) : BitWriter :=
  let li := if len == 258 then 28 else findBase lenBase 28 len
  let di := findBase distBase 30 d
  let w := w.putLit (257 + li)
  let w := w.put (len - lenBase[li]?.getD 0) (lenExtra[li]?.getD 0)
  let w := w.putCode di 5
  w.put (d - distBase[di]?.getD 0) (distExtra[di]?.getD 0)

/-- Hash of the three bytes at `i` (12 bits). -/
def hash3 (bs : ByteArray) (i : Nat) : Nat :=
  (((bs[i]?.getD 0).toNat <<< 8) ^^^ ((bs[i + 1]?.getD 0).toNat <<< 4) ^^^
    (bs[i + 2]?.getD 0).toNat) % 4096

/-- Length of the common run of `bs` at `a` and at `b` (`a < b`), starting from `k`, at most
`k + fuel`, stopping at the end of `bs`. -/
def matchLen (bs : ByteArray) (a b : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if b + k < bs.size ∧ bs[a + k]? == bs[b + k]? then matchLen bs a b fuel (k + 1) else k

/-- The LZ77 candidate at position `i`: `(length, distance)` of the match with the last
position of the same hash (`table[h]` is `1 +` that position, 0 for none), or `(0, 0)`. -/
def findMatch (bs : ByteArray) (table : Array Nat) (i : Nat) : Nat × Nat :=
  let cand := table[hash3 bs i]?.getD 0
  if 0 < cand ∧ cand ≤ i ∧ i + 1 - cand ≤ 32768 then
    (matchLen bs (cand - 1) i 258 0, i + 1 - cand)
  else (0, 0)

/-- The greedy LZ77 + fixed-Huffman loop from position `i`. -/
def fixedGo (bs : ByteArray) (lz : Bool) (table : Array Nat) (w : BitWriter) (i : Nat) :
    BitWriter :=
  if h : i < bs.size then
    if lz ∧ i + 3 ≤ bs.size then
      if hm : 3 ≤ (findMatch bs table i).1 then
        fixedGo bs lz (table.setIfInBounds (hash3 bs i) (i + 1))
          (w.putMatch (findMatch bs table i).1 (findMatch bs table i).2)
          (i + (findMatch bs table i).1)
      else fixedGo bs lz (table.setIfInBounds (hash3 bs i) (i + 1)) (w.putLit bs[i].toNat)
        (i + 1)
    else fixedGo bs lz table (w.putLit bs[i].toNat) (i + 1)
  else w
termination_by bs.size - i
decreasing_by all_goals omega

/-- **Reference**: raw DEFLATE of `bs` as one final fixed-Huffman block; `lz77 := false`
gives literals only. -/
def deflateFixed (bs : ByteArray) (lz77 : Bool := true) : ByteArray :=
  let w := BitWriter.empty.put 3 3
  let w := fixedGo bs lz77 (Array.replicate 4096 0) w 0
  (w.putLit 256).finish

end Ref

/-! ## Fixed Huffman: the fast encoder -/

/-- A little-endian bit writer in machine words: whole bytes in `buf`, then `n < 8` pending
bits in the low bits of `acc`. -/
structure BitW where
  /-- Completed bytes. -/
  buf : ByteArray
  /-- Pending bits. -/
  acc : UInt64
  /-- Number of pending bits (below 8 between calls). -/
  n : UInt64

/-- Move whole bytes from `acc` to `buf` while at least 8 bits are pending (at most `fuel`
bytes; callers add at most 16 bits, so 3 is enough). -/
def BitW.flush : Nat → ByteArray → UInt64 → UInt64 → BitW
  | 0, buf, acc, n => ⟨buf, acc, n⟩
  | fuel + 1, buf, acc, n =>
    if n < 8 then ⟨buf, acc, n⟩ else flush fuel (buf.push acc.toUInt8) (acc >>> 8) (n - 8)

/-- Append the low `nbits ≤ 16` bits of `v`, least significant first. -/
@[inline] def BitW.put (w : BitW) (v nbits : UInt64) : BitW :=
  BitW.flush 3 w.buf (w.acc ||| ((v &&& ((1 <<< nbits) - 1)) <<< w.n)) (w.n + nbits)

/-- The bytes written, the last one padded with zero bits. -/
def BitW.finish (w : BitW) : ByteArray :=
  if w.n == 0 then w.buf else w.buf.push w.acc.toUInt8

/-- The fixed literal/length code of symbol `s < 288`, bit-reversed, and its length, packed
as `code · 16 + length` (computed once from `Ref.rev`). -/
@[irreducible] def litTable : Array UInt32 := Array.ofFn (n := 288) fun s =>
  let s := s.val
  let (code, len) :=
    if s < 144 then (0x30 + s, 8)
    else if s < 256 then (0x190 + (s - 144), 9)
    else if s < 280 then (s - 256, 7)
    else (0xC0 + (s - 280), 8)
  (Ref.rev code len * 16 + len).toUInt32

/-- The 5-bit fixed distance codes `0 … 29`, bit-reversed (computed once from `Ref.rev`). -/
@[irreducible] def distTable : Array UInt32 :=
  Array.ofFn (n := 30) fun d => (Ref.rev d.val 5).toUInt32

/-- Write literal/length symbol `s` with the fixed code. -/
@[inline] def BitW.putLit (w : BitW) (s : Nat) : BitW :=
  let e := litTable.getD s 0
  w.put (e >>> 4).toUInt64 (e &&& 15).toUInt64

/-- The largest index `i ≤ top` with `table[i] ≤ v`, scanning down (0 if none); for the
increasing tables `lenBase`/`distBase` this is `Ref.findBase table (top + 1) v`. -/
def scanDown (table : Array Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if table.getD (i + 1) 0 ≤ v then i + 1 else scanDown table v i

/-- Write a match of length `len ∈ 3..258` at distance `d ∈ 1..32768` (fixed codes). -/
def BitW.putMatch (w : BitW) (len d : Nat) : BitW :=
  let li := if len == 258 then 28 else scanDown lenBase len 27
  let di := scanDown distBase d 29
  let w := w.putLit (257 + li)
  let w := w.put (len - lenBase.getD li 0).toUInt64 (lenExtra.getD li 0).toUInt64
  let w := w.put (distTable.getD di 0).toUInt64 5
  w.put (d - distBase.getD di 0).toUInt64 (distExtra.getD di 0).toUInt64

/-- Byte `i` of `bs`, or `0` past the end (no `Option` allocated). -/
@[inline] def rd (bs : ByteArray) (i : Nat) : UInt8 := if h : i < bs.size then bs[i] else 0

/-- Hash of the three bytes at `i` (12 bits), as `Ref.hash3`, in machine words. -/
@[inline] def hash3 (bs : ByteArray) (i : Nat) : Nat :=
  ((((rd bs i).toUInt32 <<< 8) ^^^ ((rd bs (i + 1)).toUInt32 <<< 4) ^^^
    (rd bs (i + 2)).toUInt32) &&& 4095).toNat

/-- Length of the common run of `bs` at `a` and at `b` (`a < b`), from `k`, at most
`k + fuel`, stopping at the end of `bs` (as `Ref.matchLen`). -/
def matchLen (bs : ByteArray) (a b : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if b + k < bs.size ∧ rd bs (a + k) == rd bs (b + k) then matchLen bs a b fuel (k + 1)
    else k

/-- The match length at position `i` against candidate `cand` (`1 +` an earlier position, `0`
for none), or `0` when there is no candidate within the window (as `Ref.findMatch`). -/
@[inline] def matchAt (bs : ByteArray) (cand i : Nat) : Nat :=
  if 0 < cand ∧ cand ≤ i ∧ i + 1 - cand ≤ 32768 then matchLen bs (cand - 1) i 258 0 else 0

/-- The greedy LZ77 + fixed-Huffman loop from position `i` (as `Ref.fixedGo`). -/
def fixedGo (bs : ByteArray) (lz : Bool) (table : Array Nat) (w : BitW) (i : Nat) : BitW :=
  if h : i < bs.size then
    if lz ∧ i + 3 ≤ bs.size then
      let hv := hash3 bs i
      let cand := table.getD hv 0
      let table := table.setIfInBounds hv (i + 1)
      let len := matchAt bs cand i
      if hm : 3 ≤ len then fixedGo bs lz table (w.putMatch len (i + 1 - cand)) (i + len)
      else fixedGo bs lz table (w.putLit bs[i].toNat) (i + 1)
    else fixedGo bs lz table (w.putLit bs[i].toNat) (i + 1)
  else w
termination_by bs.size - i
decreasing_by all_goals first | omega | (simp only [hv, cand, len] at hm; omega)

/-- Raw DEFLATE of `bs` as one final fixed-Huffman block (greedy LZ77 unless
`lz77 := false`). Tested byte-equal to `Ref.deflateFixed`. -/
def deflateFixed (bs : ByteArray) (lz77 : Bool := true) : ByteArray :=
  let w : BitW := ⟨ByteArray.emptyWithCapacity (bs.size + bs.size / 8 + 16), 0, 0⟩
  let w := w.put 3 3
  let w := fixedGo bs lz77 (Array.replicate 4096 0) w 0
  (w.putLit 256).finish

/-! ## Zlib wrapper -/

/-- The zlib header `78 01`: CM = 8, CINFO = 7 (32 KiB window), no dictionary, FCHECK
valid. -/
def zlibHeader : ByteArray := ⟨#[0x78, 0x01]⟩

/-- The Adler-32 trailer: `a` as four big-endian bytes. -/
def adlerTrailer (a : Nat) : ByteArray :=
  ⟨#[(a / 16777216 % 256).toUInt8, (a / 65536 % 256).toUInt8, (a / 256 % 256).toUInt8,
    (a % 256).toUInt8]⟩

/-- Wrap raw DEFLATE `body` (of the bytes `data`) as a zlib stream (RFC 1950): header, body,
big-endian Adler-32 of `data`. -/
def zlibWrap (body data : ByteArray) : ByteArray :=
  zlibHeader ++ body ++ adlerTrailer (Checksum.adler32 data)

/-- A zlib stream of `bs` with stored blocks. -/
def zlibStored (bs : ByteArray) : ByteArray := zlibWrap (deflateStored bs) bs

/-- A zlib stream of `bs` with one fixed-Huffman block. -/
def zlibFixed (bs : ByteArray) (lz77 : Bool := true) : ByteArray :=
  zlibWrap (deflateFixed bs lz77) bs

/-- **Exact size of a stored zlib stream**: `n + 5 · storedBlockCount n + 6`. -/
theorem zlibStored_size (bs : ByteArray) :
    (zlibStored bs).size = bs.size + 5 * storedBlockCount bs.size + 6 := by
  simp only [zlibStored, zlibWrap, ByteArray.size_append, deflateStored_size]
  have h1 : zlibHeader.size = 2 := rfl
  have h2 : (adlerTrailer (Checksum.adler32 bs)).size = 4 := rfl
  omega

end Deflate
end LeanGtk
