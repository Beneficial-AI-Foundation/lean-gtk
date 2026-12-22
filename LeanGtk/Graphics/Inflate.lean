import LeanGtk.Graphics.Deflate
import LeanGtk.Core.Error

/-!
# Inflate: DEFLATE and zlib decoding (Plan.md §3.4, §3.7, §4.1 S-1, S-6, S-7; RFC 1950, 1951)

A total, bounded decoder for DEFLATE (RFC 1951) and its zlib wrapper (RFC 1950): the
decompressor behind PNG `IDAT` data (task 2.12b). Untrusted bytes go through it before any
other code sees them (Plan.md §3.4). Ported from safe-pdf `SafePdf/Core/Filter/Flate.lean`
(the decoder, with its proofs), `SafePdf/Spec/FlateWork.lean` (the work bound) and
`SafePdf/Core/Filter/Deflate.lean` (the stored round trips) at commit `c5e694d`. The encoders
and the length/distance tables are task 1.8's `Graphics/Deflate.lean`; Adler-32 is
`Checksum.adler32`.

## Entry points

* `zlibDecode kind limit input : Result ByteArray`: a zlib stream (header checked, FDICT is
  `Error.unsupported`, Adler-32 trailer always verified, trailing bytes ignored).
* `inflate kind limit input : Result ByteArray`: raw DEFLATE; `inflateAt` from a bit position.

`limit` bounds the output. `Limits` has no decompressed-bytes field yet (Plan.md §3.7), so the
caller passes the bound and names the `LimitKind` it derives from: an output that would exceed
`limit` bytes is `Error.limitExceeded kind value limit`, where `value` is the size the output
would have reached. For PNG the bound is the exact filtered size of the image computed from
`IHDR` after checking both sides against `Limits.imageSide`, so `kind = .imageSide`; a future
`Limits.decodedBytes` field would be the natural general cap. Malformed input is
`Error.malformed "inflate" byteOffset msg` (raw DEFLATE) or `Error.malformed "zlib" …`
(wrapper).

## Guarantees

* **Totality (S-1)**: every function is a plain `def`; loops terminate by explicit measures:
  `codes` by `limit - out.size` (every literal or copy grows the output, lengths ≥ 3),
  `blocks` by unread input bits (a block consumes at least its 3 header bits; checked by an
  unreachable guard), `readLengths` by `total - lengths.size`; Huffman decoding (≤ 15 bit
  steps) and `copyBack` are structural; `repeatTo` by `n - acc.size`.
* **Output bound (S-7)**: the output is carried as `Out limit`, a `ByteArray` with a proof that
  its size is at most `limit`. A literal is pushed only when `out.size < limit`, a
  back-reference or stored block is copied only when `out.size + len ≤ limit`, otherwise the
  decoder fails at once, before allocating (`inflate_size_le`, `zlibDecode_size_le`).
* **Work bound (S-6)**: counted twins `decodeGoW`, `codesW`, `storedW`, `readLengthsW`,
  `readDynamicW`, `blockBodyW`/`blocksW`, `inflateAtW`, `inflateW`, `zlibDecodeOutW`,
  `zlibDecodeW`, each with a `…W_fst` theorem saying its first component *is* the real
  function. Cost model: one step per Huffman bit, per `readBits`, per loop iteration and per
  output byte (literal, copy, stored, repeat code, Adler-32), and modelled constants for
  building a Huffman table (`buildCost`) and a 9-bit lookup table (`tableCost`). In every
  outcome `zlibDecode` takes at most `3360 · input.size + 3 · limit + 12163` steps
  (`zlibDecodeW_steps_le`), on success `3360 · input.size + 3 · out.size + 12163`. Proof: the
  potential `420 · (unread bits) + 2 · (bytes still allowed)` pays for every block; the
  dynamic header's table construction is paid from its ≥ 29 header bits.
* **Stored round trip**: `inflate_deflateStored` (`inflate kind limit (deflateStored bs) = .ok
  bs` whenever `bs.size ≤ limit`, any number of 65535-byte blocks) and
  `zlibDecode_zlibStored` (the same through the zlib wrapper, Adler-32 checked). The fixed and
  dynamic Huffman paths are tested (`Tests/Graphics/Inflate.lean`), not proved correct.

## Design (from safe-pdf)

* Bit reader: the state is a bit position `pos` (bit `i` is bit `i % 8`, least significant
  first, of byte `i / 8`); reading past the end is a "truncated input" error.
* Huffman codes: canonical tables as in Mark Adler's `puff.c`. `decodeGo` reads one bit at a
  time (the specification); `decodeSym` first probes a 512-entry table indexed by the next 9
  bits whose entries are *defined* as the bit-by-bit loop run on the index (`Huffman.table_ok`),
  and `decodeSym_eq` proves it equal to `decodeGo` in every outcome.
* Back-references are copied byte by byte (`copyBack`, overlap-safe); compiled code copies a
  long one as doubled slices (`copyBackFast`, the `@[csimp]` theorem `copyBack_eq_fast`).
* `Nat` shifts and powers in hot paths are replaced by multiplications and the `twoPow` table
  (compiled `Nat` shifts go through GMP).

## Zlib semantics followed (and deviations)

* Over-subscribed Huffman codes are rejected; incomplete codes are rejected except (as zlib)
  a literal/length or distance code with a single one-bit code, and an all-zero distance code
  (then any distance symbol is an error when decoded). The code-length code must be complete.
* HLIT > 286 or HDIST > 30 is an error; literal/length symbols 286, 287 and distance symbols
  30, 31 are errors when decoded; a missing end-of-block code is an error; repeat code 16 at
  index 0 and repeats past HLIT + HDIST are errors.
* A distance beyond the bytes produced so far is an error (no preset dictionary); CINFO is
  checked for range but distances are bounded only by the bytes produced, as zlib's default.
* Bytes after the final block (and after the Adler-32 trailer) are ignored.
* Differences from safe-pdf: errors are `LeanGtk.Error` values with a source tag; the limit
  error names a caller-chosen `LimitKind`; the Adler-32 check is always on (safe-pdf's
  `checkAdler := false` repair path and its `Limits`-based `flateDecode` are not ported);
  safe-pdf's word-at-a-time Adler-32 (`adlerU`/`adlerBlocks`) is not ported
  (`Checksum.adler32` has its own `@[csimp]` loop).
-/

namespace LeanGtk
namespace Inflate

open Deflate (lenBase lenExtra distBase distExtra)


/-- An output buffer whose size is at most `limit` (Plan.md §4.1 S-7). -/
abbrev Out (limit : Nat) := { b : ByteArray // b.size ≤ limit }

/-- The error for an output that would grow to `value > limit` bytes: the limit `kind` named
by the caller (see the module doc), the size the output would have reached, the bound. -/
def limitErr (kind : LimitKind) (value limit : Nat) : Error := .limitExceeded kind value limit

/-- The error for reading past the end of the input, at bit position `pos`. -/
def truncated (pos : Nat) : Error := .malformed "inflate" (pos / 8) "truncated input"

/-! ## Bit reader -/

/-- Bit `i` of the input, least significant bit of each byte first; `none` past the end. -/
@[inline] def bitAt (input : ByteArray) (i : Nat) : Option Nat :=
  if h : i / 8 < input.size then some ((input[i / 8].toNat >>> (i % 8)) &&& 1) else none

/-- `2 ^ n` for `n ≤ 24`, as a table. The compiled code of `Nat` left shifts and powers goes
through GMP even for small values (safe-pdf task 3.11 profile), so the hot path multiplies by constants
and reads masks from here instead. -/
def twoPow : Array Nat :=
  #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072,
    262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216]

/-- `twoPow` holds the powers of two up to `2 ^ 24`. -/
theorem twoPow_getD {n : Nat} (h : n ≤ 24) : twoPow[n]?.getD 0 = 2 ^ n := by
  have : ∀ k : Fin 25, twoPow[k.val]?.getD 0 = 2 ^ k.val := by decide
  exact this ⟨n, by omega⟩

/-- Read `n ≤ 24` bits (least significant first) at bit position `pos`; returns the value and
`pos + n`. Errors if fewer than `n` bits remain. -/
def readBits (input : ByteArray) (pos n : Nat) : Except Error (Nat × Nat) :=
  if pos + n ≤ input.size * 8 then
    if n ≤ 24 then
      let i := pos / 8
      let w := (input[i]?.getD 0).toNat ||| ((input[i + 1]?.getD 0).toNat * 256) |||
        ((input[i + 2]?.getD 0).toNat * 65536) ||| ((input[i + 3]?.getD 0).toNat * 16777216)
      .ok ((w >>> (pos % 8)) % (twoPow[n]?.getD 0), pos + n)
    else .error (.malformed "inflate" (pos / 8) "internal: readBits width")
  else .error (truncated pos)

/-- The next 9 bits at bit position `pos` (least significant first), read from two bytes; only
meaningful when `pos + 9 ≤ input.size * 8` (see `peek9_bit`). -/
@[inline] def peek9 (input : ByteArray) (pos : Nat) : Nat :=
  let i := pos / 8
  (((input[i]?.getD 0).toNat ||| (input[i + 1]?.getD 0).toNat * 256) >>> (pos % 8)) % 512

/-- A bit extracted with a shift and a mask is a `testBit`. -/
theorem shiftRight_and_one (x k : Nat) : (x >>> k) &&& 1 = (x.testBit k).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

/-- Bit `t < 9` of the 9-bit window over two bytes `a ||| b * 256` shifted by `r < 8`. -/
theorem window_bit (a b r t : Nat) (ha : a < 256) (ht : t < 9) :
    (((a ||| b * 256) >>> r) % 512).testBit t =
      if r + t < 8 then a.testBit (r + t) else b.testBit (r + t - 8) := by
  rw [show (512 : Nat) = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show b * 256 = b <<< 8 by rw [Nat.shiftLeft_eq], Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [ht, decide_true, Bool.true_and]
  split
  · rename_i h
    simp only [show ¬ (r + t ≥ 8) by omega, decide_false, Bool.false_and, Bool.or_false]
  · rename_i h
    have : a.testBit (r + t) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega) : 2 ^ 8 ≤ 2 ^ (r + t)))
    simp only [this, show r + t ≥ 8 by omega, decide_true, Bool.true_and, Bool.false_or]

/-- **Peek correctness**: when 9 bits remain, bit `t < 9` of `peek9` is the input bit at
`pos + t`. -/
theorem peek9_bit {input : ByteArray} {pos t : Nat} (hp : pos + 9 ≤ input.size * 8)
    (ht : t < 9) : bitAt input (pos + t) = some ((peek9 input pos >>> t) &&& 1) := by
  have h0 : pos / 8 < input.size := by omega
  have h1 : pos / 8 + 1 < input.size := by omega
  have hi : (pos + t) / 8 < input.size := by omega
  unfold bitAt peek9
  simp only [hi, ↓reduceDIte]
  rw [getElem?_pos input (pos / 8) h0, getElem?_pos input (pos / 8 + 1) h1]
  simp only [Option.getD_some, shiftRight_and_one, Option.some.injEq]
  rw [window_bit _ _ _ _ (UInt8.toNat_lt _) ht]
  split
  · rename_i h
    have e1 : (pos + t) / 8 = pos / 8 := by omega
    have e2 : (pos + t) % 8 = pos % 8 + t := by omega
    simp only [e1, e2]
  · rename_i h
    have e1 : (pos + t) / 8 = pos / 8 + 1 := by omega
    have e2 : (pos + t) % 8 = pos % 8 + t - 8 := by omega
    simp only [e1, e2]

/-! ## Canonical Huffman codes (puff-style) -/

/-- Puff's bit-by-bit canonical decode over an abstract bit source `src` (`none` = no bit),
on the tables `counts`/`symbols`; `none` on any failure. Used only to fill the lookup table
(`tableEntry`); `decodeGo` below is the same loop over the input. -/
def decodeGoB (src : Nat → Option Nat) (counts symbols : Array Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, len, code, first, index, p =>
    match src p with
    | none => none
    | some b =>
      let code := code ||| b
      let count := counts[len]?.getD 0
      if code < first + count then
        match symbols[index + (code - first)]? with
        | some s => some (s, p + 1)
        | none => none
      else decodeGoB src counts symbols fuel (len + 1) (code * 2) ((first + count) * 2)
        (index + count) (p + 1)

/-- On success `decodeGoB` consumes between `1` and `fuel` bits. -/
theorem decodeGoB_some {src : Nat → Option Nat} {counts symbols : Array Nat} :
    ∀ {fuel len code first index p s p'},
      decodeGoB src counts symbols fuel len code first index p = some (s, p') →
      p < p' ∧ p' ≤ p + fuel
  | 0, _, _, _, _, _, _, _, h => by simp [decodeGoB] at h
  | fuel + 1, len, code, first, index, p, s, p', h => by
    rw [decodeGoB] at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
        · simp at h
      · have := decodeGoB_some h; omega

/-- The 9-bit source for table index `v`: bit `t < 9` of `v`, nothing beyond. -/
def src9 (v t : Nat) : Option Nat := if t < 9 then some ((v >>> t) &&& 1) else none

/-- Lookup-table entry for the 9-bit pattern `v`: `s * 16 + k` if the first `k ≤ 9` bits of `v`
decode to symbol `s`, else `0` (fall back to the bit-by-bit decoder). -/
def tableEntry (counts symbols : Array Nat) (v : Nat) : Nat :=
  match decodeGoB (src9 v) counts symbols 9 1 0 0 0 0 with
  | some (s, k) => s * 16 + k
  | none => 0

/-- The 512-entry primary lookup table of a code (safe-pdf task 3.11). -/
def mkTable (counts symbols : Array Nat) : Array Nat :=
  Array.ofFn (n := 512) fun v => tableEntry counts symbols v.val

/-- A canonical Huffman code: `counts[len]` codes of each length `0..15`, and the symbols
ordered by code, with an optional lookup table (`table`, empty or `mkTable counts symbols`)
whose entries are, by `table_ok`, exactly `tableEntry`. -/
structure Huffman where
  /-- Number of codes of each length; index 0 counts unused symbols. -/
  counts : Array Nat
  /-- Symbols in canonical code order. -/
  symbols : Array Nat
  /-- Lookup table indexed by the next 9 input bits (see `tableEntry`); may be empty. -/
  table : Array Nat
  /-- Every table entry is the `tableEntry` of its index. -/
  table_ok : ∀ (v : Nat) (hv : v < table.size), table[v] = tableEntry counts symbols v

/-- A code from its tables, with the lookup table (`withTable`) or without. -/
def Huffman.ofTables (withTable : Bool) (counts symbols : Array Nat) : Huffman :=
  if withTable then
    { counts, symbols, table := mkTable counts symbols,
      table_ok := fun v hv => by simp [mkTable] }
  else
    { counts, symbols, table := #[], table_ok := fun v hv => by simp at hv }

instance : Inhabited Huffman := ⟨Huffman.ofTables false #[] #[]⟩

/-- One-bit-at-a-time canonical decode (puff's `decode`). `len` is the current code length,
`code` the bits read so far, `first` the first code of length `len`, `index` the index of
that code's symbol. At most `fuel` (= 15) bits are read. This is the specification of
`decodeSym`, which uses the lookup table first (`decodeSym_eq`). -/
def decodeGo (input : ByteArray) (h : Huffman) :
    Nat → Nat → Nat → Nat → Nat → Nat → Except Error (Nat × Nat)
  | 0, _, _, _, _, p => .error (.malformed "inflate" (p / 8) "invalid Huffman code")
  | fuel + 1, len, code, first, index, p =>
    match bitAt input p with
    | none => .error (truncated p)
    | some b =>
      let code := code ||| b
      let count := h.counts[len]?.getD 0
      if code < first + count then
        match h.symbols[index + (code - first)]? with
        | some s => .ok (s, p + 1)
        | none => .error (.malformed "inflate" (p / 8) "internal: Huffman table")
      else decodeGo input h fuel (len + 1) (code * 2) ((first + count) * 2)
        (index + count) (p + 1)

/-- **Transfer**: if `decodeGoB` decodes `s` from a source whose bits are input bits (offset
`p0`), then `decodeGo` with at least as much fuel decodes `s` from the input, consuming the
same bits. -/
theorem decodeGoB_decodeGo (input : ByteArray) (h : Huffman) (src : Nat → Option Nat)
    (p0 : Nat) (hsrc : ∀ t b, src t = some b → bitAt input (p0 + t) = some b) :
    ∀ {fuel fuel' len code first index j s j'}, fuel ≤ fuel' →
      decodeGoB src h.counts h.symbols fuel len code first index j = some (s, j') →
      decodeGo input h fuel' len code first index (p0 + j) = .ok (s, p0 + j')
  | 0, _, _, _, _, _, _, _, _, _, hr => by simp [decodeGoB] at hr
  | fuel + 1, fuel', len, code, first, index, j, s, j', hf, hr => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rw [decodeGoB] at hr
    rw [decodeGo]
    rcases hs : src j with _ | b
    · rw [hs] at hr; simp at hr
    · rw [hs] at hr
      rw [hsrc j b hs]
      dsimp only at hr ⊢
      by_cases hc : (code ||| b) < first + h.counts[len]?.getD 0
      · simp only [hc, ↓reduceIte] at hr ⊢
        rcases hsym : h.symbols[index + ((code ||| b) - first)]? with _ | s'
        · rw [hsym] at hr; simp at hr
        · rw [hsym] at hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rfl
      · simp only [hc, ↓reduceIte] at hr ⊢
        have := decodeGoB_decodeGo input h src p0 hsrc (fuel' := f) (by omega) hr
        rw [Nat.add_assoc]
        exact this

/-- Decode one symbol with code `h` at bit position `pos`; returns the symbol and new
position. Fast path: when 9 bits remain and the code has a lookup table, one table probe
gives the symbol and its length; otherwise (long codes, end of input, invalid codes, no table)
the bit-by-bit `decodeGo`. Equal to `decodeGo` by `decodeSym_eq`. -/
@[inline] def decodeSym (input : ByteArray) (h : Huffman) (pos : Nat) :
    Except Error (Nat × Nat) :=
  if pos + 9 ≤ input.size * 8 then
    match h.table[peek9 input pos]? with
    | some e =>
      if e % 16 == 0 then decodeGo input h 15 1 0 0 0 pos
      else .ok (e / 16, pos + e % 16)
    | none => decodeGo input h 15 1 0 0 0 pos
  else decodeGo input h 15 1 0 0 0 pos

/-- **Table decoding is bit-by-bit decoding** (safe-pdf task 3.11): the fast `decodeSym` computes
exactly puff's `decodeGo` with fuel 15, in every outcome. -/
theorem decodeSym_eq (input : ByteArray) (h : Huffman) (pos : Nat) :
    decodeSym input h pos = decodeGo input h 15 1 0 0 0 pos := by
  unfold decodeSym
  split
  · rename_i hp
    rcases he : h.table[peek9 input pos]? with _ | e
    · rfl
    · dsimp only
      split
      · rfl
      · rename_i hne
        rw [Array.getElem?_eq_some_iff] at he
        obtain ⟨hv, rfl⟩ := he
        rw [h.table_ok _ hv] at hne ⊢
        unfold tableEntry at hne ⊢
        rcases hd : decodeGoB (src9 (peek9 input pos)) h.counts h.symbols 9 1 0 0 0 0 with
          _ | ⟨s, k⟩
        · rw [hd] at hne; simp at hne
        · dsimp only
          have hk := decodeGoB_some hd
          have hsrc : ∀ t b, src9 (peek9 input pos) t = some b →
              bitAt input (pos + t) = some b := by
            intro t b hb
            unfold src9 at hb
            split at hb
            · rename_i ht
              simp only [Option.some.injEq] at hb
              subst hb
              exact peek9_bit hp ht
            · simp at hb
          have := decodeGoB_decodeGo input h _ pos hsrc (fuel' := 15) (by omega) hd
          simp only [Nat.add_zero] at this
          rw [this]
          have e1 : (s * 16 + k) / 16 = s := by omega
          have e2 : (s * 16 + k) % 16 = k := by omega
          rw [e1, e2]
  · rfl

end Inflate
end LeanGtk

/-!
# Word-sized Huffman probe for inflate (Plan.md §4.12 P-1, §8.4)

Nine consecutive bits occupy exactly two bytes at every alignment. Check
that pair once and use direct byte reads. Only the three low bits of the
bit position enter the shift, even when the position exceeds a machine
word. Table entries and cursor updates remain unrestricted naturals.
-/

namespace LeanGtk.FastInflate

open Inflate

/-- Little-endian nine-bit table index from a byte pair and an absolute cursor. -/
@[inline] def index9 (lo hi : UInt8) (pos : Nat) : Nat :=
  (((lo.toUInt16 ||| hi.toUInt16 * 256) >>> (pos.toUInt16 % 8)) % 512).toNat

/-- Narrowing the cursor leaves its alignment unchanged. The high byte
fits even after multiplication by 256. -/
theorem index9_eq (lo hi : UInt8) (pos : Nat) :
    index9 lo hi pos = ((lo.toNat ||| hi.toNat * 256) >>> (pos % 8)) % 512 := by
  have high : hi.toNat * 256 < 65536 := by have := hi.toNat_lt; omega
  have shift : (pos.toUInt16 % 8).toNat % 16 = pos % 8 := by
    rw [UInt16.toNat_mod, UInt16.toNat_ofNat']
    change (pos % 65536 % 8) % 16 = pos % 8
    omega
  rw [index9, UInt16.toNat_mod, UInt16.toNat_shiftRight, shift,
    UInt16.toNat_or, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  change ((lo.toNat ||| hi.toNat * 256 % 65536) >>> (pos % 8)) % 512 = _
  rw [Nat.mod_eq_of_lt high]

/-- Probe the existing primary table with two proved in-bounds loads.
Missing entries, long codes and short tails use the bit decoder directly. -/
@[inline] def decodeSym (input : ByteArray) (h : Huffman) (pos : Nat) :
    Except Error (Nat × Nat) :=
  let i := pos / 8
  if pair : i + 1 < input.size then
    let v := index9 (input[i]'(by omega)) input[i + 1] pos
    if valid : v < h.table.size then
      let e := h.table[v]
      let len := e % 16
      if len == 0 then decodeGo input h 15 1 0 0 0 pos
      else .ok (e / 16, pos + len)
    else decodeGo input h 15 1 0 0 0 pos
  else decodeGo input h 15 1 0 0 0 pos

/-- Unconditional equality at the symbol decoder boundary for a local
compiler substitution, including malformed and truncated streams. -/
theorem decodeSym_eq_fast : Inflate.decodeSym = decodeSym := by
  funext input h pos
  unfold Inflate.decodeSym decodeSym
  dsimp only
  split
  · rename_i enough
    have pair : pos / 8 + 1 < input.size := by omega
    have first : pos / 8 < input.size := by omega
    rw [dite_eq_left pair]
    simp only [peek9, getElem?_pos input (pos / 8) first, getElem?_pos input (pos / 8 + 1) pair,
      Option.getD_some, index9_eq]
    let v := ((input[pos / 8].toNat ||| input[pos / 8 + 1].toNat * 256) >>> (pos % 8)) % 512
    by_cases valid : v < h.table.size
    · rw [getElem?_pos h.table v valid, dite_eq_left valid]
    · rw [getElem?_neg h.table v valid, dite_eq_right valid]
  · rw [dite_eq_right (by omega)]

end LeanGtk.FastInflate

namespace LeanGtk
namespace Inflate
open Deflate (lenBase lenExtra distBase distExtra)
attribute [local csimp] FastInflate.decodeSym_eq_fast

/-- Which kind of code is being built; decides which incomplete codes are accepted. -/
inductive CodeKind where
  /-- The code-length code: must be complete. -/
  | codeLengths
  /-- Literal/length or distance code: incomplete only if a single one-bit code (or, for
  distance codes, no code at all). -/
  | litOrDist
  deriving DecidableEq

/-- Count the codes of each length (lengths ≥ 16 are counted nowhere and rejected by
`build`). -/
def countLengths (lengths : Array Nat) : Array Nat :=
  lengths.foldl (fun c l => c.modify l (· + 1)) (Array.replicate 16 0)

/-- Remaining code space after lengths `1..15` (puff's `left`), or `none` if
over-subscribed. Starts with `left = 1` at length 0. -/
def leftOver (counts : Array Nat) : Option Nat :=
  go 1 1 15
where
  /-- Loop over lengths `len .. len + fuel - 1`. -/
  go (len left : Nat) : Nat → Option Nat
    | 0 => some left
    | fuel + 1 =>
      let c := counts[len]?.getD 0
      if c ≤ left * 2 then go (len + 1) (left * 2 - c) fuel else none

/-- Offsets of the first symbol of each length in the sorted table: `offs[1] = 0`,
`offs[l + 1] = offs[l] + counts[l]`. -/
def offsets (counts : Array Nat) : Array Nat :=
  (List.range 15).foldl (fun o l => o.push (o[l + 1]?.getD 0 + counts[l + 1]?.getD 0))
    #[0, 0]

/-- Build a canonical Huffman code from per-symbol code lengths (RFC 1951 §3.2.2), checking
for over-subscribed and (per `kind`) incomplete codes. -/
def build (kind : CodeKind) (lengths : Array Nat) : Except Error Huffman :=
  if lengths.any (· > 15) then .error (.malformed "inflate" 0 "internal: code length > 15")
  else
    let counts := countLengths lengths
    match leftOver counts with
    | none => .error (.malformed "inflate" 0 "over-subscribed Huffman code")
    | some left =>
      let used := lengths.size - counts[0]?.getD 0
      let onlyOneBit := used == counts[1]?.getD 0
      let ok := left == 0 || (kind == .litOrDist && onlyOneBit)
      if !ok then .error (.malformed "inflate" 0 "incomplete Huffman code")
      else
        let offs := offsets counts
        let init : Array Nat × Array Nat := (offs, Array.replicate used 0)
        let (_, syms) := (List.range lengths.size).foldl (fun (st : Array Nat × Array Nat) s =>
          let l := lengths[s]?.getD 0
          if l == 0 then st
          else
            let o := st.1[l]?.getD 0
            (st.1.modify l (· + 1), st.2.setIfInBounds o s)) init
        .ok (Huffman.ofTables (kind == .litOrDist) counts syms)

/-- Code lengths of the fixed literal/length code (RFC 1951 §3.2.6). -/
def fixedLitLengths : Array Nat :=
  (Array.replicate 144 8) ++ (Array.replicate 112 9) ++ (Array.replicate 24 7) ++
    (Array.replicate 8 8)

/-- The fixed literal/length code. -/
def fixedLit : Huffman :=
  match build .litOrDist fixedLitLengths with
  | .ok h => h
  | .error _ => default

/-- The fixed distance code: 32 codes of length 5 (a complete code, as in zlib); symbols 30
and 31 are rejected when decoded. -/
def fixedDist : Huffman :=
  match build .litOrDist (Array.replicate 32 5) with
  | .ok h => h
  | .error _ => default

/-! ## Back-reference copy -/

/-- Append `n` bytes, each copied from `d` bytes before the current end (overlap-safe). -/
def copyBack (d : Nat) (hd : 0 < d) : (n : Nat) → (b : ByteArray) → d ≤ b.size → ByteArray
  | 0, b, _ => b
  | n + 1, b, h =>
    copyBack d hd n (b.push b[b.size - d]) (by simp [ByteArray.size_push]; omega)

/-- `copyBack` appends exactly `n` bytes. -/
theorem copyBack_size (d : Nat) (hd : 0 < d) (n : Nat) (b : ByteArray) (h : d ≤ b.size) :
    (copyBack d hd n b h).size = b.size + n := by
  induction n generalizing b with
  | zero => simp [copyBack]
  | succ n ih => simp [copyBack, ih, ByteArray.size_push]; omega

/-! ### The fast copy (safe-pdf task 13.c6)

`copyBack` pushes one byte at a time: a run (`objstm-overshare.pdf`: 130 MiB of spaces per
container, back-references of length 258 at distance 1) costs a bounds check and a push call per
byte. `copyBackFast` copies a reference longer than 16 bytes as one slice of the last
`min d n` bytes, doubled until it covers `n` bytes when the reference overlaps (`d < n`), and
appended at once; `copyBack_eq_fast` (`@[csimp]`) makes compiled code use it, so the decoder's
definitions and every theorem about them are unchanged. -/

/-- Reading below the end of a pushed `ByteArray` reads the original. -/
theorem getElem_push_lt' {b : ByteArray} {x : UInt8} {i : Nat} (hi : i < b.size)
    (h : i < (b.push x).size) : (b.push x)[i] = b[i] := by
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  exact Array.getElem_push_lt (by simpa using hi)

/-- The byte just pushed onto a `ByteArray`. -/
theorem getElem_push_eq' {b : ByteArray} {x : UInt8} (h : b.size < (b.push x).size) :
    (b.push x)[b.size] = x := by
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  exact Array.getElem_push_eq

/-- **`copyBack` by index**: the bytes before `b.size` are `b`'s, and byte `b.size + j` is
`b[b.size - d + j % d]` (the last `d` bytes of `b` repeated). -/
theorem copyBack_getElem (d : Nat) (hd : 0 < d) :
    ∀ (n : Nat) (b : ByteArray) (h : d ≤ b.size) (i : Nat) (hi : i < (copyBack d hd n b h).size),
      (copyBack d hd n b h)[i] =
        if hib : i < b.size then b[i]
        else b[b.size - d + (i - b.size) % d]'(by have := Nat.mod_lt (i - b.size) hd; omega)
  | 0, b, h, i, hi => by
    have : i < b.size := by simpa [copyBack] using hi
    simp [copyBack, this]
  | n + 1, b, h, i, hi => by
    have hs := copyBack_size d hd (n + 1) b h
    simp only [copyBack]
    rw [copyBack_getElem d hd n]
    have hpush : (b.push b[b.size - d]).size = b.size + 1 := ByteArray.size_push
    by_cases hib : i < b.size
    · have h1 : i < (b.push b[b.size - d]).size := by omega
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hib), getElem_push_lt' hib]
    · rw [dite_eq_right_of_eq_false (eq_false hib)]
      by_cases hie : i = b.size
      · subst hie
        have h1 : b.size < (b.push b[b.size - d]).size := by omega
        rw [dite_eq_left_of_eq_true (eq_true h1), getElem_push_eq']
        simp
      · have h1 : ¬ i < (b.push b[b.size - d]).size := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1)]
        have hm : (i - b.size) % d = ((i - (b.size + 1)) % d + 1) % d := by
          rw [Nat.mod_add_mod]
          congr 1
          omega
        have hr := Nat.mod_lt (i - (b.size + 1)) hd
        by_cases hlt : (i - (b.size + 1)) % d + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hm
          have hidx : (b.push b[b.size - d]).size - d + (i - (b.push b[b.size - d]).size) % d
              < b.size := by rw [hpush]; omega
          rw [getElem_push_lt' hidx]
          congr 1
          rw [hpush, hm]
          omega
        · have he : (i - (b.size + 1)) % d + 1 = d := by omega
          rw [he, Nat.mod_self] at hm
          have hidx : (b.push b[b.size - d]).size - d + (i - (b.push b[b.size - d]).size) % d
              = b.size := by rw [hpush]; omega
          simp only [hidx]
          rw [getElem_push_eq']
          congr 1
          rw [hm]
          omega

/-- `acc` doubled (`acc ++ acc`) until it has at least `n` bytes (safe-pdf task 13.c6). -/
def repeatTo (n : Nat) (acc : ByteArray) (hpos : 0 < acc.size) : ByteArray :=
  if n ≤ acc.size then acc
  else repeatTo n (acc ++ acc) (by rw [ByteArray.size_append]; omega)
termination_by n - acc.size
decreasing_by rw [ByteArray.size_append]; omega

/-- `repeatTo` has at least `n` bytes, a multiple of `k` bytes when `acc` has, and keeps the
bytes of a `k`-periodic `acc` periodic. -/
theorem repeatTo_spec (n k : Nat) (hk : 0 < k) (pat : ByteArray) (hpat : pat.size = k) :
    ∀ (acc : ByteArray) (hpos : 0 < acc.size), acc.size % k = 0 →
      (∀ j (hj : j < acc.size), acc[j] = pat[j % k]'(by rw [hpat]; exact Nat.mod_lt _ hk)) →
      n ≤ (repeatTo n acc hpos).size ∧
      ∀ j (hj : j < (repeatTo n acc hpos).size),
        (repeatTo n acc hpos)[j] = pat[j % k]'(by rw [hpat]; exact Nat.mod_lt _ hk) := by
  intro acc hpos hm hacc
  induction acc, hpos using repeatTo.induct n with
  | case1 acc hpos hle =>
    rw [repeatTo]
    simp only [hle, ↓reduceIte, true_and]
    exact hacc
  | case2 acc hpos hgt ih =>
    rw [repeatTo]
    simp only [hgt, ↓reduceIte]
    apply ih
    · rw [ByteArray.size_append, Nat.add_mod, hm, Nat.zero_add, Nat.zero_mod]
    · intro j hj
      by_cases hjs : j < acc.size
      · rw [ByteArray.getElem_append_left hjs]
        exact hacc j hjs
      · rw [ByteArray.getElem_append_right (by omega)]
        rw [hacc]
        congr 1
        obtain ⟨m, hmk⟩ := Nat.dvd_of_mod_eq_zero hm
        rw [hmk, Nat.sub_mul_mod (by omega)]

/-- The fast back-reference copy (safe-pdf task 13.c6): a copy of at most 16 bytes byte by byte
(`copyBack`), a longer one as the slice of the last `min d n` bytes, doubled up to `n` bytes
and appended at once. Equal to `copyBack` (`copyBack_eq_fast`). -/
def copyBackFast (d : Nat) (hd : 0 < d) (n : Nat) (b : ByteArray) (h : d ≤ b.size) :
    ByteArray :=
  if n ≤ 16 then copyBack d hd n b h
  else
    let pat := b.extract (b.size - d) (b.size - d + min d n)
    if hn : min d n = n then b ++ pat
    else b ++ (repeatTo n pat (by simp only [pat, ByteArray.size_extract]; omega)).extract 0 n

/-- **The fast copy is `copyBack`**, so compiled code uses it (`@[csimp]`). -/
@[csimp] theorem copyBack_eq_fast : @copyBack = @copyBackFast := by
  funext d hd n b h
  unfold copyBackFast
  split
  · rfl
  · rename_i hn16
    have hs := copyBack_size d hd n b h
    have hps : (b.extract (b.size - d) (b.size - d + min d n)).size = min d n := by
      simp only [ByteArray.size_extract]; omega
    dsimp only
    split
    · rename_i hn
      apply ByteArray.ext_getElem
      · rw [hs, ByteArray.size_append, hps, hn]
      · intro i hi hi'
        rw [copyBack_getElem]
        by_cases hib : i < b.size
        · rw [dite_eq_left_of_eq_true (eq_true hib), ByteArray.getElem_append_left hib]
        · rw [dite_eq_right_of_eq_false (eq_false hib), ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_extract]
          congr 1
          have : i - b.size < d := by omega
          rw [Nat.mod_eq_of_lt this]
    · rename_i hn
      have hmin : min d n = d := by omega
      obtain ⟨hle, hrep⟩ := repeatTo_spec n d hd (b.extract (b.size - d) (b.size - d + min d n))
        (by rw [hps, hmin]) _ (by rw [hps]; omega) (by rw [hps, hmin, Nat.mod_self])
        (fun j hj => by congr 1; rw [hps, hmin] at hj; exact (Nat.mod_eq_of_lt hj).symm)
      apply ByteArray.ext_getElem
      · rw [hs, ByteArray.size_append, ByteArray.size_extract]; omega
      · intro i hi hi'
        rw [copyBack_getElem]
        by_cases hib : i < b.size
        · rw [dite_eq_left_of_eq_true (eq_true hib), ByteArray.getElem_append_left hib]
        · rw [dite_eq_right_of_eq_false (eq_false hib), ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_extract, hrep, ByteArray.getElem_extract]
          simp only [Nat.zero_add]

/-! ## Block decoding -/

set_option maxRecDepth 4000 in
/-- Decode literal/length and distance symbols until end-of-block (RFC 1951 §3.2.5). Returns
the output and the bit position after the end-of-block code. -/
def codes (input : ByteArray) (kind : LimitKind) (limit : Nat) (lit dist : Huffman)
    (out : Out limit) (pos : Nat) : Except Error (Out limit × Nat) :=
  match decodeSym input lit pos with
  | .error e => .error e
  | .ok (sym, p1) =>
    if sym < 256 then
      if h : out.1.size < limit then
        codes input kind limit lit dist
          ⟨out.1.push sym.toUInt8, by simp [ByteArray.size_push]; omega⟩ p1
      else .error (limitErr kind (out.1.size + 1) limit)
    else if sym == 256 then .ok (out, p1)
    else if 29 ≤ sym - 257 then .error (.malformed "inflate" (pos / 8) "invalid length symbol")
    else
      match readBits input p1 (lenExtra[sym - 257]?.getD 0) with
      | .error e => .error e
      | .ok (le, p2) =>
        let len := lenBase[sym - 257]?.getD 0 + le
        match decodeSym input dist p2 with
        | .error e => .error e
        | .ok (ds, p3) =>
          if 30 ≤ ds then .error (.malformed "inflate" (p2 / 8) "invalid distance symbol")
          else
            match readBits input p3 (distExtra[ds]?.getD 0) with
            | .error e => .error e
            | .ok (de, p4) =>
              let d := distBase[ds]?.getD 0 + de
              if hd : 0 < d ∧ d ≤ out.1.size then
                if hl : 0 < len ∧ out.1.size + len ≤ limit then
                  codes input kind limit lit dist
                    ⟨copyBack d hd.1 len out.1 hd.2, by rw [copyBack_size]; omega⟩ p4
                else .error (limitErr kind (out.1.size + len) limit)
              else .error (.malformed "inflate" (p3 / 8) "invalid distance too far back")
termination_by limit - out.1.size
decreasing_by
  all_goals simp only [ByteArray.size_push, copyBack_size]
  all_goals omega

/-- A stored block (RFC 1951 §3.2.4) starting at bit position `pos` (just after the block
header): skip to a byte boundary, check `LEN`/`NLEN`, copy `LEN` bytes. -/
def stored (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit)
    (pos : Nat) :
    Except Error (Out limit × Nat) :=
  let byte := (pos + 7) / 8
  if h : byte + 4 ≤ input.size then
    let len := input[byte].toNat ||| (input[byte + 1].toNat <<< 8)
    let nlen := input[byte + 2].toNat ||| (input[byte + 3].toNat <<< 8)
    if len + nlen != 65535 then
      .error (.malformed "inflate" byte "invalid stored block lengths")
    else if input.size < byte + 4 + len then .error (truncated ((byte + 4) * 8))
    else if hl : out.1.size + len ≤ limit then
      let chunk := input.extract (byte + 4) (byte + 4 + len)
      .ok (⟨out.1 ++ chunk, by
          simp only [ByteArray.size_append, chunk, ByteArray.size_extract]; omega⟩,
        (byte + 4 + len) * 8)
    else .error (limitErr kind (out.1.size + len) limit)
  else .error (truncated pos)

/-- The order in which code-length code lengths are stored (RFC 1951 §3.2.7). -/
def clOrder : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Read the 3-bit code-length code lengths for the symbols in `order`. -/
def readClLengths (input : ByteArray) : List Nat → Array Nat → Nat →
    Except Error (Array Nat × Nat)
  | [], acc, p => .ok (acc, p)
  | s :: ss, acc, p =>
    match readBits input p 3 with
    | .error e => .error e
    | .ok (l, p') => readClLengths input ss (acc.setIfInBounds s l) p'

/-- Read `total` literal/length + distance code lengths with the code-length code `cl`,
expanding repeat codes 16, 17, 18 (RFC 1951 §3.2.7). -/
def readLengths (input : ByteArray) (cl : Huffman) (total : Nat) (acc : Array Nat)
    (pos : Nat) : Except Error (Array Nat × Nat) :=
  if _hdone : total ≤ acc.size then .ok (acc, pos)
  else
    match decodeSym input cl pos with
    | .error e => .error e
    | .ok (sym, p1) =>
      if sym < 16 then readLengths input cl total (acc.push sym) p1
      else
        let r : Except Error (Nat × Nat × Nat) :=
          if sym == 16 then
            match acc.back? with
            | none => .error (.malformed "inflate" (pos / 8) "invalid bit length repeat")
            | some prev => (readBits input p1 2).map fun (e, p) => (prev, 3 + e, p)
          else if sym == 17 then (readBits input p1 3).map fun (e, p) => (0, 3 + e, p)
          else (readBits input p1 7).map fun (e, p) => (0, 11 + e, p)
        match r with
        | .error e => .error e
        | .ok (v, n, p2) =>
          if h : 0 < n ∧ acc.size + n ≤ total then
            readLengths input cl total (acc ++ Array.replicate n v) p2
          else .error (.malformed "inflate" (pos / 8) "invalid bit length repeat")
termination_by total - acc.size
decreasing_by
  all_goals simp only [Array.size_push, Array.size_append, Array.size_replicate]
  all_goals omega

/-- Read a dynamic block header (RFC 1951 §3.2.7) and build its two codes. -/
def readDynamic (input : ByteArray) (pos : Nat) : Except Error (Huffman × Huffman × Nat) := do
  let (hlit, p1) ← readBits input pos 5
  let (hdist, p2) ← readBits input p1 5
  let (hclen, p3) ← readBits input p2 4
  let nlen := hlit + 257
  let ndist := hdist + 1
  if 286 < nlen ∨ 30 < ndist then
    throw (.malformed "inflate" (pos / 8) "too many length or distance symbols")
  let (cll, p4) ← readClLengths input (clOrder.take (hclen + 4)) (Array.replicate 19 0) p3
  let cl ← (build .codeLengths cll).mapError
    (fun _ => .malformed "inflate" (p3 / 8) "invalid code lengths set")
  let (lens, p5) ← readLengths input cl (nlen + ndist) #[] p4
  if lens[256]?.getD 0 == 0 then
    throw (.malformed "inflate" (p4 / 8) "invalid code -- missing end-of-block")
  let lit ← (build .litOrDist (lens.extract 0 nlen)).mapError
    (fun _ => .malformed "inflate" (p4 / 8) "invalid literal/lengths set")
  let dist ← (build .litOrDist (lens.extract nlen (nlen + ndist))).mapError
    (fun _ => .malformed "inflate" (p4 / 8) "invalid distances set")
  return (lit, dist, p5)

/-- Decode DEFLATE blocks starting at bit position `pos` until the final block. Returns the
output and the bit position after the final block. -/
def blocks (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit)
    (pos : Nat) :
    Except Error (Out limit × Nat) :=
  match readBits input pos 3 with
  | .error e => .error e
  | .ok (hdr, p1) =>
    let final := hdr &&& 1
    let btype := hdr >>> 1
    let r : Except Error (Out limit × Nat) :=
      if btype == 0 then stored input kind limit out p1
      else if btype == 1 then codes input kind limit fixedLit fixedDist out p1
      else if btype == 2 then
        match readDynamic input p1 with
        | .error e => .error e
        | .ok (lit, dist, p2) => codes input kind limit lit dist out p2
      else .error (.malformed "inflate" (pos / 8) "invalid block type")
    match r with
    | .error e => .error e
    | .ok (out', p') =>
      if final == 1 then .ok (out', p')
      else if _h : pos < p' ∧ p' ≤ input.size * 8 then
        blocks input kind limit out' p'
      else .error (.malformed "inflate" (pos / 8) "internal: no progress")
termination_by input.size * 8 - pos

/-! ## Entry points -/

/-- Raw DEFLATE (RFC 1951) from bit position `pos`, output at most `limit` bytes (an overflow
is `Error.limitExceeded kind …`). Returns the output and the bit position after the final
block. `cap` is the capacity reserved for the output buffer (`ByteArray.emptyWithCapacity`):
with the expected output size the buffer never grows by doubling. It is not observable
(`inflateAt_cap`). -/
def inflateAt (kind : LimitKind) (limit : Nat) (input : ByteArray) (pos : Nat)
    (cap : Nat := 0) : Result (Out limit × Nat) :=
  blocks input kind limit ⟨ByteArray.emptyWithCapacity cap, Nat.zero_le limit⟩ pos

/-- The reserved capacity does not change the result. -/
theorem inflateAt_cap (kind : LimitKind) (limit : Nat) (input : ByteArray) (pos cap : Nat) :
    inflateAt kind limit input pos cap = inflateAt kind limit input pos := rfl

/-- Raw DEFLATE (RFC 1951): decompress `input`, failing with `Error.limitExceeded kind …` as
soon as the output would exceed `limit` bytes. Bytes after the final block are ignored. -/
def inflate (kind : LimitKind) (limit : Nat) (input : ByteArray) : Result ByteArray :=
  (inflateAt kind limit input 0).map (·.1.1)

/-- Zlib stream (RFC 1950), with the output's size bound in its type; see `zlibDecode`. -/
def zlibDecodeOut (kind : LimitKind) (limit : Nat) (input : ByteArray) (cap : Nat := 0) :
    Result (Out limit) :=
  if h : 2 ≤ input.size then
    let cmf := input[0].toNat
    let flg := input[1].toNat
    if cmf &&& 15 != 8 then .error (.malformed "zlib" 0 "unknown compression method")
    else if 7 < cmf >>> 4 then .error (.malformed "zlib" 0 "invalid window size")
    else if (cmf * 256 + flg) % 31 != 0 then .error (.malformed "zlib" 1 "incorrect header check")
    else if flg &&& 32 != 0 then .error (.unsupported "zlib: preset dictionary (FDICT)")
    else
      match inflateAt kind limit input 16 cap with
      | .error e => .error e
      | .ok (out, p) =>
        let i := (p + 7) / 8
        if hi : i + 4 ≤ input.size then
          let stored := (input[i].toNat <<< 24) ||| (input[i + 1].toNat <<< 16) |||
            (input[i + 2].toNat <<< 8) ||| input[i + 3].toNat
          if stored == Checksum.adler32 out.1 then .ok out
          else .error (.malformed "zlib" i "incorrect data check")
        else .error (.malformed "zlib" i "missing Adler-32 trailer")
  else .error (.malformed "zlib" 0 "truncated header")

/-- Zlib stream (RFC 1950): 2-byte header (CM = 8, CINFO ≤ 7, FCHECK; FDICT = 1 is
`Error.unsupported`), DEFLATE body, then the big-endian Adler-32 of the output, always
verified. Trailing bytes after the trailer are ignored. Output at most `limit` bytes (an
overflow is `Error.limitExceeded kind …`). `cap`: the output buffer's reserved capacity (not
observable, `zlibDecode_cap`). This is the entry point for PNG `IDAT` data. -/
def zlibDecode (kind : LimitKind) (limit : Nat) (input : ByteArray) (cap : Nat := 0) :
    Result ByteArray :=
  (zlibDecodeOut kind limit input cap).map (·.1)

/-- The reserved capacity does not change a zlib decode. -/
theorem zlibDecodeOut_cap (kind : LimitKind) (limit : Nat) (input : ByteArray) (cap : Nat) :
    zlibDecodeOut kind limit input cap = zlibDecodeOut kind limit input := rfl

/-- The reserved capacity does not change a zlib decode. -/
theorem zlibDecode_cap (kind : LimitKind) (limit : Nat) (input : ByteArray) (cap : Nat) :
    zlibDecode kind limit input cap = zlibDecode kind limit input := rfl

/-! ## Output bound (Plan.md §4.1 S-7) -/

/-- **Output bound**: a successful raw inflate produces at most `limit` bytes. -/
theorem inflate_size_le {kind : LimitKind} {limit : Nat} {input out : ByteArray}
    (h : inflate kind limit input = .ok out) : out.size ≤ limit := by
  unfold inflate at h
  cases hr : inflateAt kind limit input 0 with
  | error e => simp [hr, Except.map] at h
  | ok r =>
    simp only [hr, Except.map, Except.ok.injEq] at h
    subst h; exact r.1.2

/-- **Output bound**: a successful zlib decode produces at most `limit` bytes. -/
theorem zlibDecode_size_le {kind : LimitKind} {limit : Nat} {input out : ByteArray}
    {cap : Nat} (h : zlibDecode kind limit input cap = .ok out) : out.size ≤ limit := by
  unfold zlibDecode at h
  cases hr : zlibDecodeOut kind limit input cap with
  | error e => simp [hr, Except.map] at h
  | ok r =>
    simp only [hr, Except.map, Except.ok.injEq] at h
    subst h; exact r.2

/-! ## Stored round trip (from safe-pdf `Deflate.lean`) -/

section RoundTrip

open Deflate

/-- The low three bits of the 32-bit window read by `readBits` are those of its first byte. -/
theorem or4_mod_eight (x0 x1 x2 x3 : Nat) :
    (x0 ||| x1 * 256 ||| x2 * 65536 ||| x3 * 16777216) % 8 = x0 % 8 := by
  rw [show x1 * 256 = x1 <<< 8 by rw [Nat.shiftLeft_eq],
    show x2 * 65536 = x2 <<< 16 by rw [Nat.shiftLeft_eq],
    show x3 * 16777216 = x3 <<< 24 by rw [Nat.shiftLeft_eq], show (8 : Nat) = 2 ^ 3 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 3
  · simp [hi, show ¬ (i ≥ 8) by omega, show ¬ (i ≥ 16) by omega, show ¬ (i ≥ 24) by omega]
  · simp [hi]

/-- The block header of a stored block reads as `BFINAL` and `BTYPE = 0`. -/
theorem readBits_storedBlock (pre post chunk : ByteArray) (final : Bool) :
    readBits (pre ++ storedBlock final chunk ++ post) (pre.size * 8) 3 =
      .ok (if final then 1 else 0, pre.size * 8 + 3) := by
  have hs := storedBlock_size final chunk
  have hsz : (pre ++ storedBlock final chunk ++ post).size =
      pre.size + (5 + chunk.size) + post.size := by
    simp [ByteArray.size_append, hs]
  have hb : (pre ++ storedBlock final chunk ++ post)[pre.size]? =
      some (if final then 1 else 0) := by
    rw [getElem?_pos _ _ (by omega)]
    have := getElem_mid pre (storedBlock final chunk) post 0 (by omega) (by omega)
    simp only [Nat.add_zero] at this
    rw [this]
    cases final <;> rfl
  unfold readBits
  have h1 : pre.size * 8 + 3 ≤ (pre ++ storedBlock final chunk ++ post).size * 8 := by omega
  simp only [h1, ↓reduceIte, show (3 : Nat) ≤ 24 by decide, Nat.mul_mod_left,
    Nat.shiftRight_zero, Nat.mul_div_cancel _ (by decide : 0 < 8), hb]
  rw [show twoPow[3]?.getD 0 = 8 from rfl, or4_mod_eight]
  cases final <;> rfl

/-- A stored block decodes to its chunk. -/
theorem stored_storedBlock (kind : LimitKind) (limit : Nat) (pre post chunk : ByteArray) (final : Bool)
    (hc : chunk.size ≤ 65535) (out : Out limit) (hl : out.1.size + chunk.size ≤ limit) :
    stored (pre ++ storedBlock final chunk ++ post) kind limit out (pre.size * 8 + 3) =
      .ok (⟨out.1 ++ chunk, by simp [ByteArray.size_append]; omega⟩,
        (pre.size + 5 + chunk.size) * 8) := by
  have hs := storedBlock_size final chunk
  have hsz : (pre ++ storedBlock final chunk ++ post).size =
      pre.size + (5 + chunk.size) + post.size := by
    simp [ByteArray.size_append, hs]
  have hbyte : (pre.size * 8 + 3 + 7) / 8 = pre.size + 1 := by omega
  have hhs : (storedHeader final chunk.size).size = 5 := rfl
  have hin : ∀ (k : Nat) (hk : k < 5)
      (h' : pre.size + k < (pre ++ storedBlock final chunk ++ post).size),
      (pre ++ storedBlock final chunk ++ post)[pre.size + k] =
        (storedHeader final chunk.size)[k]'(by omega) := by
    intro k hk h'
    rw [getElem_mid pre _ post k (by omega) h']
    simp only [storedBlock]
    rw [ByteArray.getElem_append_left (by omega)]
  have e1 : ((pre ++ storedBlock final chunk ++ post)[pre.size + 1]'(by omega)).toNat =
      chunk.size % 256 := by
    rw [hin 1 (by omega)]
    all_goals show ((chunk.size % 256).toUInt8).toNat = _
    all_goals simp
  have e2 : ((pre ++ storedBlock final chunk ++ post)[pre.size + 1 + 1]'(by omega)).toNat =
      chunk.size / 256 % 256 := by
    rw [hin 2 (by omega)]
    all_goals show ((chunk.size / 256).toUInt8).toNat = _
    all_goals simp
  have e3 : ((pre ++ storedBlock final chunk ++ post)[pre.size + 1 + 2]'(by omega)).toNat =
      (65535 - chunk.size) % 256 := by
    rw [hin 3 (by omega)]
    all_goals show (((65535 - chunk.size) % 256).toUInt8).toNat = _
    all_goals simp
  have e4 : ((pre ++ storedBlock final chunk ++ post)[pre.size + 1 + 3]'(by omega)).toNat =
      (65535 - chunk.size) / 256 % 256 := by
    rw [hin 4 (by omega)]
    all_goals show (((65535 - chunk.size) / 256).toUInt8).toNat = _
    all_goals simp
  have hx : (pre ++ storedBlock final chunk ++ post).extract (pre.size + 1 + 4)
      (pre.size + 1 + 4 + chunk.size) = chunk := by
    have ha : pre ++ storedBlock final chunk ++ post =
        (pre ++ storedHeader final chunk.size) ++ chunk ++ post := by
      simp [storedBlock, ByteArray.append_assoc]
    rw [ha, ByteArray.extract_append,
      ByteArray.extract_append_eq_right (by simp [ByteArray.size_append, hhs] <;> omega)
        (by simp [ByteArray.size_append, hhs] <;> omega)]
    have h0 : pre.size + 1 + 4 + chunk.size - (pre ++ storedHeader final chunk.size ++ chunk).size
        = pre.size + 1 + 4 - (pre ++ storedHeader final chunk.size ++ chunk).size := by
      simp [ByteArray.size_append, hhs] <;> omega
    rw [h0, ByteArray.extract_same, ByteArray.append_empty]
  unfold stored
  simp only [hbyte]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [e1, e2, e3, e4]
  have l1 := le16 chunk.size (by omega)
  have l2 := le16 (65535 - chunk.size) (by omega)
  simp only [l1, l2]
  have hn : (chunk.size + (65535 - chunk.size) != 65535) = false := by
    simp; omega
  have ht : ¬ (pre ++ storedBlock final chunk ++ post).size < pre.size + 1 + 4 + chunk.size := by
    omega
  simp only [hn, ht, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hl)]
  simp only [hx]

/-- One step of the block loop over a stored block. -/
theorem blocks_storedBlock (kind : LimitKind) (limit : Nat) (pre post chunk : ByteArray) (final : Bool)
    (hc : chunk.size ≤ 65535) (out : Out limit) (hl : out.1.size + chunk.size ≤ limit) :
    blocks (pre ++ storedBlock final chunk ++ post) kind limit out (pre.size * 8) =
      if final then .ok (⟨out.1 ++ chunk, by simp [ByteArray.size_append]; omega⟩,
        (pre.size + 5 + chunk.size) * 8)
      else blocks (pre ++ storedBlock final chunk ++ post) kind limit
        ⟨out.1 ++ chunk, by simp [ByteArray.size_append]; omega⟩
        ((pre.size + 5 + chunk.size) * 8) := by
  have hs := storedBlock_size final chunk
  have hsz : (pre ++ storedBlock final chunk ++ post).size =
      pre.size + (5 + chunk.size) + post.size := by
    simp [ByteArray.size_append, hs]
  rw [blocks, readBits_storedBlock]
  have hst := stored_storedBlock kind limit pre post chunk
  cases final
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceShiftRight, Nat.reduceAnd,
      Nat.reduceBEq, hst false hc out hl]
    have hp : pre.size * 8 < (pre.size + 5 + chunk.size) * 8 ∧
        (pre.size + 5 + chunk.size) * 8 ≤ (pre ++ storedBlock false chunk ++ post).size * 8 := by
      omega
    rw [dite_eq_left_of_eq_true (eq_true hp)]
  · simp only [↓reduceIte, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBEq,
      hst true hc out hl]

/-- The block loop over the stored blocks of `bs` from `start`, inside any surrounding
bytes, appends `bs[start:]` to the output and stops right after the last block. -/
theorem blocks_deflateStoredFrom (kind : LimitKind) (limit : Nat) (bs : ByteArray) (start : Nat)
    (pre post : ByteArray) (out : Out limit) (hl : out.1.size + (bs.size - start) ≤ limit) :
    blocks (pre ++ deflateStoredFrom bs start ++ post) kind limit out (pre.size * 8) =
      .ok (⟨out.1 ++ bs.extract start bs.size, by simp [ByteArray.size_append]; omega⟩,
        (pre.size + (deflateStoredFrom bs start).size) * 8) := by
  by_cases h : bs.size ≤ start + 65535
  · have hd : deflateStoredFrom bs start = storedBlock true (bs.extract start bs.size) := by
      rw [deflateStoredFrom]; simp [h]
    simp only [hd]
    rw [blocks_storedBlock kind limit pre post _ true (by simp; omega) out (by simp; omega)]
    simp only [↓reduceIte, storedBlock_size, Except.ok.injEq, Prod.mk.injEq, true_and]
    omega
  · have hd : deflateStoredFrom bs start =
        storedBlock false (bs.extract start (start + 65535)) ++
          deflateStoredFrom bs (start + 65535) := by
      rw [deflateStoredFrom]; simp [h]
    have hc : (bs.extract start (start + 65535)).size = 65535 := by simp; omega
    have hin : pre ++ (storedBlock false (bs.extract start (start + 65535)) ++
          deflateStoredFrom bs (start + 65535)) ++ post =
        pre ++ storedBlock false (bs.extract start (start + 65535)) ++
          (deflateStoredFrom bs (start + 65535) ++ post) := by
      simp [ByteArray.append_assoc]
    simp only [hd]
    rw [hin, blocks_storedBlock kind limit pre _ _ false (by omega) out (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ByteArray.append_assoc,
      show (pre.size + 5 + (bs.extract start (start + 65535)).size) * 8 =
        (pre ++ storedBlock false (bs.extract start (start + 65535))).size * 8 by
          simp only [ByteArray.size_append, storedBlock_size]; omega,
      blocks_deflateStoredFrom kind limit bs (start + 65535) _ post _ (by simp; omega)]
    simp only [Except.ok.injEq, Prod.mk.injEq, Subtype.mk.injEq, ByteArray.append_assoc,
      ByteArray.extract_append_extract, ByteArray.size_append, storedBlock_size]
    constructor
    · congr 2 <;> omega
    · omega
termination_by bs.size - start
decreasing_by omega

/-- **Round trip, stored blocks**: raw inflate undoes `deflateStored` for every input that
fits the output limit (any size, so any number of 65535-byte blocks). -/
theorem inflate_deflateStored (kind : LimitKind) (limit : Nat) (bs : ByteArray) (h : bs.size ≤ limit) :
    inflate kind limit (deflateStored bs) = .ok bs := by
  have := blocks_deflateStoredFrom kind limit bs 0 ByteArray.empty ByteArray.empty
    ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ (by simp [ByteArray.size_empty]; omega)
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty,
    Nat.zero_mul, Nat.zero_add, ByteArray.extract_zero_size] at this
  unfold inflate inflateAt deflateStored
  simp only [ByteArray.emptyWithCapacity_eq_empty]
  rw [this]
  rfl


/-- **Round trip through zlib, stored blocks**: `zlibDecode` (Adler-32 check on) undoes
`zlibStored` for every input that fits the output limit. -/
theorem zlibDecode_zlibStored (kind : LimitKind) (limit : Nat) (bs : ByteArray)
    (h : bs.size ≤ limit) :
    zlibDecode kind limit (zlibStored bs) = .ok bs := by
  have hb := blocks_deflateStoredFrom kind limit bs 0 zlibHeader (adlerTrailer (Checksum.adler32 bs))
    ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ (by simp [ByteArray.size_empty]; omega)
  simp only [ByteArray.empty_append, ByteArray.extract_zero_size] at hb
  unfold zlibDecode zlibDecodeOut zlibStored zlibWrap inflateAt deflateStored
  simp only [ByteArray.emptyWithCapacity_eq_empty]
  generalize deflateStoredFrom bs 0 = D at hb ⊢
  have hHs : zlibHeader.size = 2 := rfl
  have hTs : (adlerTrailer (Checksum.adler32 bs)).size = 4 := rfl
  have hsz : (zlibHeader ++ D ++ adlerTrailer (Checksum.adler32 bs)).size = 2 + D.size + 4 := by
    simp only [ByteArray.size_append, hHs, hTs]
  have e0 : ((zlibHeader ++ D ++ adlerTrailer (Checksum.adler32 bs))[0]'(by omega)).toNat = 120 := by
    rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left (by omega)]
    rfl
  have e1 : ((zlibHeader ++ D ++ adlerTrailer (Checksum.adler32 bs))[1]'(by omega)).toNat = 1 := by
    rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left (by omega)]
    rfl
  have tk : ∀ (k : Nat) (hk : k < 4),
      ((zlibHeader ++ D ++ adlerTrailer (Checksum.adler32 bs))[2 + D.size + k]'(by omega)) =
        (adlerTrailer (Checksum.adler32 bs))[k]'(by omega) := by
    intro k hk
    rw [ByteArray.getElem_append_right (by simp [ByteArray.size_append]; omega)]
    simp only [ByteArray.size_append, hHs]
    congr 1
    omega
  have hb' : blocks (zlibHeader ++ D ++ adlerTrailer (Checksum.adler32 bs)) kind limit
      ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ 16 =
      .ok (⟨bs, by omega⟩, (2 + D.size) * 8) := by
    rw [show (16 : Nat) = zlibHeader.size * 8 by omega, hb, hHs]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp (config := { decide := true }) only [e0, e1, hb']
  simp only [↓reduceIte]
  have hpos : ((2 + D.size) * 8 + 7) / 8 = 2 + D.size := by omega
  simp only [hpos]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  have t0 := tk 0 (by omega)
  simp only [Nat.add_zero] at t0
  have a0 : ((adlerTrailer (Checksum.adler32 bs))[0]'(by omega)).toNat = Checksum.adler32 bs / 16777216 % 256 := by
    show ((Checksum.adler32 bs / 16777216 % 256).toUInt8).toNat = _
    simp
  have a1 : ((adlerTrailer (Checksum.adler32 bs))[1]'(by omega)).toNat = Checksum.adler32 bs / 65536 % 256 := by
    show ((Checksum.adler32 bs / 65536 % 256).toUInt8).toNat = _
    simp
  have a2 : ((adlerTrailer (Checksum.adler32 bs))[2]'(by omega)).toNat = Checksum.adler32 bs / 256 % 256 := by
    show ((Checksum.adler32 bs / 256 % 256).toUInt8).toNat = _
    simp
  have a3 : ((adlerTrailer (Checksum.adler32 bs))[3]'(by omega)).toNat = Checksum.adler32 bs % 256 := by
    show ((Checksum.adler32 bs % 256).toUInt8).toNat = _
    simp
  simp only [t0, tk 1 (by omega), tk 2 (by omega), tk 3 (by omega), a0, a1, a2, a3,
    be32 _ (Checksum.adler32_lt bs), beq_self_eq_true, ↓reduceIte]
  rfl

end RoundTrip

/-! ## Work bound (from safe-pdf `Spec/FlateWork.lean`) -/


/-- Counted twin of `decodeGo`: one step per bit read. -/
def decodeGoW (input : ByteArray) (h : Huffman) :
    Nat → Nat → Nat → Nat → Nat → Nat → Except Error (Nat × Nat) × Nat
  | 0, _, _, _, _, p => (.error (.malformed "inflate" (p / 8) "invalid Huffman code"), 0)
  | fuel + 1, len, code, first, index, p =>
    match bitAt input p with
    | none => (.error (truncated p), 1)
    | some b =>
      let code := code ||| b
      let count := h.counts[len]?.getD 0
      if code < first + count then
        match h.symbols[index + (code - first)]? with
        | some s => (.ok (s, p + 1), 1)
        | none => (.error (.malformed "inflate" (p / 8) "internal: Huffman table"), 1)
      else
        let r := decodeGoW input h fuel (len + 1) (code * 2) ((first + count) * 2)
          (index + count) (p + 1)
        (r.1, r.2 + 1)

/-- The twin computes exactly `decodeGo`. -/
theorem decodeGoW_fst (input : ByteArray) (h : Huffman) (fuel len code first index p : Nat) :
    (decodeGoW input h fuel len code first index p).1 =
      decodeGo input h fuel len code first index p := by
  induction fuel generalizing len code first index p with
  | zero => rfl
  | succ fuel ih =>
    rw [decodeGoW, decodeGo]
    cases bitAt input p with
    | none => rfl
    | some b =>
      dsimp only
      split
      · cases h.symbols[index + ((code ||| b) - first)]? <;> rfl
      · exact ih ..

/-- `decodeGoW` takes at most `fuel` steps. -/
theorem decodeGoW_snd_le (input : ByteArray) (h : Huffman) (fuel len code first index p : Nat) :
    (decodeGoW input h fuel len code first index p).2 ≤ fuel := by
  induction fuel generalizing len code first index p with
  | zero => simp [decodeGoW]
  | succ fuel ih =>
    rw [decodeGoW]
    split
    · simp
    · dsimp only
      split
      · split <;> simp
      · exact Nat.succ_le_succ (ih ..)

/-- A bit that exists lies before the end of the input. -/
theorem bitAt_some {input : ByteArray} {i b : Nat} (h : bitAt input i = some b) :
    i + 1 ≤ input.size * 8 := by
  unfold bitAt at h
  split at h
  · omega
  · simp at h

/-- On success `decodeGoW` takes exactly one step per bit consumed, consumes at least one
bit and stays within the input. -/
theorem decodeGoW_ok (input : ByteArray) (h : Huffman) (fuel len code first index p s p' : Nat)
    (hr : (decodeGoW input h fuel len code first index p).1 = .ok (s, p')) :
    (decodeGoW input h fuel len code first index p).2 + p = p' ∧ p < p' ∧
      p' ≤ input.size * 8 := by
  induction fuel generalizing len code first index p with
  | zero => simp [decodeGoW] at hr
  | succ fuel ih =>
    rw [decodeGoW] at hr ⊢
    split at hr
    · simp at hr
    · rename_i b hb
      have := bitAt_some hb
      dsimp only at hr ⊢
      split at hr
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        split at hr
        · simp at hr; omega
        · simp at hr
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        have := ih _ _ _ _ _ hr
        omega

/-- Counted twin of `decodeSym`. It counts the bits of the code as if decoded bit by bit
(`decodeGoW`); the real `decodeSym` replaces up to 9 of those bit steps by one table probe
(and on a fallback does one probe more than counted), so the count is a model of its work
within a constant factor (safe-pdf task 3.11). -/
@[inline] def decodeSymW (input : ByteArray) (h : Huffman) (pos : Nat) :
    Except Error (Nat × Nat) × Nat :=
  decodeGoW input h 15 1 0 0 0 pos

/-- The twin computes exactly `decodeSym` (via `Flate.decodeSym_eq`: the table-driven decoder
equals the bit-by-bit one). -/
theorem decodeSymW_fst (input : ByteArray) (h : Huffman) (pos : Nat) :
    (decodeSymW input h pos).1 = decodeSym input h pos :=
  (decodeGoW_fst ..).trans (decodeSym_eq ..).symm

/-- A symbol decode takes at most 15 steps. -/
theorem decodeSymW_snd_le (input : ByteArray) (h : Huffman) (pos : Nat) :
    (decodeSymW input h pos).2 ≤ 15 :=
  decodeGoW_snd_le ..

/-- On success a symbol decode takes one step per bit consumed (at least one). -/
theorem decodeSymW_ok {input : ByteArray} {h : Huffman} {pos s p' : Nat}
    (hr : (decodeSymW input h pos).1 = .ok (s, p')) :
    (decodeSymW input h pos).2 + pos = p' ∧ pos < p' ∧ p' ≤ input.size * 8 :=
  decodeGoW_ok _ _ _ _ _ _ _ _ _ _ hr

/-- A successful `readBits` advances by exactly `n` bits and stays within the input. -/
theorem readBits_ok {input : ByteArray} {pos n v p' : Nat}
    (hr : readBits input pos n = .ok (v, p')) : p' = pos + n ∧ p' ≤ input.size * 8 := by
  unfold readBits at hr
  split at hr
  · split at hr
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; omega
    · simp at hr
  · simp at hr

set_option maxRecDepth 4000 in
/-- Counted twin of `codes`: one step per iteration, plus the bit steps of the two symbol
decodes, one step per `readBits`, and `len` steps per back-reference copy. -/
def codesW (input : ByteArray) (kind : LimitKind) (limit : Nat) (lit dist : Huffman) (out : Out limit)
    (pos : Nat) : Except Error (Out limit × Nat) × Nat :=
  let q1 := decodeSymW input lit pos
  match q1.1 with
  | .error e => (.error e, 1 + q1.2)
  | .ok (sym, p1) =>
    if sym < 256 then
      if h : out.1.size < limit then
        let r := codesW input kind limit lit dist
          ⟨out.1.push sym.toUInt8, by simp [ByteArray.size_push]; omega⟩ p1
        (r.1, 1 + q1.2 + r.2)
      else (.error (limitErr kind (out.1.size + 1) limit), 1 + q1.2)
    else if sym == 256 then (.ok (out, p1), 1 + q1.2)
    else if 29 ≤ sym - 257 then
      (.error (.malformed "inflate" (pos / 8) "invalid length symbol"), 1 + q1.2)
    else
      match readBits input p1 (lenExtra[sym - 257]?.getD 0) with
      | .error e => (.error e, 2 + q1.2)
      | .ok (le, p2) =>
        let len := lenBase[sym - 257]?.getD 0 + le
        let q3 := decodeSymW input dist p2
        match q3.1 with
        | .error e => (.error e, 2 + q1.2 + q3.2)
        | .ok (ds, p3) =>
          if 30 ≤ ds then
            (.error (.malformed "inflate" (p2 / 8) "invalid distance symbol"), 2 + q1.2 + q3.2)
          else
            match readBits input p3 (distExtra[ds]?.getD 0) with
            | .error e => (.error e, 3 + q1.2 + q3.2)
            | .ok (de, p4) =>
              let d := distBase[ds]?.getD 0 + de
              if hd : 0 < d ∧ d ≤ out.1.size then
                if hl : 0 < len ∧ out.1.size + len ≤ limit then
                  let r := codesW input kind limit lit dist
                    ⟨copyBack d hd.1 len out.1 hd.2, by rw [copyBack_size]; omega⟩ p4
                  (r.1, 3 + q1.2 + q3.2 + len + r.2)
                else (.error (limitErr kind (out.1.size + len) limit), 3 + q1.2 + q3.2)
              else
                (.error (.malformed "inflate" (p3 / 8) "invalid distance too far back"),
                  3 + q1.2 + q3.2)
termination_by limit - out.1.size
decreasing_by
  all_goals simp only [ByteArray.size_push, copyBack_size]
  all_goals omega

set_option maxRecDepth 4000 in
/-- The twin computes exactly `codes`. -/
theorem codesW_fst (input : ByteArray) (kind : LimitKind) (limit : Nat) (lit dist : Huffman) (out : Out limit)
    (pos : Nat) : (codesW input kind limit lit dist out pos).1 = codes input kind limit lit dist out pos := by
  rw [codesW.eq_def, codes.eq_def]
  dsimp only
  rw [decodeSymW_fst]
  rcases decodeSym input lit pos with e | ⟨sym, p1⟩
  · rfl
  · dsimp only
    split
    · split
      · exact codesW_fst ..
      · rfl
    · split
      · rfl
      · split
        · rfl
        · rcases readBits input p1 (lenExtra[sym - 257]?.getD 0) with e | ⟨le, p2⟩
          · rfl
          · dsimp only
            rw [decodeSymW_fst]
            rcases decodeSym input dist p2 with e | ⟨ds, p3⟩
            · rfl
            · dsimp only
              split
              · rfl
              · rcases readBits input p3 (distExtra[ds]?.getD 0) with e | ⟨de, p4⟩
                · rfl
                · dsimp only
                  split
                  · split
                    · exact codesW_fst ..
                    · rfl
                  · rfl
termination_by limit - out.1.size
decreasing_by
  all_goals simp only [ByteArray.size_push, copyBack_size]
  all_goals omega

/-- The potential left after a successful block-level call: `420` per unread input bit plus
`2` per byte of output still allowed; `0` after an error. -/
def postW (N limit : Nat) : Except Error (Out limit × Nat) → Nat
  | .ok (o, p) => 420 * (N - p) + 2 * (limit - o.1.size)
  | .error _ => 0

set_option maxRecDepth 4000 in
/-- **Work of the literal/length loop**: the steps of `codesW` plus the potential left
afterwards are at most the potential before plus `33`. -/
theorem codesW_bound (input : ByteArray) (kind : LimitKind) (limit : Nat) (lit dist : Huffman) (out : Out limit)
    (pos : Nat) :
    (codesW input kind limit lit dist out pos).2 +
        postW (input.size * 8) limit (codesW input kind limit lit dist out pos).1 ≤
      420 * (input.size * 8 - pos) + 2 * (limit - out.1.size) + 33 := by
  rw [codesW.eq_def]
  dsimp only
  have hk1 := decodeSymW_snd_le input lit pos
  have hok1 := @decodeSymW_ok input lit pos
  generalize decodeSymW input lit pos = q1 at hk1 hok1 ⊢
  rcases q1 with ⟨_ | ⟨sym, p1⟩, k1⟩
  · simp only [postW]; omega
  · obtain ⟨e1, e2, e3⟩ := hok1 rfl
    dsimp only at hk1 e1 ⊢
    split
    · split
      · rename_i h
        have ih := codesW_bound input kind limit lit dist
          ⟨out.1.push sym.toUInt8, by simp [ByteArray.size_push]; omega⟩ p1
        simp only [ByteArray.size_push] at ih; dsimp only
        omega
      · simp only [postW]; omega
    · split
      · simp only [postW]; omega
      · split
        · simp only [postW]; omega
        · have hb2 := @readBits_ok input p1 (lenExtra[sym - 257]?.getD 0)
          generalize readBits input p1 (lenExtra[sym - 257]?.getD 0) = rb at hb2 ⊢
          rcases rb with _ | ⟨le, p2⟩
          · simp only [postW]; omega
          · obtain ⟨f1, f2⟩ := hb2 rfl
            dsimp only
            have hk3 := decodeSymW_snd_le input dist p2
            have hok3 := @decodeSymW_ok input dist p2
            generalize decodeSymW input dist p2 = q3 at hk3 hok3 ⊢
            rcases q3 with ⟨_ | ⟨ds, p3⟩, k3⟩
            · simp only [postW]; omega
            · obtain ⟨g1, g2, g3⟩ := hok3 rfl
              dsimp only at hk3 g1 ⊢
              split
              · simp only [postW]; omega
              · have hb4 := @readBits_ok input p3 (distExtra[ds]?.getD 0)
                generalize readBits input p3 (distExtra[ds]?.getD 0) = rb4 at hb4 ⊢
                rcases rb4 with _ | ⟨de, p4⟩
                · simp only [postW]; omega
                · obtain ⟨h1, h2⟩ := hb4 rfl
                  dsimp only
                  split
                  · split
                    · rename_i hd hl
                      have ih := codesW_bound input kind limit lit dist
                        ⟨copyBack (distBase[ds]?.getD 0 + de) hd.1 (lenBase[sym - 257]?.getD 0 + le) out.1 hd.2,
                          by rw [copyBack_size]; omega⟩ p4
                      simp only [copyBack_size] at ih; dsimp only
                      omega
                    · simp only [postW]; omega
                  · simp only [postW]; omega
termination_by limit - out.1.size
decreasing_by
  all_goals simp only [ByteArray.size_push, copyBack_size]
  all_goals omega

/-! ## Stored blocks -/

/-- Counted twin of `stored`: one step, plus one per byte copied. -/
def storedW (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    Except Error (Out limit × Nat) × Nat :=
  let byte := (pos + 7) / 8
  if h : byte + 4 ≤ input.size then
    let len := input[byte].toNat ||| (input[byte + 1].toNat <<< 8)
    let nlen := input[byte + 2].toNat ||| (input[byte + 3].toNat <<< 8)
    if len + nlen != 65535 then
      (.error (.malformed "inflate" byte "invalid stored block lengths"), 1)
    else if input.size < byte + 4 + len then (.error (truncated ((byte + 4) * 8)), 1)
    else if hl : out.1.size + len ≤ limit then
      let chunk := input.extract (byte + 4) (byte + 4 + len)
      (.ok (⟨out.1 ++ chunk, by
          simp only [ByteArray.size_append, chunk, ByteArray.size_extract]; omega⟩,
        (byte + 4 + len) * 8), 1 + len)
    else (.error (limitErr kind (out.1.size + len) limit), 1)
  else (.error (truncated pos), 1)

/-- The twin computes exactly `stored`. -/
theorem storedW_fst (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    (storedW input kind limit out pos).1 = stored input kind limit out pos := by
  unfold storedW stored
  dsimp only
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl

/-- **Work of a stored block**: at most the potential before plus `1`. -/
theorem storedW_bound (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    (storedW input kind limit out pos).2 + postW (input.size * 8) limit (storedW input kind limit out pos).1 ≤
      420 * (input.size * 8 - pos) + 2 * (limit - out.1.size) + 1 := by
  unfold storedW
  dsimp only
  split
  · split
    · simp only [postW]; omega
    · split
      · simp only [postW]; omega
      · split
        · simp only [postW, ByteArray.size_append, ByteArray.size_extract]; omega
        · simp only [postW]; omega
  · simp only [postW]; omega

/-! ## Dynamic block headers -/

/-- Counted twin of `readLengths`: one step per iteration, the bit steps of the symbol
decode, one step per `readBits`, and `n` steps per repeat of length `n`. -/
def readLengthsW (input : ByteArray) (cl : Huffman) (total : Nat) (acc : Array Nat)
    (pos : Nat) : Except Error (Array Nat × Nat) × Nat :=
  if _hdone : total ≤ acc.size then (.ok (acc, pos), 0)
  else
    let q1 := decodeSymW input cl pos
    match q1.1 with
    | .error e => (.error e, 1 + q1.2)
    | .ok (sym, p1) =>
      if sym < 16 then
        let r := readLengthsW input cl total (acc.push sym) p1
        (r.1, 1 + q1.2 + r.2)
      else
        let r : Except Error (Nat × Nat × Nat) :=
          if sym == 16 then
            match acc.back? with
            | none => .error (.malformed "inflate" (pos / 8) "invalid bit length repeat")
            | some prev => (readBits input p1 2).map fun (e, p) => (prev, 3 + e, p)
          else if sym == 17 then (readBits input p1 3).map fun (e, p) => (0, 3 + e, p)
          else (readBits input p1 7).map fun (e, p) => (0, 11 + e, p)
        match r with
        | .error e => (.error e, 2 + q1.2)
        | .ok (v, n, p2) =>
          if h : 0 < n ∧ acc.size + n ≤ total then
            let r' := readLengthsW input cl total (acc ++ Array.replicate n v) p2
            (r'.1, 2 + q1.2 + n + r'.2)
          else (.error (.malformed "inflate" (pos / 8) "invalid bit length repeat"), 2 + q1.2)
termination_by total - acc.size
decreasing_by
  all_goals simp only [Array.size_push, Array.size_append, Array.size_replicate]
  all_goals omega

/-- The twin computes exactly `readLengths`. -/
theorem readLengthsW_fst (input : ByteArray) (cl : Huffman) (total : Nat) (acc : Array Nat)
    (pos : Nat) : (readLengthsW input cl total acc pos).1 = readLengths input cl total acc pos := by
  rw [readLengthsW.eq_def, readLengths.eq_def]
  split
  · rfl
  · dsimp only
    rw [decodeSymW_fst]
    rcases decodeSym input cl pos with e | ⟨sym, p1⟩
    · rfl
    · dsimp only
      split
      · exact readLengthsW_fst ..
      · by_cases h16 : (sym == 16) = true
        · simp only [h16, ↓reduceIte]
          rcases acc.back? with _ | prev
          · rfl
          · rcases readBits input p1 2 with _ | ⟨x, p2⟩
            · rfl
            · dsimp only [Except.map]
              split
              · exact readLengthsW_fst ..
              · rfl
        · simp only [h16, ↓reduceIte, Bool.false_eq_true]
          by_cases h17 : (sym == 17) = true
          · simp only [h17, ↓reduceIte]
            rcases readBits input p1 3 with _ | ⟨x, p2⟩
            · rfl
            · dsimp only [Except.map]
              split
              · exact readLengthsW_fst ..
              · rfl
          · simp only [h17, ↓reduceIte, Bool.false_eq_true]
            rcases readBits input p1 7 with _ | ⟨x, p2⟩
            · rfl
            · dsimp only [Except.map]
              split
              · exact readLengthsW_fst ..
              · rfl
termination_by total - acc.size
decreasing_by
  all_goals simp only [Array.size_push, Array.size_append, Array.size_replicate]
  all_goals omega

/-- The potential left after a successful `readLengths`: `420` per unread input bit. -/
def postL (N : Nat) : Except Error (Array Nat × Nat) → Nat
  | .ok (_, p) => 420 * (N - p)
  | .error _ => 0

/-- **Work of the code-length loop**: the steps plus the potential left are at most `420` per
input bit, plus one per code length still to read, plus `17`. -/
theorem readLengthsW_bound (input : ByteArray) (cl : Huffman) (total : Nat) (acc : Array Nat)
    (pos : Nat) :
    (readLengthsW input cl total acc pos).2 +
        postL (input.size * 8) (readLengthsW input cl total acc pos).1 ≤
      420 * (input.size * 8 - pos) + (total - acc.size) + 17 := by
  rw [readLengthsW.eq_def]
  split
  · simp only [postL]; omega
  · dsimp only
    have hk1 := decodeSymW_snd_le input cl pos
    have hok1 := @decodeSymW_ok input cl pos
    generalize decodeSymW input cl pos = q1 at hk1 hok1 ⊢
    rcases q1 with ⟨_ | ⟨sym, p1⟩, k1⟩
    · simp only [postL]; omega
    · obtain ⟨e1, e2, e3⟩ := hok1 rfl
      dsimp only at hk1 e1 ⊢
      split
      · have ih := readLengthsW_bound input cl total (acc.push sym) p1
        simp only [Array.size_push] at ih; dsimp only
        omega
      · -- In every repeat case, `r = .ok (v, n, p2)` implies `p1 < p2 ≤ N`.
        have key : ∀ (r : Except Error (Nat × Nat × Nat)),
            (∀ v n p2, r = .ok (v, n, p2) → p1 < p2 ∧ p2 ≤ input.size * 8) →
            (match r with
              | .error e => ((.error e : Except Error (Array Nat × Nat)), 2 + k1)
              | .ok (v, n, p2) =>
                if h : 0 < n ∧ acc.size + n ≤ total then
                  let r' := readLengthsW input cl total (acc ++ Array.replicate n v) p2
                  (r'.1, 2 + k1 + n + r'.2)
                else (.error (.malformed "inflate" (pos / 8) "invalid bit length repeat"), 2 + k1)).2 +
              postL (input.size * 8) (match r with
              | .error e => ((.error e : Except Error (Array Nat × Nat)), 2 + k1)
              | .ok (v, n, p2) =>
                if h : 0 < n ∧ acc.size + n ≤ total then
                  let r' := readLengthsW input cl total (acc ++ Array.replicate n v) p2
                  (r'.1, 2 + k1 + n + r'.2)
                else (.error (.malformed "inflate" (pos / 8) "invalid bit length repeat"), 2 + k1)).1 ≤
              420 * (input.size * 8 - pos) + (total - acc.size) + 17 := by
          intro r hr
          rcases r with _ | ⟨v, n, p2⟩
          · simp only [postL]; omega
          · obtain ⟨f1, f2⟩ := hr v n p2 rfl
            dsimp only
            split
            · have ih := readLengthsW_bound input cl total (acc ++ Array.replicate n v) p2
              simp only [Array.size_append, Array.size_replicate] at ih; dsimp only
              omega
            · simp only [postL]; omega
        apply key
        intro v n p2 hr
        by_cases h16 : (sym == 16) = true
        · simp only [h16, ↓reduceIte] at hr
          split at hr
          · cases hr
          · rcases hb : readBits input p1 2 with _ | ⟨x, p⟩ <;> rw [hb] at hr
            · simp [Except.map] at hr
            · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              have := readBits_ok hb; omega
        · simp only [h16, ↓reduceIte, Bool.false_eq_true] at hr
          by_cases h17 : (sym == 17) = true
          · simp only [h17, ↓reduceIte] at hr
            rcases hb : readBits input p1 3 with _ | ⟨x, p⟩ <;> rw [hb] at hr
            · simp [Except.map] at hr
            · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              have := readBits_ok hb; omega
          · simp only [h17, ↓reduceIte, Bool.false_eq_true] at hr
            rcases hb : readBits input p1 7 with _ | ⟨x, p⟩ <;> rw [hb] at hr
            · simp [Except.map] at hr
            · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              have := readBits_ok hb; omega
termination_by total - acc.size
decreasing_by
  all_goals simp only [Array.size_push, Array.size_append, Array.size_replicate]
  all_goals omega

/-- `readClLengths` keeps the array size and reads exactly 3 bits per listed symbol. -/
theorem readClLengths_ok (input : ByteArray) (l : List Nat) (acc : Array Nat) (p : Nat)
    {cll : Array Nat} {p' : Nat} (hp : p ≤ input.size * 8)
    (h : readClLengths input l acc p = .ok (cll, p')) :
    cll.size = acc.size ∧ p' = p + 3 * l.length ∧ p' ≤ input.size * 8 := by
  induction l generalizing acc p with
  | nil =>
    simp only [readClLengths, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hp⟩
  | cons s ss ih =>
    rw [readClLengths] at h
    rcases hb : readBits input p 3 with e | ⟨v, q⟩ <;> rw [hb] at h
    · cases h
    · obtain ⟨hq1, hq2⟩ := readBits_ok hb
      dsimp only at h
      obtain ⟨g1, g2, g3⟩ := ih _ _ hq2 h
      simp only [Array.size_setIfInBounds] at g1
      simp only [List.length_cons]
      omega

/-- Cost charged for one `build` over `n` code lengths: the `any` check, the counting fold,
`leftOver` and `offsets` (15 steps each), the symbol table and the sorting fold. A model,
not a mechanised count: `build` is straight-line code made of folds over arrays of size `n`
(at most 286 here) and loops of 15 or 16 steps. -/
def buildCost (n : Nat) : Nat := 4 * n + 64

/-- Cost charged for one 9-bit lookup table (`Flate.mkTable`): 512 entries, each at most 9 bit
steps of `decodeGoB` plus one store. A model, like `buildCost`; charged for the dynamic
literal/length and distance codes (the code-length code is built without a table). -/
def tableCost : Nat := 5120

/-- Counted twin of `readDynamic`: one step per `readBits` (three header fields, one per
code-length code length), `buildCost` per table built, and the steps of `readLengthsW`. -/
def readDynamicW (input : ByteArray) (pos : Nat) :
    Except Error (Huffman × Huffman × Nat) × Nat :=
  match readBits input pos 5 with
  | .error e => (.error e, 1)
  | .ok (hlit, p1) =>
  match readBits input p1 5 with
  | .error e => (.error e, 2)
  | .ok (hdist, p2) =>
  match readBits input p2 4 with
  | .error e => (.error e, 3)
  | .ok (hclen, p3) =>
  if 286 < hlit + 257 ∨ 30 < hdist + 1 then
    (.error (.malformed "inflate" (pos / 8) "too many length or distance symbols"), 3)
  else
  let c1 := 3 + (clOrder.take (hclen + 4)).length
  match readClLengths input (clOrder.take (hclen + 4)) (Array.replicate 19 0) p3 with
  | .error e => (.error e, c1)
  | .ok (cll, p4) =>
  let c2 := c1 + buildCost cll.size
  match build .codeLengths cll with
  | .error _ => (.error (.malformed "inflate" (p3 / 8) "invalid code lengths set"), c2)
  | .ok cl =>
  let q := readLengthsW input cl (hlit + 257 + (hdist + 1)) #[] p4
  match q.1 with
  | .error e => (.error e, c2 + q.2)
  | .ok (lens, p5) =>
  if lens[256]?.getD 0 == 0 then
    (.error (.malformed "inflate" (p4 / 8) "invalid code -- missing end-of-block"), c2 + q.2)
  else
  let c3 := c2 + q.2 + buildCost (lens.extract 0 (hlit + 257)).size + tableCost
  match build .litOrDist (lens.extract 0 (hlit + 257)) with
  | .error _ => (.error (.malformed "inflate" (p4 / 8) "invalid literal/lengths set"), c3)
  | .ok lit =>
  let c4 := c3 + buildCost (lens.extract (hlit + 257) (hlit + 257 + (hdist + 1))).size + tableCost
  match build .litOrDist (lens.extract (hlit + 257) (hlit + 257 + (hdist + 1))) with
  | .error _ => (.error (.malformed "inflate" (p4 / 8) "invalid distances set"), c4)
  | .ok dist => (.ok (lit, dist, p5), c4)

/-- The twin computes exactly `readDynamic`. -/
theorem readDynamicW_fst (input : ByteArray) (pos : Nat) :
    (readDynamicW input pos).1 = readDynamic input pos := by
  unfold readDynamicW readDynamic
  simp only [bind, Except.bind]
  rcases readBits input pos 5 with e | ⟨hlit, p1⟩
  · rfl
  dsimp only
  rcases readBits input p1 5 with e | ⟨hdist, p2⟩
  · rfl
  dsimp only
  rcases readBits input p2 4 with e | ⟨hclen, p3⟩
  · rfl
  dsimp only
  split
  · rfl
  rcases readClLengths input (clOrder.take (hclen + 4)) (Array.replicate 19 0) p3 with
    e | ⟨cll, p4⟩
  · rfl
  dsimp only
  rcases build .codeLengths cll with e | cl
  · rfl
  dsimp only [Except.mapError]
  rw [readLengthsW_fst]
  rcases readLengths input cl (hlit + 257 + (hdist + 1)) #[] p4 with e | ⟨lens, p5⟩
  · rfl
  dsimp only
  split
  · rfl
  rcases build .litOrDist (lens.extract 0 (hlit + 257)) with e | lit
  · rfl
  dsimp only [Except.mapError]
  rcases build .litOrDist (lens.extract (hlit + 257) (hlit + 257 + (hdist + 1))) with e | dist
  · rfl
  rfl

/-- The potential left after a successful dynamic header: `420` per unread input bit, plus a
bonus of `420 · 26` for the at least 26 header bits (HLIT, HDIST, HCLEN and at least four
3-bit code-length code lengths) that were read. -/
def postD (N : Nat) : Except Error (Huffman × Huffman × Nat) → Nat
  | .ok (_, _, p) => 420 * (N - p) + 420 * 26
  | .error _ => 0

/-- Between 4 and 19 code-length code lengths are read. -/
theorem clOrder_take_length (n : Nat) : 4 ≤ (clOrder.take (n + 4)).length ∧
    (clOrder.take (n + 4)).length ≤ 19 := by
  simp only [List.length_take, clOrder, List.length_cons, List.length_nil]
  omega

/-- **Work of a dynamic header**: steps plus the potential left are at most the potential
before plus `12127` (= 3 + 19 + `buildCost 19` + 316 + 17 + `buildCost 286` + `buildCost 30` +
2 · `tableCost`). -/
theorem readDynamicW_bound (input : ByteArray) (pos : Nat) :
    (readDynamicW input pos).2 + postD (input.size * 8) (readDynamicW input pos).1 ≤
      420 * (input.size * 8 - pos) + 12127 := by
  unfold readDynamicW
  rcases hb1 : readBits input pos 5 with e | ⟨hlit, p1⟩
  · simp only [postD]; omega
  obtain ⟨a1, a2⟩ := readBits_ok hb1
  dsimp only
  rcases hb2 : readBits input p1 5 with e | ⟨hdist, p2⟩
  · simp only [postD]; omega
  obtain ⟨b1, b2⟩ := readBits_ok hb2
  dsimp only
  rcases hb3 : readBits input p2 4 with e | ⟨hclen, p3⟩
  · simp only [postD]; omega
  obtain ⟨c1, c2⟩ := readBits_ok hb3
  dsimp only
  split
  · simp only [postD]; omega
  rename_i hsym
  have hord := clOrder_take_length hclen
  rcases hcl : readClLengths input (clOrder.take (hclen + 4)) (Array.replicate 19 0) p3 with
    e | ⟨cll, p4⟩
  · simp only [postD]; omega
  obtain ⟨d1, d2, d3⟩ := readClLengths_ok input _ _ p3 c2 hcl
  simp only [Array.size_replicate] at d1
  dsimp only
  rw [d1]
  rcases build .codeLengths cll with e | cl
  · simp only [postD, buildCost]; omega
  dsimp only
  have hL := readLengthsW_bound input cl (hlit + 257 + (hdist + 1)) #[] p4
  generalize readLengthsW input cl (hlit + 257 + (hdist + 1)) #[] p4 = q at hL ⊢
  rcases q with ⟨_ | ⟨lens, p5⟩, k⟩
  · simp only [postD, buildCost]; simp only [postL, List.size_toArray, List.length_nil] at hL
    omega
  simp only [postL, List.size_toArray, List.length_nil] at hL
  dsimp only
  have hx1 : (lens.extract 0 (hlit + 257)).size ≤ 286 := by
    simp only [Array.size_extract]; omega
  have hx2 : (lens.extract (hlit + 257) (hlit + 257 + (hdist + 1))).size ≤ 30 := by
    simp only [Array.size_extract]; omega
  split
  · simp only [postD, buildCost]; omega
  rcases build .litOrDist (lens.extract 0 (hlit + 257)) with e | lit
  · simp only [postD, buildCost, tableCost]; omega
  dsimp only
  rcases build .litOrDist (lens.extract (hlit + 257) (hlit + 257 + (hdist + 1))) with e | dist
  · simp only [postD, buildCost, tableCost]; omega
  simp only [postD, buildCost, tableCost]
  omega

/-! ## The block loop and the entry points -/

/-- Counted twin of the body of one `blocks` iteration (after the 3-bit header). -/
def blockBodyW (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos p1 btype : Nat) :
    Except Error (Out limit × Nat) × Nat :=
  if btype == 0 then storedW input kind limit out p1
  else if btype == 1 then codesW input kind limit fixedLit fixedDist out p1
  else if btype == 2 then
    let q := readDynamicW input p1
    match q.1 with
    | .error e => (.error e, q.2)
    | .ok (lit, dist, p2) =>
      let c := codesW input kind limit lit dist out p2
      (c.1, q.2 + c.2)
  else (.error (.malformed "inflate" (pos / 8) "invalid block type"), 0)

/-- Counted twin of `blocks`: two steps per block (iteration and header read) plus the steps
of the block body. The fixed codes `fixedLit`/`fixedDist` are global constants, built once,
and cost nothing per block. -/
def blocksW (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    Except Error (Out limit × Nat) × Nat :=
  match readBits input pos 3 with
  | .error e => (.error e, 1)
  | .ok (hdr, p1) =>
    let final := hdr &&& 1
    let r := blockBodyW input kind limit out pos p1 (hdr >>> 1)
    match r.1 with
    | .error e => (.error e, 2 + r.2)
    | .ok (out', p') =>
      if final == 1 then (.ok (out', p'), 2 + r.2)
      else if _h : pos < p' ∧ p' ≤ input.size * 8 then
        let q := blocksW input kind limit out' p'
        (q.1, 2 + r.2 + q.2)
      else (.error (.malformed "inflate" (pos / 8) "internal: no progress"), 2 + r.2)
termination_by input.size * 8 - pos

/-- The block-body twin computes exactly the body of `blocks`. -/
theorem blockBodyW_fst (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos p1 btype : Nat) :
    (blockBodyW input kind limit out pos p1 btype).1 =
      (if btype == 0 then stored input kind limit out p1
      else if btype == 1 then codes input kind limit fixedLit fixedDist out p1
      else if btype == 2 then
        match readDynamic input p1 with
        | .error e => .error e
        | .ok (lit, dist, p2) => codes input kind limit lit dist out p2
      else .error (.malformed "inflate" (pos / 8) "invalid block type")) := by
  unfold blockBodyW
  split
  · exact storedW_fst ..
  split
  · exact codesW_fst ..
  split
  · dsimp only
    rw [readDynamicW_fst]
    rcases readDynamic input p1 with e | ⟨lit, dist, p2⟩
    · rfl
    · exact codesW_fst ..
  · rfl

/-- The twin computes exactly `blocks`. -/
theorem blocksW_fst (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    (blocksW input kind limit out pos).1 = blocks input kind limit out pos := by
  rw [blocksW.eq_def, blocks.eq_def]
  rcases readBits input pos 3 with e | ⟨hdr, p1⟩
  · rfl
  dsimp only
  rw [blockBodyW_fst]
  generalize (if hdr >>> 1 == 0 then stored input kind limit out p1 else _) = r
  rcases r with e | ⟨out', p'⟩
  · rfl
  dsimp only
  split
  · rfl
  split
  · exact blocksW_fst ..
  · rfl
termination_by input.size * 8 - pos

/-- `k` on success, `0` on error. -/
def okExtra {α : Type} (k : Nat) : Except Error α → Nat
  | .ok _ => k
  | .error _ => 0

set_option maxRecDepth 200000 in
/-- **Work of one block body**: at most the potential before plus `12160`; a successful body
leaves `10920` of that unspent (so it costs at most `1240` beyond the bits and bytes it
consumes). The dynamic case pays for its tables with the bonus of `readDynamicW_bound`. -/
theorem blockBodyW_bound (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit)
    (pos p1 btype : Nat) :
    (blockBodyW input kind limit out pos p1 btype).2 +
        postW (input.size * 8) limit (blockBodyW input kind limit out pos p1 btype).1 +
        okExtra 10920 (blockBodyW input kind limit out pos p1 btype).1 ≤
      420 * (input.size * 8 - p1) + 2 * (limit - out.1.size) + 12160 := by
  unfold blockBodyW
  split
  · have h := storedW_bound input kind limit out p1
    generalize storedW input kind limit out p1 = r at h ⊢
    rcases r with ⟨_ | _, k⟩ <;> simp only [okExtra] at h ⊢ <;> omega
  split
  · have h := codesW_bound input kind limit fixedLit fixedDist out p1
    generalize codesW input kind limit fixedLit fixedDist out p1 = r at h ⊢
    rcases r with ⟨_ | _, k⟩ <;> simp only [okExtra] at h ⊢ <;> omega
  split
  · have hD := readDynamicW_bound input p1
    generalize readDynamicW input p1 = q at hD ⊢
    rcases q with ⟨_ | ⟨lit, dist, p2⟩, kD⟩
    · simp only [postD] at hD; simp only [postW, okExtra]; omega
    · simp only [postD] at hD
      dsimp only
      have h := codesW_bound input kind limit lit dist out p2
      generalize codesW input kind limit lit dist out p2 = r at h ⊢
      rcases r with ⟨_ | _, k⟩ <;> simp only [okExtra] at h ⊢ <;> omega
  · simp only [postW, okExtra]; omega

/-- **Work of the block loop**: steps plus the potential left are at most `420` per unread
input bit, plus `2` per byte of output still allowed, plus `12162`. -/
theorem blocksW_bound (input : ByteArray) (kind : LimitKind) (limit : Nat) (out : Out limit) (pos : Nat) :
    (blocksW input kind limit out pos).2 + postW (input.size * 8) limit (blocksW input kind limit out pos).1 ≤
      420 * (input.size * 8 - pos) + 2 * (limit - out.1.size) + 12162 := by
  rw [blocksW.eq_def]
  rcases hb : readBits input pos 3 with e | ⟨hdr, p1⟩
  · simp only [postW]; omega
  obtain ⟨a1, a2⟩ := readBits_ok hb
  dsimp only
  have hB := blockBodyW_bound input kind limit out pos p1 (hdr >>> 1)
  generalize blockBodyW input kind limit out pos p1 (hdr >>> 1) = r at hB ⊢
  rcases r with ⟨_ | ⟨out', p'⟩, k⟩
  · simp only [postW, okExtra] at hB ⊢; omega
  simp only [postW, okExtra] at hB
  dsimp only
  split
  · simp only [postW]; omega
  split
  · rename_i hp
    have ih := blocksW_bound input kind limit out' p'
    dsimp only
    omega
  · simp only [postW]; omega
termination_by input.size * 8 - pos

/-- Counted twin of `inflateAt`. -/
def inflateAtW (kind : LimitKind) (limit : Nat) (input : ByteArray) (pos : Nat) :
    Except Error (Out limit × Nat) × Nat :=
  blocksW input kind limit ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ pos

/-- The twin computes exactly `inflateAt`. -/
theorem inflateAtW_fst (kind : LimitKind) (limit : Nat) (input : ByteArray) (pos : Nat) :
    (inflateAtW kind limit input pos).1 = inflateAt kind limit input pos :=
  blocksW_fst ..

/-- **Work bound for raw inflate (S-6)**, any outcome: at most `420` steps per input bit from
`pos`, plus `2` per byte of the output limit, plus `12162`. -/
theorem inflateAtW_steps_le (kind : LimitKind) (limit : Nat) (input : ByteArray) (pos : Nat) :
    (inflateAtW kind limit input pos).2 ≤ 420 * (input.size * 8 - pos) + 2 * limit + 12162 := by
  have h := blocksW_bound input kind limit ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ pos
  simp only [ByteArray.size_empty] at h
  unfold inflateAtW
  omega

/-- **Work bound for raw inflate (S-6)**, on success: at most `420` steps per input bit
consumed, plus `2` per output byte produced, plus `12162`. -/
theorem inflateAtW_steps_le_of_ok {kind : LimitKind} {limit : Nat} {input : ByteArray} {pos p : Nat}
    {out : Out limit} (h : (inflateAtW kind limit input pos).1 = .ok (out, p)) :
    (inflateAtW kind limit input pos).2 + 420 * (input.size * 8 - p) ≤
      420 * (input.size * 8 - pos) + 2 * out.1.size + 12162 := by
  have hb := blocksW_bound input kind limit ⟨ByteArray.empty, by simp [ByteArray.size_empty]⟩ pos
  simp only [ByteArray.size_empty] at hb
  unfold inflateAtW at h ⊢
  rw [h] at hb
  simp only [postW] at hb
  have := out.2
  omega

/-- Counted twin of `inflate`. -/
def inflateW (kind : LimitKind) (limit : Nat) (input : ByteArray) : Except Error ByteArray × Nat :=
  let q := inflateAtW kind limit input 0
  (q.1.map (·.1.1), q.2)

/-- The twin computes exactly `inflate`. -/
theorem inflateW_fst (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (inflateW kind limit input).1 = inflate kind limit input := by
  simp only [inflateW, inflate, inflateAtW_fst]

/-- **Work bound for raw inflate (S-6)**: at most `3360` steps per input byte, plus `2` per byte
of the output limit, plus `12162`. -/
theorem inflateW_steps_le (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (inflateW kind limit input).2 ≤ 3360 * input.size + 2 * limit + 12162 := by
  have := inflateAtW_steps_le kind limit input 0
  simp only [inflateW]
  omega

/-- Counted twin of `zlibDecodeOut`: one step for the header, the steps of `inflateAtW`, and
one step per output byte for the Adler-32 check. -/
def zlibDecodeOutW (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    Result (Out limit) × Nat :=
  if h : 2 ≤ input.size then
    let cmf := input[0].toNat
    let flg := input[1].toNat
    if cmf &&& 15 != 8 then (.error (.malformed "zlib" 0 "unknown compression method"), 1)
    else if 7 < cmf >>> 4 then (.error (.malformed "zlib" 0 "invalid window size"), 1)
    else if (cmf * 256 + flg) % 31 != 0 then
      (.error (.malformed "zlib" 1 "incorrect header check"), 1)
    else if flg &&& 32 != 0 then (.error (.unsupported "zlib: preset dictionary (FDICT)"), 1)
    else
      let q := inflateAtW kind limit input 16
      match q.1 with
      | .error e => (.error e, 1 + q.2)
      | .ok (out, p) =>
        let i := (p + 7) / 8
        if hi : i + 4 ≤ input.size then
          let stored := (input[i].toNat <<< 24) ||| (input[i + 1].toNat <<< 16) |||
            (input[i + 2].toNat <<< 8) ||| input[i + 3].toNat
          if stored == Checksum.adler32 out.1 then (.ok out, 1 + q.2 + out.1.size)
          else (.error (.malformed "zlib" i "incorrect data check"), 1 + q.2 + out.1.size)
        else (.error (.malformed "zlib" i "missing Adler-32 trailer"), 1 + q.2)
  else (.error (.malformed "zlib" 0 "truncated header"), 1)

/-- The twin computes exactly `zlibDecodeOut`. -/
theorem zlibDecodeOutW_fst (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (zlibDecodeOutW kind limit input).1 = zlibDecodeOut kind limit input := by
  unfold zlibDecodeOutW zlibDecodeOut
  split
  · dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rw [inflateAtW_fst]
    rcases inflateAt kind limit input 16 with e | ⟨out, p⟩
    · rfl
    dsimp only
    split
    · split <;> rfl
    · rfl
  · rfl

/-- Steps of `zlibDecodeOutW` in terms of the inflate steps: on success at most one more
plus the output size, and in every case at most one more plus the limit. -/
theorem zlibDecodeOutW_snd (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (zlibDecodeOutW kind limit input).2 ≤ 1 + (inflateAtW kind limit input 16).2 + limit ∧
      ∀ out, (zlibDecodeOutW kind limit input).1 = .ok out →
        ∃ p, (inflateAtW kind limit input 16).1 = .ok (out, p) ∧
          (zlibDecodeOutW kind limit input).2 ≤
            1 + (inflateAtW kind limit input 16).2 + out.1.size := by
  unfold zlibDecodeOutW
  split
  · dsimp only
    split
    · simp; omega
    split
    · simp; omega
    split
    · simp; omega
    split
    · simp; omega
    rcases hq : (inflateAtW kind limit input 16).1 with e | ⟨out, p⟩
    · simp
    dsimp only
    have := out.2
    split
    · split
      · refine ⟨by omega, ?_⟩
        intro o ho
        simp only [Except.ok.injEq] at ho
        subst ho
        exact ⟨p, rfl, by omega⟩
      · refine ⟨by omega, ?_⟩
        intro o ho
        cases ho
    · refine ⟨by omega, ?_⟩
      intro o ho
      cases ho
  · simp; omega

/-- Counted twin of `zlibDecode`. -/
def zlibDecodeW (kind : LimitKind) (limit : Nat) (input : ByteArray) : Result ByteArray × Nat :=
  let q := zlibDecodeOutW kind limit input
  (q.1.map (·.1), q.2)

/-- The twin computes exactly `zlibDecode`. -/
theorem zlibDecodeW_fst (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (zlibDecodeW kind limit input).1 = zlibDecode kind limit input := by
  simp only [zlibDecodeW, zlibDecode, zlibDecodeOutW_fst]

/-- **Work bound for zlib decoding (S-6)**, any outcome (success, malformed input, or limit
exceeded): at most `3360` steps per input byte, plus `3` per byte of the output limit, plus
`12163`. -/
theorem zlibDecodeW_steps_le (kind : LimitKind) (limit : Nat) (input : ByteArray) :
    (zlibDecodeW kind limit input).2 ≤ 3360 * input.size + 3 * limit + 12163 := by
  have h1 := (zlibDecodeOutW_snd kind limit input).1
  have h2 := inflateAtW_steps_le kind limit input 16
  simp only [zlibDecodeW]
  omega

/-- **Work bound for zlib decoding (S-6)**, on success: at most `3360` steps per input byte,
plus `3` per output byte, plus `12163`: linear in input plus output. -/
theorem zlibDecodeW_steps_le_of_ok {kind : LimitKind} {limit : Nat} {input out : ByteArray}
    (h : (zlibDecodeW kind limit input).1 = .ok out) :
    (zlibDecodeW kind limit input).2 ≤ 3360 * input.size + 3 * out.size + 12163 := by
  simp only [zlibDecodeW] at h ⊢
  rcases hz : (zlibDecodeOutW kind limit input).1 with e | o
  · rw [hz] at h; cases h
  · rw [hz] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨p, hp, hle⟩ := (zlibDecodeOutW_snd kind limit input).2 o hz
    have := inflateAtW_steps_le_of_ok hp
    omega

end Inflate
end LeanGtk
