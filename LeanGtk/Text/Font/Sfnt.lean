import LeanGtk.Core.Error

/-!
# SFNT directory and TrueType headers (Plan.md §3.7, §4.4 T-5)

Bounded reads, table lookup, slicing and their proofs are ported from safe-pdf
`SafePdf/Core/Font/TrueType.lean` at `c5e694d63eff613103037b9c273ecb072ad8a8ba`.
The input size is checked before parsing. The directory validates every table range,
including tables the current consumer does not use. Later parsers receive a slice whose
size is exactly the directory length, so relative reads cannot borrow another table's bytes.
-/

namespace LeanGtk.Sfnt

/-! ## Bounded reads (big-endian) -/

/-- The byte at `i`, as a `Nat`. -/
def u8At (b : ByteArray) (i : Nat) : Option Nat := b[i]?.map (·.toNat)

/-- The big-endian `uint16` at `i`, built with `UInt16` arithmetic. -/
def u16At (b : ByteArray) (i : Nat) : Option Nat :=
  if h : i + 1 < b.size then
    some ((b[i]'(by omega)).toUInt16 <<< 8 ||| (b[i + 1]'h).toUInt16).toNat
  else none

/-- The big-endian `uint32` at `i`, built with `UInt32` arithmetic. -/
def u32At (b : ByteArray) (i : Nat) : Option Nat :=
  if h : i + 3 < b.size then
    some (((b[i]'(by omega)).toUInt32 <<< 24 ||| (b[i + 1]'(by omega)).toUInt32 <<< 16 |||
      (b[i + 2]'(by omega)).toUInt32 <<< 8 ||| (b[i + 3]'h).toUInt32).toNat)
  else none

/-- Two's-complement value of a 16-bit unsigned value. -/
def toI16 (v : Nat) : Int := if v < 32768 then (v : Int) else (v : Int) - 65536

/-- Two's-complement value of an 8-bit unsigned value. -/
def toI8 (v : Nat) : Int := if v < 128 then (v : Int) else (v : Int) - 256

/-- The big-endian `int16` (`FWord`, `F2Dot14` raw) at `i`. -/
def i16At (b : ByteArray) (i : Nat) : Option Int := (u16At b i).map toI16

/-- A successful byte read is in bounds. -/
theorem u8At_some_lt {b : ByteArray} {i v : Nat} (h : u8At b i = some v) : i < b.size := by
  unfold u8At at h
  cases hb : b[i]? with
  | none => rw [hb] at h; cases h
  | some x =>
    rcases (getElem?_eq_some_iff.mp hb) with ⟨hi, _⟩
    exact hi

/-- A successful `uint16` read is in bounds: both bytes `i`, `i + 1` exist. -/
theorem u16At_some_lt {b : ByteArray} {i v : Nat} (h : u16At b i = some v) :
    i + 1 < b.size := by
  unfold u16At at h
  split at h
  · assumption
  · cases h

/-- A successful `uint32` read is in bounds: bytes `i … i + 3` exist. -/
theorem u32At_some_lt {b : ByteArray} {i v : Nat} (h : u32At b i = some v) :
    i + 3 < b.size := by
  unfold u32At at h
  split at h
  · assumption
  · cases h

/-- A successful `int16` read is in bounds. -/
theorem i16At_some_lt {b : ByteArray} {i : Nat} {v : Int} (h : i16At b i = some v) :
    i + 1 < b.size := by
  unfold i16At at h
  cases hu : u16At b i with
  | none => rw [hu] at h; cases h
  | some x => exact u16At_some_lt hu

/-- `uint16` values are below `2¹⁶`. -/
theorem u16At_lt {b : ByteArray} {i v : Nat} (h : u16At b i = some v) : v < 65536 := by
  unfold u16At at h
  split at h
  · cases h; exact UInt16.toNat_lt _
  · cases h

/-! ## Caps -/

/-- Maximum number of table directory records. -/
def maxTables : Nat := 256

/-! ## Table directory -/

/-- A table directory record: 4-byte tag (as a big-endian number), offset and length. -/
structure TableRec where
  /-- The tag, big-endian (`'cmap'` = `0x636D6170`). -/
  tag : Nat
  /-- Offset from the start of the font. -/
  offset : Nat
  /-- Length in bytes. -/
  length : Nat
  deriving Repr, Inhabited, BEq

/-- The numeric value of a 4-character tag. -/
def tagOf (s : String) : Nat := s.toList.foldl (fun a c => a * 256 + c.toNat) 0

/-- The 4-character spelling of a tag (for messages). -/
def tagName (t : Nat) : String :=
  String.ofList ((List.range 4).reverse.map fun k => Char.ofNat (t / 256 ^ k % 256))

/-- Directory record `k` of the offset table at byte `dir` (at `dir + 12 + 16·k`; a TrueType
collection's faces have their offset tables inside the file). -/
def readRecAt (b : ByteArray) (dir k : Nat) : Option TableRec := do
  let base := dir + 12 + 16 * k
  let tag ← u32At b base
  let offset ← u32At b (base + 8)
  let length ← u32At b (base + 12)
  some ⟨tag, offset, length⟩

/-- Directory record `k` of a font whose offset table starts at byte 0. -/
def readRec (b : ByteArray) (k : Nat) : Option TableRec := readRecAt b 0 k

/-- Whether a record lies inside an input of `size` bytes. -/
def TableRec.inBounds (r : TableRec) (size : Nat) : Bool := r.offset + r.length ≤ size

/-- The first in-bounds record with tag `tag`. -/
def findTable (b : ByteArray) (recs : List TableRec) (tag : Nat) : Option TableRec :=
  recs.find? fun r => r.tag == tag && r.inBounds b.size

/-- **Directory bounds**: a table found by `findTable` lies inside the input. -/
theorem findTable_bounds {b : ByteArray} {recs : List TableRec} {tag : Nat} {r : TableRec}
    (h : findTable b recs tag = some r) : r.offset + r.length ≤ b.size := by
  unfold findTable at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, TableRec.inBounds, decide_eq_true_eq] at hp
  exact hp.2

/-- The bytes of a table found in the directory. -/
def tableBytes (b : ByteArray) (recs : List TableRec) (tag : Nat) : Option ByteArray :=
  (findTable b recs tag).map fun r => b.extract r.offset (r.offset + r.length)

/-- **No read past the input**: a table slice is exactly the record's `length` bytes of the
input (the record lies inside it, `findTable_bounds`). -/
theorem tableBytes_size {b : ByteArray} {recs : List TableRec} {tag : Nat} {t : ByteArray}
    (h : tableBytes b recs tag = some t) :
    ∃ r, findTable b recs tag = some r ∧ t.size = r.length := by
  unfold tableBytes at h
  cases hf : findTable b recs tag with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    cases h
    refine ⟨r, rfl, ?_⟩
    have := findTable_bounds hf
    rw [ByteArray.size_extract]
    omega

/-! ## Required TrueType headers -/

/-- The fields of `head` that matter here. -/
structure Head where
  /-- `unitsPerEm` (nonzero). -/
  unitsPerEm : Nat
  /-- Font bounding box. -/
  xMin : Int
  /-- Font bounding box. -/
  yMin : Int
  /-- Font bounding box. -/
  xMax : Int
  /-- Font bounding box. -/
  yMax : Int
  /-- `indexToLocFormat = 1` (32-bit `loca` offsets). -/
  longLoca : Bool
  /-- Legal scale denominator for subsequent metrics. -/
  em_range : 16 ≤ unitsPerEm ∧ unitsPerEm ≤ 16384
  deriving Repr

/-- Turn a failed read into a font error at an absolute file offset. -/
def need {α : Type} (o : Option α) (msg : String) (offset : Nat := 0) : Result α :=
  match o with
  | some a => .ok a
  | none => .error (.malformed "font" offset msg)

/-- Parse the fixed 54-byte head fields from their own table slice. -/
def parseHead (t : ByteArray) (base : Nat := 0) : Result Head := do
  if t.size < 54 then throw (.malformed "font" (base + t.size) "truncated head")
  if u32At t 0 != some 0x00010000 then throw (.malformed "font" base "bad head version")
  if u32At t 12 != some 0x5F0F3CF5 then throw (.malformed "font" (base + 12) "bad head magic")
  let upem ← need (u16At t 18) "truncated head" (base + 18)
  let em ← if h : 16 ≤ upem ∧ upem ≤ 16384 then
      pure (⟨upem, h⟩ : {v : Nat // 16 ≤ v ∧ v ≤ 16384})
    else throw (.malformed "font" (base + 18) "invalid unitsPerEm")
  let xMin ← need (i16At t 36) "truncated head" (base + 36)
  let yMin ← need (i16At t 38) "truncated head" (base + 38)
  let xMax ← need (i16At t 40) "truncated head" (base + 40)
  let yMax ← need (i16At t 42) "truncated head" (base + 42)
  let fmt ← need (i16At t 50) "truncated head" (base + 50)
  if fmt ≠ 0 ∧ fmt ≠ 1 then throw (.malformed "font" (base + 50) "invalid indexToLocFormat")
  if i16At t 52 != some 0 then throw (.malformed "font" (base + 52) "invalid glyphDataFormat")
  return { unitsPerEm := em.val, xMin, yMin, xMax, yMax, longLoca := fmt == 1, em_range := em.property }

/-- TrueType outlines use the 32-byte version 1.0 maximum profile. -/
def parseMaxp (t : ByteArray) (base : Nat := 0) : Result {n : Nat // 0 < n ∧ n < 65536} := do
  if t.size < 32 then throw (.malformed "font" (base + t.size) "truncated maxp")
  if u32At t 0 != some 0x00010000 then throw (.malformed "font" base "bad maxp version")
  let n ← need (u16At t 4) "truncated maxp" (base + 4)
  if h : 0 < n ∧ n < 65536 then return ⟨n, h⟩
  else throw (.malformed "font" (base + 4) "invalid glyph count")

/-- Every directory record occupies 16 whole bytes after the offset table header. -/
theorem readRecAt_bounds {bytes : ByteArray} {dir k : Nat} {r : TableRec}
    (h : readRecAt bytes dir k = some r) : dir + 12 + 16*k + 16 ≤ bytes.size := by
  let base := dir + 12 + 16*k
  cases hlen : u32At bytes (base + 12) with
  | some n => have := u32At_some_lt hlen; unfold base at this; omega
  | none =>
    unfold base at hlen
    simp [readRecAt, hlen] at h

/-- A checked directory carries the file and the fields needed to interpret later tables. -/
structure Directory where
  /-- Font or collection bytes, with absolute directory offsets. -/
  bytes : ByteArray
  /-- Directory records, in input order. -/
  records : List TableRec
  /-- Metrics and glyph location format from head. -/
  head : Head
  /-- Number of glyphs in maxp, including glyph zero. -/
  numGlyphs : Nat
  /-- Directory work is bounded independently of the file size. -/
  count_le : records.length ≤ maxTables
  /-- Every referenced interval fits in the file. -/
  ranges : ∀ r ∈ records, r.offset + r.length ≤ bytes.size
  /-- Valid range of the maximum profile's glyph count. -/
  glyph_range : 0 < numGlyphs ∧ numGlyphs < 65536

/-- Extract a table by its four-character name. -/
def Directory.table (d : Directory) (name : String) : Option ByteArray :=
  tableBytes d.bytes d.records (tagOf name)

/-- Read a required table, or report the missing tag at the start of the directory. -/
def Directory.requireTable (d : Directory) (name : String) : Result ByteArray :=
  need (d.table name) s!"missing {name} table"

/-- A returned table has the tag requested and exactly the recorded length. -/
theorem Directory.table_bounds {d : Directory} {name : String} {t : ByteArray}
    (h : d.table name = some t) :
    ∃ r ∈ d.records, r.tag = tagOf name ∧ r.offset + r.length ≤ d.bytes.size ∧ t.size = r.length := by
  obtain ⟨r, hr, hsize⟩ := tableBytes_size h
  refine ⟨r, List.mem_of_find?_eq_some hr, ?_, findTable_bounds hr, hsize⟩
  have hp := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1

private def required {α : Type} (bytes : ByteArray) (dir : Nat) (recs : List TableRec)
    (name : String) (read : ByteArray → Nat → Result α) : Result α := do
  let r ← need (findTable bytes recs (tagOf name)) s!"missing {name} table" dir
  read (bytes.extract r.offset (r.offset + r.length)) r.offset

private def parseDirectory (bytes : ByteArray) (dir : Nat) :
    Result {d : Directory // d.bytes = bytes} := do
  let ver ← need (u32At bytes dir) "truncated header" dir
  if ver = 0x4F54544F then throw (.unsupported "OpenType font with CFF outlines")
  if ver = 0x74746366 then throw (.unsupported "select a face offset in this TrueType collection")
  if ver ≠ 0x00010000 ∧ ver ≠ 0x74727565 then throw (.malformed "font" dir "bad SFNT version")
  let n ← need (u16At bytes (dir + 4)) "truncated header" (dir + 4)
  if n > maxTables then throw (.malformed "font" (dir + 4) s!"more than {maxTables} tables")
  if dir + 12 + 16*n > bytes.size then throw (.malformed "font" dir "truncated directory")
  let recs ← (List.range n).mapM fun k =>
    need (readRecAt bytes dir k) "truncated record" (dir + 12 + 16*k)
  if !(recs.map TableRec.tag).Nodup then throw (.malformed "font" dir "duplicate tag")
  if h : recs.all (fun r => r.inBounds bytes.size) then
    let head ← required bytes dir recs "head" @parseHead
    let numGlyphs ← required bytes dir recs "maxp" @parseMaxp
    if ok : recs.length ≤ maxTables then
      return ⟨⟨bytes, recs, head, numGlyphs.val, ok, by
        simpa only [List.all_eq_true, TableRec.inBounds, decide_eq_true_eq] using h,
        numGlyphs.property⟩, rfl⟩
    else throw (.malformed "font" dir "too many directory records")
  else throw (.malformed "font" dir "table past end of file")

/-- Parse a TrueType face at a caller-supplied directory offset with absolute table offsets. -/
def parseAt (lim : Limits) (bytes : ByteArray) (dir : Nat) : Result Directory := do
  lim.check .fontBytes bytes.size
  return (← parseDirectory bytes dir).val

/-- Parse a standalone TrueType font. -/
def parse (lim : Limits) (bytes : ByteArray) : Result Directory := parseAt lim bytes 0

/-- Successful parsing requires the entire font to fit within the active font limit. -/
theorem parseAt_size {lim : Limits} {bytes : ByteArray} {dir : Nat} {d : Directory}
    (h : parseAt lim bytes dir = .ok d) : bytes.size ≤ lim.fontBytes := by
  cases hc : lim.check .fontBytes bytes.size with
  | ok u => cases u; exact (lim.check_eq_ok_iff _ _).mp hc
  | error e => unfold parseAt at h; rw [hc] at h; cases h

/-- The checked byte buffer is the input itself, so its offsets are absolute. -/
theorem parseAt_bytes {lim : Limits} {bytes : ByteArray} {dir : Nat} {d : Directory}
    (h : parseAt lim bytes dir = .ok d) : d.bytes = bytes := by
  unfold parseAt at h
  cases hc : lim.check .fontBytes bytes.size with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    cases hp : parseDirectory bytes dir with
    | error e => rw [hp] at h; cases h
    | ok d' => rw [hp] at h; cases h; exact d'.property

end LeanGtk.Sfnt
