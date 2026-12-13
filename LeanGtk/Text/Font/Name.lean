import LeanGtk.Text.Font.Sfnt
import LeanGtk.Core.Fold

/-!
# Checked OpenType names (Plan.md §3.7, §4.4 T-5)

Record parsing and PostScript selection adapt safe-pdf's `psNameAt` in
`SafePdf/Core/Font/TrueType.lean` at `c5e694d63eff613103037b9c273ecb072ad8a8ba`.
Both [name table versions](https://learn.microsoft.com/en-us/typography/opentype/spec/name)
are accepted. Keep checked references to shared storage, decoding only the requested string.
Repeated references to a large name do not multiply memory use while loading the font.
-/

namespace LeanGtk.Sfnt

/-- A byte interval within a name table, in table-relative coordinates. -/
structure NameSpan (size : Nat) where
  offset : Nat
  length : Nat
  inBounds : offset + length ≤ size
  deriving Repr

/-- Materialize just one validated string. -/
def NameSpan.extract (bytes : ByteArray) (span : NameSpan bytes.size) : ByteArray :=
  bytes.extract span.offset (span.offset + span.length)

/-- A checked string slice contains exactly the declared number of bytes. -/
theorem NameSpan.extract_size (bytes : ByteArray) (span : NameSpan bytes.size) :
    (span.extract bytes).size = span.length := by
  have := span.inBounds
  rw [NameSpan.extract, ByteArray.size_extract]
  omega

/-- A naming record, with bytes addressed inside this table only. -/
structure NameRecord (size : Nat) where
  platform : Nat
  encoding : Nat
  language : Nat
  nameId : Nat
  span : NameSpan size
  deriving Repr

/-- Checked format 0 or 1 naming table. Strings can share storage. -/
structure NameTable where
  bytes : ByteArray
  records : Array (NameRecord bytes.size)
  languages : Array (NameSpan bytes.size)
  counts : records.size < 65536 ∧ languages.size < 65536

private def spanAt (b : ByteArray) (storage pos base : Nat) : Result (NameSpan b.size) := do
  let len ← need (u16At b pos) "missing name length" (base + pos)
  let off ← need (u16At b (pos + 2)) "missing name offset" (base + pos + 2)
  if h : storage + off + len ≤ b.size then
    return ⟨storage + off, len, h⟩
  else throw (.malformed "font" (base + pos) "name string past table end")

private def unicodeName (platform encoding : Nat) : Bool :=
  platform == 0 || (platform == 3 && (encoding == 0 || encoding == 1 || encoding == 10))

/-- Read and validate all string references, including unsupported encodings and language tags.
The count fields each occupy two bytes and their directories must precede the string data. -/
def parseName (b : ByteArray) (base : Nat := 0) : Result NameTable := do
  let read := fun i => need (u16At b i) "truncated name directory" (base + i)
  let version ← read 0
  if version > 1 then throw (.unsupported s!"name format {version}")
  let count ← read 2
  let storage ← read 4
  let endRecords := 6 + 12 * count
  let langCount ← if version == 1 then read endRecords else pure 0
  let langStart := if version == 1 then endRecords + 2 else endRecords
  if storage < langStart + 4 * langCount ∨ storage > b.size then
    throw (.malformed "font" (base + 4) "invalid name storage offset")
  let mut languages : Array (NameSpan b.size) := #[]
  for k in [:langCount] do
    let pos := langStart + 4 * k
    let span ← spanAt b storage pos base
    if span.length % 2 != 0 then throw (.malformed "font" (base + pos) "odd language tag length")
    languages := languages.push span
  let mut records : Array (NameRecord b.size) := #[]
  for k in [:count] do
    let e := 6 + 12 * k
    let pid ← read e
    let eid ← read (e + 2)
    let lang ← read (e + 4)
    let nid ← read (e + 6)
    if lang ≥ 0x8000 && lang - 0x8000 ≥ langCount then
      throw (.malformed "font" (base + e + 4) "invalid language tag index")
    let span ← spanAt b storage (e + 8) base
    if unicodeName pid eid && span.length % 2 != 0 then
      throw (.malformed "font" (base + e + 8) "odd UTF-16 name length")
    records := records.push ⟨pid, eid, lang, nid, span⟩
  if h : records.size < 65536 ∧ languages.size < 65536 then
    return ⟨b, records, languages, h⟩
  else throw (.malformed "font" (base + 2) "name record count overflow")

private def utf16Step (s : String) (high : Option Nat) (v : Nat) : Option (String × Option Nat) :=
  match high with
  | some hi =>
    if 0xDC00 ≤ v ∧ v < 0xE000 then
      some (s.push (Char.ofNat (0x10000 + 1024 * (hi - 0xD800) + (v - 0xDC00))), none)
    else none
  | none =>
    if 0xD800 ≤ v ∧ v < 0xDC00 then some (s, some v)
    else if 0xDC00 ≤ v ∧ v < 0xE000 then none
    else some (s.push (Char.ofNat v), none)

/-- Strict UTF-16BE, including supplementary characters. A lone surrogate fails. -/
def nameUtf16 (b : ByteArray) : Option String := do
  if b.size % 2 != 0 then return ← none
  let (s, high) ← Fold.range 0 (b.size / 2) (some ("", none)) fun st i => do
    let (s, high) ← st
    utf16Step s high (← u16At b (2 * i))
  if high.isSome then none else some s

/-- Mac OS Roman high half, in byte order from 0x80 through 0xff. -/
private def macRoman : Array Char :=
  "ÄÅÇÉÑÖÜáàâäãåçéèêëíìîïñóòôöõúùûü†°¢£§•¶ß®©™´¨≠ÆØ∞±≤≥¥µ∂∑∏π∫ªºΩæø¿¡¬√ƒ≈∆«»… ÀÃÕŒœ–—“”‘’÷◊ÿŸ⁄€‹›ﬁﬂ‡·‚„‰ÂÊÁËÈÍÎÏÌÓÔÒÚÛÙıˆ˜¯˘˙˚¸˝˛ˇ".toList.toArray

private def nameRoman (bytes : ByteArray) : String :=
  Fold.bytes bytes "" fun s b => s.push (if b < 128 then Char.ofNat b.toNat
    else macRoman[b.toNat - 128]?.getD '�')

namespace NameTable

/-- Decode a Unicode, Windows Unicode or Macintosh Roman name. Other legacy encodings
remain available as raw bytes. -/
def decode (t : NameTable) (r : NameRecord t.bytes.size) : Option String :=
  if unicodeName r.platform r.encoding then nameUtf16 (r.span.extract t.bytes)
  else if r.platform == 1 && r.encoding == 0 then some (nameRoman (r.span.extract t.bytes))
  else none

/-- Resolve a format 1 language identifier to its BCP 47 string. -/
def languageTag (t : NameTable) (lang : Nat) : Option String := do
  guard (lang ≥ 0x8000)
  let span ← t.languages[lang - 0x8000]?
  nameUtf16 (span.extract t.bytes)

/-- Prefer Windows English, then any Windows Unicode, Unicode, and Macintosh Roman. -/
def lookup (t : NameTable) (id : Nat) : Option String := do
  let pick := fun (ok : NameRecord t.bytes.size → Bool) =>
    t.records.find? fun r => r.nameId == id && ok r
  let win := fun (r : NameRecord t.bytes.size) => r.platform == 3 && unicodeName 3 r.encoding
  let r ← (pick fun r => win r && r.language == 0x409).orElse fun _ =>
    (pick win).orElse fun _ => (pick fun r => r.platform == 0).orElse fun _ =>
      pick fun r => r.platform == 1 && r.encoding == 0
  t.decode r

/-- Name ID 6 as printable PostScript name characters, without truncation. -/
def postScriptName (t : NameTable) : Option String := do
  let s ← t.lookup 6
  guard (!s.isEmpty && s.length ≤ 63 &&
    s.toList.all fun c => 0x21 ≤ c.toNat && c.toNat < 0x7F && !"[](){}<>/%".toList.contains c)
  return s

end NameTable

/-- Resolve the naming table through the bounded directory. -/
def Directory.names (d : Directory) : Result NameTable := do
  let b ← d.requireTable "name"
  let base := ((findTable d.bytes d.records (tagOf "name")).map TableRec.offset).getD 0
  parseName b base

end LeanGtk.Sfnt
