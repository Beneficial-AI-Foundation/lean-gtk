import LeanGtk.Text.Font.Sfnt

/-!
# PostScript glyph names and metrics (Plan.md §4.4 T-5)

The Macintosh names, Pascal string traversal and name lookup adapt safe-pdf
`SafePdf/Core/Font/TrueType.lean` at `c5e694d63eff613103037b9c273ecb072ad8a8ba`.
The [OpenType post table](https://learn.microsoft.com/en-us/typography/opentype/spec/post)
uses versions 1, 2, 2.5 and 3. Version 3 deliberately supplies no glyph names.
-/

namespace LeanGtk.Sfnt

set_option maxRecDepth 4000 in
/-- The 258 standard Macintosh glyph names (`post` formats 1.0 and 2.0, indices 0–257). -/
def stdMacNames : Array String := #[
  ".notdef", ".null", "nonmarkingreturn", "space", "exclam", "quotedbl", "numbersign",
  "dollar", "percent", "ampersand", "quotesingle", "parenleft", "parenright", "asterisk",
  "plus", "comma", "hyphen", "period", "slash", "zero", "one", "two", "three", "four", "five",
  "six", "seven", "eight", "nine", "colon", "semicolon", "less", "equal", "greater",
  "question", "at", "A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L", "M", "N", "O",
  "P", "Q", "R", "S", "T", "U", "V", "W", "X", "Y", "Z", "bracketleft", "backslash",
  "bracketright", "asciicircum", "underscore", "grave", "a", "b", "c", "d", "e", "f", "g",
  "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y",
  "z", "braceleft", "bar", "braceright", "asciitilde", "Adieresis", "Aring", "Ccedilla",
  "Eacute", "Ntilde", "Odieresis", "Udieresis", "aacute", "agrave", "acircumflex",
  "adieresis", "atilde", "aring", "ccedilla", "eacute", "egrave", "ecircumflex", "edieresis",
  "iacute", "igrave", "icircumflex", "idieresis", "ntilde", "oacute", "ograve", "ocircumflex",
  "odieresis", "otilde", "uacute", "ugrave", "ucircumflex", "udieresis", "dagger", "degree",
  "cent", "sterling", "section", "bullet", "paragraph", "germandbls", "registered",
  "copyright", "trademark", "acute", "dieresis", "notequal", "AE", "Oslash", "infinity",
  "plusminus", "lessequal", "greaterequal", "yen", "mu", "partialdiff", "summation",
  "product", "pi", "integral", "ordfeminine", "ordmasculine", "Omega", "ae", "oslash",
  "questiondown", "exclamdown", "logicalnot", "radical", "florin", "approxequal", "Delta",
  "guillemotleft", "guillemotright", "ellipsis", "nonbreakingspace", "Agrave", "Atilde",
  "Otilde", "OE", "oe", "endash", "emdash", "quotedblleft", "quotedblright", "quoteleft",
  "quoteright", "divide", "lozenge", "ydieresis", "Ydieresis", "fraction", "currency",
  "guilsinglleft", "guilsinglright", "fi", "fl", "daggerdbl", "periodcentered",
  "quotesinglbase", "quotedblbase", "perthousand", "Acircumflex", "Ecircumflex", "Aacute",
  "Edieresis", "Egrave", "Iacute", "Icircumflex", "Idieresis", "Igrave", "Oacute",
  "Ocircumflex", "apple", "Ograve", "Uacute", "Ucircumflex", "Ugrave", "dotlessi",
  "circumflex", "tilde", "macron", "breve", "dotaccent", "ring", "cedilla", "hungarumlaut",
  "ogonek", "caron", "Lslash", "lslash", "Scaron", "scaron", "Zcaron", "zcaron", "brokenbar",
  "Eth", "eth", "Yacute", "yacute", "Thorn", "thorn", "minus", "multiply", "onesuperior",
  "twosuperior", "threesuperior", "onehalf", "onequarter", "threequarters", "franc",
  "Gbreve", "gbreve", "Idotaccent", "Scedilla", "scedilla", "Cacute", "cacute", "Ccaron",
  "ccaron", "dcroat"]

/-- Header metrics and glyph names checked against the maximum profile. -/
structure Post (numGlyphs : Nat) where
  version : Nat
  /-- Signed 16.16 counter-clockwise angle, in degrees. -/
  italicAngle : Rat
  underlinePosition : Int
  underlineThickness : Int
  fixedPitch : Bool
  names : Array String
  nameCount : names.size = if version = 0x00030000 then 0 else numGlyphs

/-- Decode one length-prefixed glyph name and the next offset. Names are metadata only.
For compatibility with legacy fonts, retain all visible ASCII, including hyphens. -/
def readPostName (t : ByteArray) (pos : Nat) : Option (String × Nat) := do
  let len ← u8At t pos
  let stop := pos + 1 + len
  if 0 < len ∧ len ≤ 63 ∧ stop ≤ t.size then
    let s ← String.fromUTF8? (t.extract (pos + 1) stop)
    if s.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126 then some (s, stop) else none
  else none

/-- The next glyph name starts strictly later, at or before the end of this slice. -/
theorem readPostName_bounds {t : ByteArray} {pos stop : Nat} {s : String}
    (h : readPostName t pos = some (s, stop)) : pos < stop ∧ stop ≤ t.size ∧ stop ≤ pos + 64 := by
  unfold readPostName at h
  cases hl : u8At t pos with
  | none => rw [hl] at h; cases h
  | some len =>
    rw [hl] at h
    simp only [Bind.bind, Option.bind] at h
    split at h
    · cases hs : String.fromUTF8? (t.extract (pos + 1) (pos + 1 + len)) with
      | none => rw [hs] at h; cases h
      | some name =>
        rw [hs] at h
        simp only at h
        split at h <;> cases h
        omega
    · cases h

private def post2 (t : ByteArray) (n base : Nat) : Result (Array String) := do
  let start := 34 + 2 * n
  if start > t.size then throw (.malformed "font" (base + t.size) "truncated post indices")
  let mut indices := #[]
  let mut count := 0
  for k in [:n] do
    let idx ← need (u16At t (34 + 2*k)) "truncated post index" (base + 34 + 2*k)
    indices := indices.push idx
    count := max count (idx + 1 - 258)
  -- Only the referenced prefix is needed. Even a large table has at most 65536 - 258
  -- addressable extra strings because indices are uint16.
  let mut extra := #[]
  let mut pos := start
  for _ in [:count] do
    let (s, stop) ← need (readPostName t pos) "invalid post string" (base + pos)
    extra := extra.push s
    pos := stop
  let mut names := #[]
  for i in indices do
    let name ← need (if i < 258 then stdMacNames[i]? else extra[i - 258]?)
      "invalid post name index" (base + 34)
    names := names.push name
  return names

private def post25 (t : ByteArray) (n base : Nat) : Result (Array String) := do
  if n > 258 then throw (.malformed "font" (base + 32) "too many post 2.5 glyphs")
  let mut names := #[]
  for k in [:n] do
    let offset ← need (u8At t (34 + k)) "truncated post 2.5 offset" (base + 34 + k)
    let idx := (k : Int) + toI8 offset
    if idx < 0 then throw (.malformed "font" (base + 34 + k) "negative post name index")
    let name ← need stdMacNames[idx.toNat]? "bad post name index" (base + 34 + k)
    names := names.push name
  return names

/-- Parse a post table slice. Validate the count before entering the glyph loops. -/
def parsePost (t : ByteArray) (n : Nat) (base : Nat := 0) : Result (Post n) := do
  if t.size < 32 then throw (.malformed "font" (base + t.size) "truncated post header")
  let version ← need (u32At t 0) "missing post version" base
  let raw ← need (u32At t 4) "missing italic angle" (base + 4)
  let signed : Int := if raw < 0x80000000 then raw else (raw : Int) - 0x100000000
  let pos ← need (i16At t 8) "missing underline position" (base + 8)
  let thick ← need (i16At t 10) "missing underline thickness" (base + 10)
  let fixed ← need (u32At t 12) "missing fixed pitch flag" (base + 12)
  let names ← match version with
    | 0x00010000 => pure stdMacNames
    | 0x00020000 | 0x00025000 => do
      if u16At t 32 != some n then throw (.malformed "font" (base + 32) "post count mismatch")
      if version == 0x00020000 then post2 t n base else post25 t n base
    | 0x00030000 => pure #[]
    | _ => throw (.unsupported s!"post version {version}")
  if h : names.size = (if version = 0x00030000 then 0 else n) then
    return ⟨version, (signed : Rat) / 65536, pos, thick, fixed != 0, names, h⟩
  else throw (.malformed "font" base "post name count disagrees with maxp")

/-- Load the post table from the selected face. -/
def Directory.post (d : Directory) : Result (Post d.numGlyphs) := do
  let base := ((findTable d.bytes d.records (tagOf "post")).map TableRec.offset).getD 0
  parsePost (← d.requireTable "post") d.numGlyphs base

namespace Post

variable {n : Nat}

/-- Find a named glyph, reserving zero for the missing glyph. -/
def glyphOfName (f : Post n) (name : String) : Option Nat :=
  if name.isEmpty then none else
  match f.names.findIdx? (· == name) with
  | some g => if 0 < g ∧ g < n then some g else none
  | none => none

/-- Reverse name lookup yields only nonzero glyph indices below the maximum profile. -/
theorem glyphOfName_lt {f : Post n} {name : String} {gid : Nat}
    (h : f.glyphOfName name = some gid) : 0 < gid ∧ gid < n := by
  unfold glyphOfName at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- PostScript glyph name, if supplied by the font. -/
def glyphName? (f : Post n) (gid : Nat) : Option String := f.names[gid]?

/-- No out-of-range glyph can have a PostScript name. -/
theorem glyphName_lt {f : Post n} {gid : Nat} {name : String}
    (h : f.glyphName? gid = some name) : gid < n := by
  have hi := (getElem?_eq_some_iff.mp h).choose
  rw [f.nameCount] at hi
  split at hi <;> omega

end Post
end LeanGtk.Sfnt
