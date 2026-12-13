import LeanGtk.Text.Font.Sfnt

/-!
# TrueType horizontal and line metrics (Plan.md §4.4 T-5)

The hmtx advance reader, final-advance reuse and glyph bound come from safe-pdf
`SafePdf/Core/Font/TrueType.lean` at `c5e694d63eff613103037b9c273ecb072ad8a8ba`.
Here every hmtx record must be present, including the trailing signed bearings.
The [OS/2 fields](https://learn.microsoft.com/en-us/typography/opentype/spec/os2)
are interpreted according to the table version.
-/

namespace LeanGtk.Sfnt

/-- Signed design units above and below the baseline, and the extra line gap. -/
structure LineMetrics where
  ascender : Int
  descender : Int
  lineGap : Int
  deriving Repr, DecidableEq

/-- Horizontal header fields used by the layout and shaping stages. -/
structure Hhea where
  line : LineMetrics
  advanceWidthMax : Nat
  minLeftSideBearing : Int
  minRightSideBearing : Int
  xMaxExtent : Int
  numberOfHMetrics : Nat
  deriving Repr

/-- Versioned style and vertical metrics. Version 0 and 1 lack x-height and cap height. -/
structure OS2 where
  version : Nat
  averageWidth : Int
  weightClass : Nat
  widthClass : Nat
  embedding : Nat
  strikeSize : Int
  strikePosition : Int
  selection : Nat
  typo : LineMetrics
  winAscent : Nat
  winDescent : Nat
  xHeight : Option Int
  capHeight : Option Int
  deriving Repr

/-- A parsed face has one or more advances, and exactly one bearing for each glyph. -/
structure Metrics (numGlyphs : Nat) where
  header : Hhea
  advances : Array Nat
  bearings : Array Int
  os2 : Option OS2
  count : advances.size = header.numberOfHMetrics
  range : 0 < advances.size ∧ advances.size ≤ numGlyphs
  bearingCount : bearings.size = numGlyphs

private def readLine (t : ByteArray) (base pos : Nat) : Result LineMetrics := do
  let ascender ← need (i16At t pos) "missing ascender" (base + pos)
  let descender ← need (i16At t (pos + 2)) "missing descender" (base + pos + 2)
  let lineGap ← need (i16At t (pos + 4)) "missing line gap" (base + pos + 4)
  return ⟨ascender, descender, lineGap⟩

/-- Decode the 36-byte horizontal header of a TrueType font. -/
def parseHhea (t : ByteArray) (base : Nat := 0) : Result Hhea := do
  if t.size < 36 then throw (.malformed "font" (base + t.size) "truncated hhea")
  if u32At t 0 != some 0x00010000 then throw (.malformed "font" base "bad hhea version")
  if i16At t 32 != some 0 then throw (.malformed "font" (base + 32) "unknown metricDataFormat")
  let line ← readLine t base 4
  let advanceWidthMax ← need (u16At t 10) "missing advanceWidthMax" (base + 10)
  let left ← need (i16At t 12) "missing minLeftSideBearing" (base + 12)
  let right ← need (i16At t 14) "missing minRightSideBearing" (base + 14)
  let extent ← need (i16At t 16) "missing xMaxExtent" (base + 16)
  let n ← need (u16At t 34) "missing numberOfHMetrics" (base + 34)
  return ⟨line, advanceWidthMax, left, right, extent, n⟩

/-- Parse OS/2 versions 0 through 5. Require the complete OpenType layout for the version. -/
def parseOS2 (t : ByteArray) (base : Nat := 0) : Result OS2 := do
  let v ← need (u16At t 0) "missing OS/2 version" base
  if v > 5 then throw (.unsupported s!"OS/2 version {v}")
  let size := if v == 0 then 78 else if v == 1 then 86 else if v == 5 then 100 else 96
  if t.size < size then throw (.malformed "font" (base + t.size) "truncated OS/2")
  let i := fun p => need (i16At t p) "truncated OS/2 metric" (base + p)
  let u := fun p => need (u16At t p) "truncated OS/2 field" (base + p)
  return ⟨v, ← i 2, ← u 4, ← u 6, ← u 8, ← i 26, ← i 28, ← u 62,
    ← readLine t base 68, ← u 74, ← u 76, if v ≥ 2 then i16At t 86 else none,
    if v ≥ 2 then i16At t 88 else none⟩

/-- Advance widths from `hhea.numberOfHMetrics` and `hmtx`: the first
`min numberOfHMetrics numGlyphs` entries that fit in `hmtx`. -/
def parseAdvances (hhea hmtx : ByteArray) (numGlyphs : Nat) : Array Nat :=
  let nh := (u16At hhea 34).getD 0
  let n := min (min nh numGlyphs) (hmtx.size / 4)
  ((List.range n).filterMap fun k => u16At hmtx (4 * k)).toArray

/-- Left side bearing location in the full records or in the trailing short array. -/
def bearingOffset (nh gid : Nat) : Nat :=
  if gid < nh then 4 * gid + 2 else 4 * nh + 2 * (gid - nh)

/-- Every bearing has two bytes in a complete horizontal metrics table. -/
theorem bearingOffset_bounds {n nh gid size : Nat} (hg : gid < n) (hn : nh ≤ n)
    (hs : 4 * nh + 2 * (n - nh) ≤ size) : bearingOffset nh gid + 1 < size := by
  unfold bearingOffset; split <;> omega

/-- Construct metrics only when both compressed arrays and the maximum glyph count agree. -/
def parseMetrics (hhea hmtx : ByteArray) (n : Nat) (os2 : Option OS2 := none)
    (hheaBase hmtxBase : Nat := 0) : Result (Metrics n) := do
  let header ← parseHhea hhea hheaBase
  let nh := header.numberOfHMetrics
  if n ≥ 65536 ∨ nh = 0 ∨ nh > n then
    throw (.malformed "font" (hheaBase + 34) "invalid numberOfHMetrics")
  if 4 * nh + 2 * (n - nh) > hmtx.size then
    throw (.malformed "font" (hmtxBase + hmtx.size) "truncated hmtx")
  let advances := parseAdvances hhea hmtx n
  let bearings := ((List.range n).filterMap fun gid => i16At hmtx (bearingOffset nh gid)).toArray
  if ok : advances.size = nh ∧ (0 < advances.size ∧ advances.size ≤ n) ∧ bearings.size = n then
    return ⟨header, advances, bearings, os2, ok.1, ok.2.1, ok.2.2⟩
  else throw (.malformed "font" hmtxBase "incomplete glyph metrics")

namespace Metrics

variable {n : Nat}

/-- Advance width of a glyph in font units. Repeat the last advance for compressed entries. -/
def advanceOfGlyph (f : Metrics n) (gid : Nat) : Option Nat :=
  if gid < n then f.advances[min gid (f.advances.size - 1)]? else none

/-- An advance exists only for glyphs of the font. -/
theorem advanceOfGlyph_lt {f : Metrics n} {gid v : Nat}
    (h : f.advanceOfGlyph gid = some v) : gid < n := by
  unfold advanceOfGlyph at h
  split at h
  · assumption
  · cases h

/-- Every legal glyph index has both its effective width and a signed left bearing. -/
theorem metric_exists (f : Metrics n) (gid : Nat) (hg : gid < n) :
    ∃ w b, f.advanceOfGlyph gid = some w ∧ f.bearings[gid]? = some b := by
  have hw : min gid (f.advances.size - 1) < f.advances.size := by have := f.range; omega
  have hb : gid < f.bearings.size := by rw [f.bearingCount]; exact hg
  unfold advanceOfGlyph
  simp only [hg, ↓reduceIte]
  exact ⟨_, _, getElem?_eq_some_iff.mpr ⟨hw, rfl⟩, getElem?_eq_some_iff.mpr ⟨hb, rfl⟩⟩

/-- Use typographic metrics when requested by OS/2 version 4 or later. -/
def line (m : Metrics n) : LineMetrics :=
  match m.os2 with
  | some o => if o.version ≥ 4 && (o.selection &&& 128) != 0 then o.typo else m.header.line
  | none => m.header.line

end Metrics

/-- Parse the required horizontal tables, plus OS/2 when present. -/
def Directory.metrics (d : Directory) : Result (Metrics d.numGlyphs) := do
  let base := fun tag => ((findTable d.bytes d.records (tagOf tag)).map TableRec.offset).getD 0
  let hhea ← d.requireTable "hhea"
  let hmtx ← d.requireTable "hmtx"
  let os2 ← match d.table "OS/2" with
    | some t => pure (some (← parseOS2 t (base "OS/2")))
    | none => pure none
  parseMetrics hhea hmtx d.numGlyphs os2 (base "hhea") (base "hmtx")

end LeanGtk.Sfnt
