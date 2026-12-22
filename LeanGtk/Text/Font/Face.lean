import LeanGtk.Text.Font.Outline
import LeanGtk.Text.Font.Gpos

/-!
# A checked TrueType face (Plan.md §3.4, §3.7, §4.4 T-5 and T-6)

A face ties its tables, all glyph locations and script-specific kerning lookups to
the same validated file. Loading checks the directory and indices once. Individual
glyph outlines and positioning subtables are decoded on demand under the same limits,
so those queries still return errors for malformed records.
-/

namespace LeanGtk

/-- A standalone TrueType face with one checked glyph count and a selected OpenType script. -/
structure Face (lim : Limits) where
  tables : Sfnt.Tables
  script : String
  outlines : Sfnt.Glyf.Font lim tables.numGlyphs
  kerning : Sfnt.Kerning tables.numGlyphs
  parsed : Sfnt.parseTables lim tables.directory.bytes = .ok tables
  outlines_ok : tables.glyf lim = .ok outlines
  kerning_ok : tables.kerning script = .ok kerning

namespace Face

variable {lim : Limits}

/-- Load a standalone face. The default Latin script falls back to DFLT, then legacy
kerning, then zero adjustment. Reject oversized script tags before any numeric conversion. -/
def parse (lim : Limits) (bytes : ByteArray) (script : String := "latn") : Result (Face lim) := do
  if script.utf8ByteSize != 4 || !script.toList.all (fun c => ' ' ≤ c && c ≤ '~') then
    throw (.invalidArgument "OpenType script tag must be four printable ASCII bytes")
  match ht : Sfnt.parseTables lim bytes with
  | .error err => throw err
  | .ok t =>
    match hg : t.glyf lim with
    | .error err => throw err
    | .ok g =>
      match hk : t.kerning script with
      | .error err => throw err
      | .ok k =>
        have hb : t.directory.bytes = bytes :=
          Sfnt.parseAt_bytes (Sfnt.parseTablesAt_directory (dir := 0) ht)
        return ⟨t, script, g, k, by rw [hb]; exact ht, hg, hk⟩

/-- Number of glyphs in the face, counting glyph zero (.notdef). -/
def numGlyphs (f : Face lim) : Nat := f.tables.numGlyphs

/-- Scale denominator for advances, outlines and line metrics. -/
def unitsPerEm (f : Face lim) : Nat := f.tables.unitsPerEm

/-- Baseline-relative line metrics in font design units. -/
def line (f : Face lim) : Sfnt.LineMetrics := f.tables.metrics.line

/-- Unicode mapping. A missing scalar yields none, allowing fallback to another face. -/
def glyphOfUnicode (f : Face lim) (cp : Nat) : Option Nat := f.tables.glyphOfUnicode cp

/-- Unkerned advance in design units for any glyph of this face. -/
def advanceOfGlyph (f : Face lim) (gid : Nat) : Option Nat := f.tables.advanceOfGlyph gid

/-- Resolve one bounded, closed quadratic outline in font coordinates. -/
def outline (f : Face lim) (gid : Nat) : Result (Sfnt.Glyf.Outline lim f.numGlyphs gid) :=
  f.outlines.outline gid

/-- First-glyph horizontal advance adjustment in design units. -/
def kern (f : Face lim) (left right : Nat) : Result Int := f.kerning.kern left right

/-- Every face was loaded within its configured file budget. -/
theorem size_le (f : Face lim) : f.tables.directory.bytes.size ≤ lim.fontBytes :=
  Sfnt.parseAt_size (Sfnt.parseTablesAt_directory (dir := 0) f.parsed)

/-- Scaling by the units per em of a face never divides by zero. -/
theorem unitsPerEm_pos (f : Face lim) : 0 < f.unitsPerEm :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) f.tables.directory.head.em_range.1

/-- Every successful mapping has a valid nonzero id and an advance in this face. -/
theorem mapped (f : Face lim) {cp gid : Nat} (h : f.glyphOfUnicode cp = some gid) :
    0 < gid ∧ gid < f.numGlyphs ∧ ∃ w, f.advanceOfGlyph gid = some w := by
  have hgid := f.tables.glyph_lt (gid := gid) (.inl ⟨cp, h⟩)
  exact ⟨hgid.1, hgid.2, (f.tables.advance_iff gid).mpr hgid.2⟩

end Face
end LeanGtk
