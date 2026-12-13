import LeanGtk.Text.Font.Tables

/-! # Combined TrueType table safety (Plan.md §4.4, T-5 table part) -/

namespace LeanGtk.Spec

open Sfnt

/-- PRIMARY SPEC
A face accepted by the combined parser retains exactly the input within the font limit.
The glyph count and scale denominator are positive. Every directory entry, supported
character map and naming string interval fits its own buffer (T-5). -/
def font_tables_bounds : Prop :=
  ∀ (lim : Limits) (bytes : ByteArray) (dir : Nat) (t : Tables),
    parseTablesAt lim bytes dir = .ok t →
    t.directory.bytes = bytes ∧ bytes.size ≤ lim.fontBytes ∧
    (0 < t.numGlyphs ∧ t.numGlyphs < 65536) ∧ 0 < t.unitsPerEm ∧
    (∀ r ∈ t.directory.records, r.offset + r.length ≤ bytes.size) ∧
    t.directory.table "cmap" = some t.cmap.bytes ∧
    (∀ r ∈ t.cmap.records, r.base + r.length ≤ t.cmap.bytes.size ∧ r.sub.minimum ≤ r.length) ∧
    (∀ r ∈ t.names.records, r.span.offset + r.span.length ≤ t.names.bytes.size) ∧
    (∀ s ∈ t.names.languages, s.offset + s.length ≤ t.names.bytes.size)

/-- PRIMARY SPEC
Every Unicode or PostScript lookup yields a nonzero glyph below the face's maximum profile.
Advances are available exactly for the glyphs of the face, including glyph zero. Any
PostScript name returned belongs to a glyph of the face (T-5). -/
def font_tables_glyphs : Prop :=
  ∀ (t : Tables) (gid : Nat),
    (((∃ u, t.glyphOfUnicode u = some gid) ∨ (∃ name, t.glyphOfName name = some gid)) →
      0 < gid ∧ gid < t.numGlyphs) ∧
    ((∃ w, t.advanceOfGlyph gid = some w) ↔ gid < t.numGlyphs) ∧
    (∀ name, t.post.glyphName? gid = some name → gid < t.numGlyphs)

/-- SECONDARY SPEC
Reading a length-prefixed PostScript glyph name consumes at least one and at most 64
bytes, and the next cursor remains within the post table (T-5). -/
def font_post_read_bounds : Prop :=
  ∀ (bytes : ByteArray) (pos stop : Nat) (s : String),
    readPostName bytes pos = some (s, stop) → pos < stop ∧ stop ≤ bytes.size ∧ stop ≤ pos + 64

end LeanGtk.Spec
