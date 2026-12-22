import LeanGtk.Text.Font.Sfnt

/-! # Untrusted font directories and table bounds (Plan.md §4.4 T-5, task 3.4a) -/

namespace LeanGtk.Spec

open Sfnt

/-- PRIMARY SPEC
When a TrueType directory parses, its buffer is the original input within the font byte
limit. Every record lies inside it. The directory count, units per em and nonzero glyph
count are bounded (T-5). -/
def font_directory_bounds : Prop :=
  ∀ (lim : Limits) (bytes : ByteArray) (dir : Nat) (d : Directory),
    parseAt lim bytes dir = .ok d →
      d.bytes = bytes ∧ bytes.size ≤ lim.fontBytes ∧ d.records.length ≤ maxTables ∧
      (∀ r ∈ d.records, r.offset + r.length ≤ bytes.size) ∧
      (16 ≤ d.head.unitsPerEm ∧ d.head.unitsPerEm ≤ 16384) ∧
      0 < d.numGlyphs ∧ d.numGlyphs < 65536

/-- PRIMARY SPEC
A table returned by name has the requested tag, lies in the font and contains exactly
the number of bytes in its directory record (T-5). -/
def font_table_bounds : Prop :=
  ∀ (d : Directory) (name : String) (t : ByteArray), d.table name = some t →
    ∃ r ∈ d.records, r.tag = tagOf name ∧ r.offset + r.length ≤ d.bytes.size ∧ t.size = r.length

/-- SECONDARY SPEC
Successful byte, word, signed word, double-word and directory reads use only complete
fields within the supplied buffer or table (T-5). -/
def font_read_bounds : Prop :=
  ∀ (b : ByteArray) (i : Nat),
    (∀ u, u8At b i = some u → i < b.size) ∧
    (∀ u, u16At b i = some u → i + 1 < b.size ∧ u < 65536) ∧
    (∀ v, i16At b i = some v → i + 1 < b.size) ∧
    (∀ u, u32At b i = some u → i + 3 < b.size) ∧
    (∀ k r, readRecAt b i k = some r → i + 12 + 16*k + 16 ≤ b.size)

end LeanGtk.Spec
