import LeanGtk.Text.Font.Cmap

/-! # Character-map safety (Plan.md §4.4 T-5, task 3.4b) -/

namespace LeanGtk.Spec

open Sfnt

/-- PRIMARY SPEC
Every Unicode lookup in a parsed font either fails or returns a nonzero glyph id
strictly below the count in the font's maximum profile (T-5). -/
def font_cmap_glyphs : Prop :=
  ∀ (d : Directory) (m : Cmap), d.cmap = .ok m →
    ∀ u g, m.glyphOfUnicode u = some g → 0 < g ∧ g < d.numGlyphs

/-- PRIMARY SPEC
A character map references the original bytes and retains at most the record limit.
Each supported subtable fits there, including every segment's last offset word,
every trimmed glyph id, and every complete format 12 group (T-5). -/
def font_cmap_bounds : Prop :=
  ∀ (bytes : ByteArray) (n : Nat) (m : Cmap), parseCmap bytes n = .ok m →
    m.bytes = bytes ∧ m.numGlyphs = n ∧ m.records.length ≤ maxCmaps ∧
    ∀ r ∈ m.records, r.base + r.length ≤ bytes.size ∧
      match r.sub with
      | .f4 seg => ∀ i, i < seg → 16 + 6*seg + 2*i + 2 ≤ r.length
      | .f6 first count => ∀ c, first ≤ c → c < first+count → 10 + 2*(c-first) + 2 ≤ r.length
      | .f12 groups => ∀ k, k < groups → 16 + 12*k + 12 ≤ r.length

/-- SECONDARY SPEC
Format 4 segment lookup stays within the segment count. An indirect glyph id occupies
two aligned bytes between the fixed arrays and the subtable end (T-5). -/
def font_cmap_indirect : Prop :=
  (∀ d base seg c fuel i j, seg4Find d base seg c fuel i = some j → j < seg) ∧
  (∀ base length seg i ro delta addr, glyphAddress base length seg i ro delta = some addr →
    base + 16 + 8*seg ≤ addr ∧ addr + 2 ≤ base + length ∧ (addr-base) % 2 = 0)

end LeanGtk.Spec
