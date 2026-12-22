import LeanGtk.Text.Font.Metrics
import LeanGtk.Text.Font.Name

/-! # Font metrics and naming table bounds (Plan.md §4.4 T-5) -/

namespace LeanGtk.Spec

open Sfnt

/-- PRIMARY SPEC
Each glyph has a horizontal advance and a left side bearing. No advance can be read for
an out-of-range glyph. The number of long records equals the horizontal header count,
and the bearing array covers exactly the glyphs of the font (T-5). -/
def font_metric_count : Prop :=
  ∀ (n : Nat) (m : Metrics n),
    m.advances.size = m.header.numberOfHMetrics ∧
    (0 < m.advances.size ∧ m.advances.size ≤ n) ∧ m.bearings.size = n ∧
    (∀ gid, gid < n → ∃ w b, m.advanceOfGlyph gid = some w ∧ m.bearings[gid]? = some b) ∧
    (∀ gid w, m.advanceOfGlyph gid = some w → gid < n)

/-- SECONDARY SPEC
Every bearing of an in-range glyph fits inside the checked metric storage, including
short records after the last advance (T-5). -/
def font_bearing_bounds : Prop :=
  ∀ n nh gid size : Nat, gid < n → nh ≤ n → 4 * nh + 2 * (n - nh) ≤ size →
    bearingOffset nh gid + 1 < size

/-- PRIMARY SPEC
Both name records and language tags have bounded counts. Every one of their string
slices stays inside the name table and has its declared byte length (T-5). -/
def font_name_bounds : Prop :=
  ∀ t : NameTable, (t.records.size < 65536 ∧ t.languages.size < 65536) ∧
    (∀ r ∈ t.records, r.span.offset + r.span.length ≤ t.bytes.size ∧
      (r.span.extract t.bytes).size = r.span.length) ∧
    (∀ s ∈ t.languages, s.offset + s.length ≤ t.bytes.size ∧ (s.extract t.bytes).size = s.length)

end LeanGtk.Spec
