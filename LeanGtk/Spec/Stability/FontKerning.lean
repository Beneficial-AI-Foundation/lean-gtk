import LeanGtk.Text.Font.Gpos

/-! # Checked kerning lookups (Plan.md §4.4 T-5, task 3.5c) -/

namespace LeanGtk.Spec

open Sfnt

/-- PRIMARY SPEC
Kerning can return an adjustment only for two glyphs within the face's maximum profile.
This includes queries with no matching pair or no kerning table (T-5). -/
def font_kerning_glyphs : Prop :=
  ∀ (n : Nat) (k : Kerning n) (left right : Nat) (out : PairAdjustment),
    k.pair left right = .ok out → left < n ∧ right < n

/-- PRIMARY SPEC
Every resolved GPOS offset leaves room for its required header. Every record of
a checked array fits within its parent table. Each accepted pair of classes selects
a record within the declared pair matrix (T-5). -/
def font_kerning_offsets : Prop :=
  (∀ size base off need pos, Gpos.target size base off need = .ok pos →
    base < pos ∧ pos + need ≤ size) ∧
  (∀ size (s : RecordSpan size) i, i < s.count → s.start + i*s.stride + s.stride ≤ size) ∧
  (∀ rows cols i j k, Gpos.matrixIndex rows cols i j = some k →
    i < rows ∧ j < cols ∧ k < rows * cols)

/-- SECONDARY SPEC
Both legacy and PairPos queries check glyph indices. Selected GPOS lookup lists
visit at most as many subtable references as there are table bytes (T-5). -/
def font_kerning_tables : Prop :=
  ∀ n left right,
    (∀ (k : Kern n) x, k.lookup left right = .ok x → left < n ∧ right < n) ∧
    (∀ d base out, Gpos.pairAt d base n left right = .ok out → left < n ∧ right < n) ∧
    (∀ g : Gpos n, (g.lookups.toList.map (fun l => l.offsets.count)).sum ≤ g.bytes.size)

end LeanGtk.Spec
