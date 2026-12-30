import LeanGtk.Text.Font.Cmap

/-! # Work of a font for one character (Plan.md §4.1 S-6, §4.4 T-5, review/PLAN.md §7c, 7c.rec.cmap)

A font is an untrusted file, and its tables are read again for each character of a text. -/

namespace LeanGtk.Spec
open Sfnt

/-- PRIMARY SPEC
S-6, T-5. In every accepted font, the glyph of a character in a table with groups (format 12) is found by halves.
Compiled code gives the same glyph as the simple search in order. A table has at most 1 114 112 groups, one for each
code point, and the search reads at most 21 of them. The count belongs to the search itself: the function that counts
gives the same group. -/
def cmap_search_work : Prop :=
  @Cmap.lookupIn = @Cmap.lookupInFast ∧
  ∀ (bytes : ByteArray) (glyphs : Nat) (m : Cmap), parseCmap bytes glyphs = .ok m →
    ∀ r ∈ m.records, ∀ groups, r.sub = .f12 groups → groups ≤ 1114112 ∧
      ∀ c, (groupSearchW bytes r.base c 0 groups).1 = groupSearch bytes r.base c 0 groups ∧
        (groupSearchW bytes r.base c 0 groups).2 ≤ 21

end LeanGtk.Spec
