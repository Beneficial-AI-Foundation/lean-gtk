import LeanGtk.Text.Font.Cmap
import LeanGtk.Text.Shape

/-! # Work of a font for a text (Plan.md §4.1 S-6, §4.4 T-5, review/PLAN.md §7c, 7c.rec.cmap and 7c.rec.kern)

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

/-- PRIMARY SPEC
S-6, T-5. The distance of two glyphs comes from at most 1024 tables, whatever the font says, in the old table for
kerning and in the new one for positions (GPOS). A font with more is refused when it is read. Every search in such a
table halves the records. It reads at most one more than the binary logarithm of the size of the table, so 27 records
for a file of the default limit of 64 MiB. An accepted text has at most one glyph for each byte, and the simple shaper
asks once for each glyph, so the work for a whole text is bounded by its length and by nothing in the font but
these numbers. -/
def kerning_work : Prop :=
  (∀ n (k : Kern n), k.subs.size ≤ 1024) ∧
  (∀ n (g : Gpos n), (g.lookups.toList.map (·.offsets.count)).sum ≤ 1024) ∧
  (∀ size (s : RecordSpan size) (read : Nat → Result Nat) key, 0 < s.stride →
    (RecordSpan.searchW read key 0 s.count).1 = RecordSpan.search read key 0 s.count ∧
      (RecordSpan.searchW read key 0 s.count).2 ≤ Nat.log2 size + 1) ∧
  ∀ (lim : Limits) (fonts : Fallback lim) (size : Len) (text : String) (r : ShapedRun lim),
    shape fonts size text = .ok r → r.glyphs.length ≤ lim.paragraphBytes

end LeanGtk.Spec
