import LeanGtk.Text.Fast.ParagraphCache

/-! # Paragraph cache guarantees (Plan.md §4 P-3, §4.4 T-6, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. Every hit is the full layout of the freshly shaped text at exactly
the requested style. Reading a hit leaves the cache unchanged. -/
def paragraph_cache_lookup : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes) (size : Len) (text : String)
    (style : ParagraphStyle) (p : Paragraph lim),
    c.lookup size text style = some p →
      (∃ run, shape fonts size text = .ok run ∧ p = Paragraph.layout run style) ∧
      c.get size text style = (.ok p, c)

/-- PRIMARY SPEC
P-3. Rewrapping or starting cold returns exactly the result of shaping
and laying out the paragraph, including any error. A fitting success
is available for immediate reuse. -/
def paragraph_cache_get : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes) (size : Len) (text : String) (style : ParagraphStyle),
    (c.get size text style).1 =
      (shape fonts size text).map (fun run => Paragraph.layout run style) ∧
    ∀ run, shape fonts size text = .ok run → 0 < slots → text.utf8ByteSize ≤ bytes →
      (c.get size text style).2.lookup size text style = some (Paragraph.layout run style)

/-- PRIMARY SPEC
P-3. Invalidation removes exactly the requested text, size and style keys.
Changing the fallback chain clears every layout. -/
def paragraph_cache_invalidate : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes) (size : Len) (text : String) (style : ParagraphStyle)
    (drop : Len → String → ParagraphStyle → Bool) (next : Fallback lim),
    (c.invalidate drop).lookup size text style =
      (if drop size text style then none else c.lookup size text style) ∧
    (c.reset next).lookup size text style = none

/-- SECONDARY SPEC
P-3, T-6. The number of layouts and total source bytes are bounded.
Each stored set of lines partitions the corresponding shaped run. -/
def paragraph_cache_bounds : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes),
    c.entries.length ≤ slots ∧
    (c.entries.map (fun e => e.text.utf8ByteSize)).sum ≤ slots * bytes ∧
    ∀ e ∈ c.entries, e.paragraph.lines.flatMap TextLine.clusters = e.run.clusters

end LeanGtk.Spec
