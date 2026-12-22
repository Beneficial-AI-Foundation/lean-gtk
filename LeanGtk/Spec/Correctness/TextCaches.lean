import LeanGtk.Text.Fast.ShapeCache

/-! # Shaping cache guarantees (Plan.md §4 P-3, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. Every hit is exactly the complete freshly shaped run. Reading a hit
returns that run and leaves the cache unchanged. -/
def shape_cache_lookup : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ShapeCache fonts slots bytes) (size : Len) (text : String) (run : ShapedRun lim),
    c.lookup size text = some run →
    shape fonts size text = .ok run ∧ c.get size text = (.ok run, c)

/-- PRIMARY SPEC
P-3. Cached shaping agrees with fresh shaping on successes and errors.
Every successful request that fits is available on the next lookup. -/
def shape_cache_get : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ShapeCache fonts slots bytes) (size : Len) (text : String),
    (c.get size text).1 = shape fonts size text ∧
    ∀ run, shape fonts size text = .ok run → 0 < slots → text.utf8ByteSize ≤ bytes →
      (c.get size text).2.lookup size text = some run

/-- PRIMARY SPEC
P-3. Invalidating a string removes every size and preserves all other
lookups. Resetting the font chain leaves no hits at all. -/
def shape_cache_invalidate : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ShapeCache fonts slots bytes) (size : Len) (text edited : String) (next : Fallback lim),
    (c.invalidate edited).lookup size text =
      (if text = edited then none else c.lookup size text) ∧
    (c.reset next).lookup size text = none

/-- SECONDARY SPEC
P-3. The number of entries and total source bytes stay within the
configured bounds. Each run contains one record per source scalar. -/
def shape_cache_bounds : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ShapeCache fonts slots bytes),
    c.entries.length ≤ slots ∧
    (c.entries.map (fun e => e.text.utf8ByteSize)).sum ≤ slots * bytes ∧
    ∀ e ∈ c.entries, e.run.glyphs.length = e.text.length

end LeanGtk.Spec
