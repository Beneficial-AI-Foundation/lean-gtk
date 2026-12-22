import LeanGtk.Text.Unicode.Grapheme

/-! # Extended grapheme cluster partition (Plan.md §4.4 T-2) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-2. Extended grapheme clusters partition every string. Concatenating them in order
recovers the exact input, and none of the clusters is empty. -/
def grapheme_partition : Prop :=
  ∀ s : String, String.join (Grapheme.clusters s).toList = s ∧
    ∀ g ∈ Grapheme.clusters s, g ≠ ""

end LeanGtk.Spec
