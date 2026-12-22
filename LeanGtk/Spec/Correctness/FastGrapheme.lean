import LeanGtk.Text.Fast.Grapheme

/-! # ASCII segmentation and property caches (Plan.md §4.4 T-2, T-4, T-8, §8.4 P-1, P-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
A cached singleton is exactly the input scalar, selected only for ASCII
Other, Control or LF with no Indic conjunct state (T-2, P-3). -/
def fast_grapheme_singleton : Prop :=
  ∀ c : Char, Grapheme.Fast.singleton? c =
    if c.toNat < 128 ∧
      (Unicode.graphemeBreak c.toNat = "Other" ∨ Unicode.graphemeBreak c.toNat = "Control" ∨
        Unicode.graphemeBreak c.toNat = "LF") ∧ Unicode.indicConjunctBreak c.toNat = "None"
    then some (String.singleton c) else none

/-- PRIMARY SPEC
The fast cluster array preserves every extended grapheme boundary and
the exact original cluster text for every input (T-2, P-1). -/
def fast_grapheme_clusters : Prop :=
  Grapheme.clusters = Grapheme.clustersFast

/-- PRIMARY SPEC
The cached line-break class equals the Unicode table at every index (T-4, P-3). -/
def fast_grapheme_line_break : Prop := Unicode.lineBreak = Unicode.lineBreakFast

/-- PRIMARY SPEC
The cached general category equals the Unicode table at every index (T-4, P-3). -/
def fast_grapheme_category : Prop := Unicode.generalCategory = Unicode.generalCategoryFast

/-- PRIMARY SPEC
The cached East Asian width equals the Unicode table at every index (T-4, P-3). -/
def fast_grapheme_width : Prop := Unicode.eastAsianWidth = Unicode.eastAsianWidthFast

/-- PRIMARY SPEC
The cached pictographic flag equals the Unicode table at every index (T-4, P-3). -/
def fast_grapheme_pictographic : Prop :=
  Unicode.extendedPictographic = Unicode.extendedPictographicFast

/-- PRIMARY SPEC
The cached directional class equals the Unicode table at every index (T-8, P-3). -/
def fast_grapheme_direction : Prop := Unicode.bidiClass = Unicode.bidiClassFast

end LeanGtk.Spec
