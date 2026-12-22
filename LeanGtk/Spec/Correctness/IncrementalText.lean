import LeanGtk.Text.Fast.Relayout

/-! # Incremental text layout (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. After any edit, layout from a hard-line checkpoint returns exactly the
fresh paragraph, including all shaped records, offsets, baselines and size. -/
def incremental_text_layout : Prop :=
  ∀ {lim : Limits} (old : Option (TextRelayout.Cache lim)) (run : ShapedRun lim)
    (style : ParagraphStyle),
    (TextRelayout.layout old run style).1 = Paragraph.layout run style

end LeanGtk.Spec
