import LeanGtk.Text.Paragraph

/-! # Measured left-to-right paragraphs (Plan.md §4.4 T-4, T-6, T-7) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-7. A run's measured advance is the sum of the advances of its glyphs.
This holds for individual lines too. The line advances sum to the run advance
for every wrap limit, alignment and minimum line height. -/
def paragraph_advance : Prop :=
  ∀ (lim : Limits) (r : ShapedRun lim) (s : ParagraphStyle),
    r.advance = (r.glyphs.map ShapedGlyph.advance).sum ∧
    (∀ l : TextLine lim, l.advance = (l.glyphs.map ShapedGlyph.advance).sum) ∧
    ((Paragraph.layout r s).lines.map TextLine.advance).sum = r.advance

/-- SECONDARY SPEC
T-4, T-6. Placed lines preserve the shaped clusters in order and use a maximal
greedy packing of indivisible segments, respecting compulsory breaks. Empty input
and a final separator receive a final empty line. -/
def paragraph_breaks : Prop :=
  ∀ (lim : Limits) (r : ShapedRun lim) (s : ParagraphStyle),
    let ls := (Paragraph.layout r s).lines
    ls.flatMap TextLine.clusters = r.clusters ∧
    (r.clusters = [] → ls.map TextLine.clusters = [[]]) ∧
    ∃ rows, LineBreak.Packed Paragraph.mandatory (LineBreak.width ShapedCluster.advance)
        (Paragraph.limit r s.width) r.segments rows ∧
      ls.map TextLine.clusters = rows.map List.flatten ++
        (if rows.isEmpty || r.clusters.getLast?.any ShapedCluster.hardBreak then [[]] else [])

/-- SECONDARY SPEC
T-6, T-7. Every paragraph has at least one line. Its positive line height meets
the requested minimum and contains the first baseline. The lines advance by one
line height and account for contiguous grapheme indices and alignment offsets. -/
def paragraph_position : Prop :=
  ∀ (lim : Limits) (r : ShapedRun lim) (s : ParagraphStyle),
    let p := Paragraph.layout r s
    (0 < p.metrics.height ∧ s.lineHeight ≤ p.metrics.height ∧
      0 ≤ p.metrics.baseline ∧ p.metrics.baseline ≤ p.metrics.height) ∧
    p.lines ≠ [] ∧ Paragraph.Positioned s.alignment p.size.w.units.toNat p.metrics.height
      0 p.metrics.baseline r.clusters p.lines

end LeanGtk.Spec
