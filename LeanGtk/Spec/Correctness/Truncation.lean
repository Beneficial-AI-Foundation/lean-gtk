import LeanGtk.Text.Truncate

/-! # Grapheme truncation at a measured width (Plan.md §4.4 T-9) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every successful result fits and preserves the original line start and baseline.
A fitting line is unchanged. An overflowing line keeps the longest complete
cluster prefix that can precede the shaped ellipsis (T-9). -/
def truncation_fit : Prop :=
  ∀ (lim : Limits) (l out : TextLine lim) (r : ShapedRun lim) (w : Len) (a : TextAlignment),
    l.truncate r w a = .ok out →
    out.width ≤ w ∧ out.start = l.start ∧ out.baseline = l.baseline ∧
    ((l.width ≤ w ∧ out = l) ∨
     (w < l.width ∧ out.x = Paragraph.offset a w.units.toNat out.advance ∧
      ∃ mark k, shape r.fonts r.fontSize "…" = .ok mark ∧ k < l.clusters.length ∧
        out.clusters = l.clusters.take k ++ mark.clusters ∧
        ∀ n, n ≤ l.clusters.length →
          Truncate.width (l.clusters.take n) + mark.advance ≤ w.units.toNat → n ≤ k))

/-- PRIMARY SPEC
On shaped input, the output consists of a proper prefix of the original extended
graphemes and exactly the U+2026 suffix, even for a multi-scalar grapheme (T-9). -/
def truncation_text : Prop :=
  ∀ (lim : Limits) (fonts : Fallback lim) (size : Len) (text : String) (r : ShapedRun lim)
    (w : Len) (a : TextAlignment) (out : TextLine lim),
    shape fonts size text = .ok r → w.units < (r.advance : Int) → r.truncate w a = .ok out →
    ∃ k, k < (Grapheme.clusters text).size ∧
      out.clusters.map ShapedCluster.text =
        (Grapheme.clusters text).toList.take k ++ (Grapheme.clusters "…").toList

/-- SECONDARY SPEC
When truncation is required and the shaped ellipsis itself is too wide, report
the explicit width error (T-9). -/
def truncation_reject : Prop :=
  ∀ (lim : Limits) (r mark : ShapedRun lim) (l : TextLine lim) (w : Len) (a : TextAlignment),
    0 ≤ w → w < l.width → shape r.fonts r.fontSize "…" = .ok mark →
    w.units.toNat < mark.advance → l.truncate r w a = .error Truncate.tooNarrow

end LeanGtk.Spec
