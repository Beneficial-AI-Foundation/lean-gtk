import LeanGtk.Text.Fast.Segments

/-! # Contextual segment generation (Plan.md §4.4 T-4, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For any projection of items to text, consuming scalar boundary flags directly
gives exactly the reference segments with all item data intact (T-4, P-1). -/
def fastSegments_eq : Prop :=
  @LineBreak.segmentsBy = @LineBreak.segmentsFast

/-- PRIMARY SPEC
The fused pass cuts at every permitted item boundary in full paragraph context
and preserves the complete input sequence (T-4). -/
def fastSegments_context : Prop :=
  ∀ {α : Type} (text : α → String) (xs : List α),
    let result := LineBreak.segmentsFast text xs
    LineBreak.SegmentedBy text xs result ∧ result.flatten = xs

end LeanGtk.Spec
