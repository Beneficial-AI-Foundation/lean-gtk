import LeanGtk.Graphics.Fast.TripleCursor

/-! # Bounded triple-row cursor (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every image and row index the machine-word cursor emits exactly the
same bytes as the unrolled 3× row expansion. This includes raw channels
above alpha, empty and invalid rows, and source offsets outside the
machine-word range (P-1, R-8, R-NES-8). -/
def triple_cursor : Prop :=
  Image.Fast.Triple.row = Image.Fast.TripleCursor.row

end LeanGtk.Spec
