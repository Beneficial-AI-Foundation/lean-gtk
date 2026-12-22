import LeanGtk.Graphics.Fast.Transfer

/-! # Packed server uploads (Plan.md §4.3 R-10, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every server format, raw surface and damage rectangle, the packed
upload has exactly the reference bytes, including clipping, row order,
alpha handling and padding (P-1, R-10). -/
def packed_transfer : Prop :=
  Surface.rectBytes = Transfer.rectBytes

end LeanGtk.Spec
