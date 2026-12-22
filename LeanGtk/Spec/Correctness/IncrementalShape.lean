import LeanGtk.Text.Fast.Reshape

/-! # Incremental simple shaping (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. For any prior checkpoint, shaping after an edit returns all the same
glyph records, metrics and fallback choices or the same error as fresh shaping. -/
def incremental_shape_get : Prop :=
  ∀ {lim : Limits} (fonts : Fallback lim) (old : Option (TextReshape.Cache fonts))
    (size : Len) (text : String),
    (TextReshape.get fonts old size text).map Prod.fst = shape fonts size text

end LeanGtk.Spec
