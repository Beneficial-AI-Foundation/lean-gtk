import LeanGtk.Text.Fast.CachedLayout

/-! # Editor layout refinement (Plan.md §4.4 T-3, T-4, T-6, §4.12 P-3, §8.3 S5) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. Cached layout returns exactly the editor geometry or error of fresh
layout, including the complete buffer, affinity, scroll and caret. -/
def cached_layout_make : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes) (b : TextBuffer lim)
    (v : Size) (size height : Len) (prev : Point) (side : Affinity),
    (CachedLayout.make c b v size height prev side).1 =
      EditorLayout.make fonts b v size height prev side

/-- PRIMARY SPEC
P-3. A prepared string model preserves its input and returns the exact
result of segmentation followed by fresh editor layout, including errors. -/
def cached_layout_string : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} {slots bytes : Nat}
    (c : ParagraphCache fonts slots bytes) (text : String)
    (v : Size) (size height : Len) (prev : Point) (side : Affinity),
    let m := CachedLayout.ofString c text v size height prev side
    m.text = text ∧ m.result = (do
      let b ← TextBuffer.ofString lim text
      EditorLayout.make fonts b v size height prev side)

end LeanGtk.Spec
