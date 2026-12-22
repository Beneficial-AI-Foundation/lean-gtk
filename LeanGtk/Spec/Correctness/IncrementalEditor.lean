import LeanGtk.Text.Fast.Editor

/-! # Incremental editor guarantees (Plan.md §4.12 P-3, §8.3 S5) -/

namespace LeanGtk.Spec
open IncrementalEditor

/-- PRIMARY SPEC
P-3. For every prior cache and buffer selection, incremental preparation
returns the exact editor geometry, shaped run and paragraph or the fresh error. -/
def incremental_editor_make : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} (cache : Cache fonts) (b : TextBuffer lim)
    (v : Size) (size height : Len) (prev : Point) (side : Affinity),
    (make cache b v size height prev side).1.map Prepared.layout =
      EditorLayout.make fonts b v size height prev side

/-- PRIMARY SPEC
P-3. The controlled model keeps the requested string even on failure and
agrees with creating a fresh buffer followed by fresh editor layout. -/
def incremental_editor_string : Prop :=
  ∀ {lim : Limits} {fonts : Fallback lim} (cache : Cache fonts) (text : String)
    (v : Size) (size height : Len) (prev : Point) (side : Affinity),
    let m := ofString cache text v size height prev side
    m.text = text ∧ m.result.map Prepared.layout = (do
      let b ← TextBuffer.ofString lim text
      EditorLayout.make fonts b v size height prev side)

/-- PRIMARY SPEC
P-3. Updating the selection and scroll on a prepared viewport returns the
same complete layout as navigation with a fresh paragraph reflow. -/
def incremental_editor_select : Prop :=
  ∀ {lim : Limits} (e : Prepared lim) (prev : Point) (pos : Navigate.ResultPosition),
    e.select prev pos = Navigate.select {e.layout with scroll := prev} pos

end LeanGtk.Spec
