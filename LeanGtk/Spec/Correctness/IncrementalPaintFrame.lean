import LeanGtk.Tree.Fast.PaintFrame

/-! # Retained tree paint across arbitrary edits (Plan.md §4.12 P-1/P-3, §8.4) -/

namespace LeanGtk.Spec
open IncrementalPaint

/-- PRIMARY SPEC
P-3. Starting with any coherent snapshot or none, the new root commands
equal full compilation of the current tree, even after structural edits. -/
def paint_frame_refresh : Prop :=
  ∀ (old : Option Snapshot) (t : PaintedTree),
    (refresh old t).val.entry.commands = t.displayList

/-- PRIMARY SPEC
P-3. Every root hit retains the previous entry, and repeating a frame
always hits irrespective of the edits preceding that frame. -/
def paint_frame_hit : Prop :=
  ∀ (old : Option Snapshot) (t : PaintedTree),
    ((refresh old t).val.hit →
      ∃ prev, old = some prev ∧ (refresh old t).val.entry = prev.val.entry) ∧
    (refresh (some (refresh old t)) t).val.hit = true

/-- PRIMARY SPEC
P-1. Incremental compilation and rendering preserve the complete clipped
destination and the fresh frame on every uniform background. -/
def paint_frame_render : Prop :=
  ∀ (old : Option Snapshot) (t : PaintedTree) (clip : IRegion) (s : Surface) (bg : Rgba),
    (IncrementalPaint.render old t clip s).1 = t.render clip s ∧
    frame (refresh old t).val.entry.commands bg s = frame t.displayList bg s

end LeanGtk.Spec
