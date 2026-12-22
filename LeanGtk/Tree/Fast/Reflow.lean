import LeanGtk.Tree.Node
import LeanGtk.Text.Fast.Editor

/-!
# Multiline selection and resize (Plan.md §4.12 P-1, P-3, §8.3 S5)

Resolve the visual against the original buffer. Resizing never changes the
document. Select after a single layout pass, or reuse an already certified
paragraph at the same width. The raw selector works for arbitrary layouts,
including those with a stale or manually constructed paragraph.
-/

namespace LeanGtk.EditorVisual
variable {lim : Limits}

private def selection (visual : Option EditorVisual) (text : String) :
    Option (Point × Navigate.ResultPosition) := do
  let v ← visual
  if v.text != text then none else some (v.scroll,⟨v.anchor,v.caret,v.affinity,none⟩)

/-- Fuse selection with resize without relying on any invariant of the base. -/
def reflowFast (visual : Option EditorVisual) (base : EditorLayout lim) (size : Size) :
    EditorLayout lim :=
  IncrementalEditor.reflow base size (selection visual base.buffer.text)

/-- Reuse a prepared paragraph whenever the clamped width is unchanged. -/
def reflowPrepared (visual : Option EditorVisual) (base : IncrementalEditor.Prepared lim)
    (size : Size) : EditorLayout lim :=
  base.reflow size (selection visual base.layout.buffer.text)

private theorem resize_text (base : EditorLayout lim) (size : Size) :
    (base.resize size).buffer.text = base.buffer.text := by
  unfold EditorLayout.resize
  split <;> rfl

/-- Function equality for a local compiler substitution in routing and painting. -/
theorem reflow_eq_fast : @reflow = @reflowFast := by
  funext lim visual base size
  cases visual with
  | none => exact (IncrementalEditor.reflow_none base size).symm
  | some v =>
    unfold reflow reflowFast selection
    simp only [Id.run, bind, pure, Option.bind, resize_text]
    split
    · exact (IncrementalEditor.reflow_none base size).symm
    · exact (IncrementalEditor.reflow_some base size v.scroll _).symm

/-- Every prepared selection, including a stale or absent visual, gives the
reference result for the supplied base layout. -/
theorem reflow_prepared_eq (visual : Option EditorVisual) (base : IncrementalEditor.Prepared lim)
    (size : Size) :
    reflowPrepared visual base size = reflow visual base.layout size := by
  rw [reflow_eq_fast]
  exact base.reflow_eq size _

end LeanGtk.EditorVisual
