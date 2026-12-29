import LeanGtk.Spec.Correctness.Editing
import LeanGtk.Spec.Correctness.Focus

namespace LeanGtk.Proofs

/-- Undo in a text field with one line gives back exactly what was there. After a step of editing
that succeeded, undo restores the text, the cursor and the selection from before this step, if at
least one step may be remembered. Redo after an undo that had a step to take back, and undo after a
redo that had one to repeat, give back everything, with all remembered steps. There are never more
remembered steps than the limit (1,000 by default). Text areas with several lines have a history of
their own, which is not covered. -/
theorem editing_history : LeanGtk.Spec.editing_history := sorry

/-- The Tab key goes through all controls of the tab order in a circle. The order has each control
once. Tab goes to the next one and from the last to the first, and Shift+Tab goes back the same way.
From any control, and also when none has the keyboard, some number of Tab presses, not more than
there are controls, leads to each control of the order. A program that uses the Tab key for
something else is not covered. -/
theorem focus_cycle : LeanGtk.Spec.focus_cycle := sorry

end LeanGtk.Proofs
