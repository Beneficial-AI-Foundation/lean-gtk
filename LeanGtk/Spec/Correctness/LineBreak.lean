import LeanGtk.Text.Break

/-! # Greedy paragraph breaking (Plan.md §4.4 T-4) -/

namespace LeanGtk.Spec

open LineBreak

/-- PRIMARY SPEC
Flattening the output lines recovers the original measured clusters in order and
reassembling their text preserves all characters, including trailing spaces (T-4). -/
def line_break_partition : Prop :=
  ∀ limit, (∀ xs, (breakLines limit xs).flatten.flatten = xs) ∧
    ∀ advance s,
      String.join ((breakLines limit (measureText advance s)).flatten.flatten.map Cluster.text) = s

/-- PRIMARY SPEC
Segments have no internal opportunities and every segment boundary is permitted.
Every output line is nonempty, stays within the limit unless it contains just one
unbreakable segment and never crosses a mandatory break (T-4). -/
def line_break_valid : Prop :=
  ∀ limit xs, Segmented xs (breakLines limit xs).flatten ∧
    ∀ line ∈ breakLines limit xs,
      line ≠ [] ∧ (lineWidth line ≤ limit ∨ line.length = 1) ∧ Joined mandatory line

/-- PRIMARY SPEC
Each nonfinal line takes the longest permitted prefix. Unless the break is mandatory,
adding the next segment and any further segments would exceed the limit (T-4). -/
def line_break_longest : Prop :=
  ∀ limit xs pre row b tail post,
    breakLines limit xs = pre ++ row :: (b :: tail) :: post →
    ∀ a, row.getLast? = some a →
      mandatory a b = true ∨ ∀ extra : Line, limit < lineWidth (row ++ b :: extra)

/-- SECONDARY SPEC
The reported line width includes every original cluster advance exactly once (T-4). -/
def line_break_width : Prop :=
  ∀ line, lineWidth line = width Cluster.advance line.flatten

end LeanGtk.Spec
