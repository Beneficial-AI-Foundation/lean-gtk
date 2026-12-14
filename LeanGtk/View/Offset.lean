import LeanGtk.Tree.Reconcile
import LeanGtk.View.Map

/-! # View displacement (Plan.md §4.5, §4.8 A-7, §5.6)

Offsets translate a whole presented subtree in logical window coordinates.
They leave measurement and the allocation of sibling slots unchanged. The
direction follows the pointer in both left-to-right and right-to-left views.
-/

namespace LeanGtk

variable {μ ν : Type}

/-- Translate each emitted root by the given displacement. Repeated offsets
add. Keep a zero declaration when animating back to the original position. -/
def ViewM.offset (v : ViewM μ PUnit) (byPoint : Point) : View μ :=
  v.mapNodes fun n =>
    {n with props.offset := some (n.props.offset.getD ⟨0,0⟩ + byPoint)}

/-- Namespace form of the offset modifier. -/
abbrev View.offset (v : View μ) (byPoint : Point) : View μ := ViewM.offset v byPoint

/-- Remapping handlers cannot move the view. -/
theorem Node.mapMessages_offset (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).props.offset = n.props.offset := by
  rw [Node.mapMessages_eq]

/-- An identity match retains the current declaration's displacement. -/
theorem Reconcile.atPath_offset (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    (atPath resolve old n p).props.offset = n.props.offset := by
  rw [atPath]
  rfl

end LeanGtk
