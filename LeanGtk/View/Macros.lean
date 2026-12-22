import LeanGtk.View.Binding

/-!
# Field binding target (Plan.md §5.2–§5.3)

The `bind%` syntax in `LeanGtk.Dev.ViewMacros` expands into this pure operation.
Only the getter runs on the view snapshot. Each edit updates the model supplied
at dispatch, preserving any intervening changes to sibling fields.
-/

namespace LeanGtk

/-- Construct a binding from a field projection and its structure update. -/
def Binding.ofField {σ α : Type} (snapshot : σ) (get : σ → α) (set : σ → α → σ) :
    Binding α (Update σ) :=
  ⟨get snapshot, fun value current => set current value⟩

end LeanGtk
