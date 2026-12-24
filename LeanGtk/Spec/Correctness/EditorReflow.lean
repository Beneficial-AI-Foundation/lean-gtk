import LeanGtk.Tree.Fast.Reflow

/-! # Visual editor selection equivalence (Plan.md §4.12 P-1, P-3, §8.3 S5) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1. Fusing resize and selection produces the same entire layout for any
base editor, even if its paragraph is stale or the visual text mismatches. -/
def editor_reflow : Prop :=
  @EditorVisual.reflow = @EditorVisual.reflowFast

/-- PRIMARY SPEC
P-3. A prepared editor can reuse the wrapped paragraph at matching width
without changing geometry, scroll, affinity or any other output field. -/
def editor_reflow_prepared : Prop :=
  ∀ {lim : Limits} (visual : Option EditorVisual) (e : IncrementalEditor.Prepared lim) (size : Size),
    EditorVisual.reflowPrepared visual e size = EditorVisual.reflow visual e.layout size

end LeanGtk.Spec
