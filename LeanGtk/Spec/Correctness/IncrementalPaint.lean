import LeanGtk.Tree.Fast.Paint

/-! # Retained node paint (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Spec

open IncrementalPaint

/-- PRIMARY SPEC
P-3. A retained node hits exactly when its identity, effective clip, opacity,
local drawing commands and ordered child outputs are unchanged. Its returned
commands equal fresh compilation of those inputs. -/
def incremental_paint_lookup : Prop :=
  ∀ (old : Option Entry) (k : Local) (children : List DisplayList) (e : Entry),
    (lookup old k children = some e ↔ old = some e ∧ e.key = k ∧ e.children = children) ∧
    (lookup old k children = some e → e.commands = k.compile children)

/-- PRIMARY SPEC
P-3. Given correct child outputs, refreshing any slot gives this subtree's
full reference display list and makes the same request a hit. -/
def incremental_paint_update : Prop :=
  ∀ (old : Option Entry) (t : PaintedTree) (children : List DisplayList),
    children = childLists t →
    let e := update old (localOf t) children
    e.commands = t.displayList ∧ lookup (some e) (localOf t) children = some e

/-- SECONDARY SPEC
P-3. When the traversal proves that the ordered child outputs stayed
unchanged, checking only this node produces the very same entry. -/
def incremental_paint_local : Prop :=
  ∀ (old : Entry) (k : Local) (children : List DisplayList),
    old.children = children → old.updateLocal k = update (some old) k children

end LeanGtk.Spec
