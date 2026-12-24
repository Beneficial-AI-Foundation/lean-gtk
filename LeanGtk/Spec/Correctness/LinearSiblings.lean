import LeanGtk.Tree.KeyedCounted

/-! # Steps of keyed reconciliation (Plan.md §4.1 S-6, §4.7 V-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The counted twin of keyed reconciliation builds exactly the tree of the real definition. If no
block of the new view has children with a key beside children without one, it takes at most five
steps for each node of the new view and four for each node of the previous window (S-6).
A hash table operation counts as one step. That compiled code prepares the index of a block only
once, as the definition is written, is tested and not proved. -/
def reconcile_linear : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ),
    (Keyed.counted old v).1 = Reconcile.withResolver Keyed.resolve old v ∧
    (v.mixed = 0 → (Keyed.counted old v).2 ≤ 5 * v.count + 4 * Retained.countOld old)

/-- SECONDARY SPEC
The bound for every view. A block that mixes children with and without a key can take an old child
twice, by its key and by its position, so the part of the previous window doubles with each such
block on the way from the root to a leaf (S-6). -/
def reconcile_steps : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ),
    (Keyed.counted old v).2 ≤ 5 * v.count + 2 ^ v.mixed * (4 * Retained.countOld old)

end LeanGtk.Spec
