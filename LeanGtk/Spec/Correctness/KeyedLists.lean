import LeanGtk.Tree.Keyed

/-! # Keyed child continuity (Plan.md §4.7 V-3, §5.3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
An old sibling can occur anywhere. After arbitrary insertions, moves and deletions
its new slot receives that entire subtree as candidate and preserves live state
when the identity still agrees (V-3). -/
def keyed_keep : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ) (p : IdPath)
    (r : Retained μ) (child : Node μ) (j : Nat) (k : Value),
    ((Keyed.entries (Retained.previous old)).map Prod.fst).Nodup →
    (Keyed.keys v.children).Nodup →
    r ∈ Retained.previous old → r.key = some k →
    v.children[j]? = some child → child.key = some k → r.id = child.identity p j →
    ∃ now, (Reconcile.atPath Keyed.resolve old v p).children[j]? = some now ∧
      now = Reconcile.atPath Keyed.resolve (some r) child r.id.path ∧
      now.id = r.id ∧ now.state = r.state

/-- PRIMARY SPEC
A duplicate anywhere in a block emits a warning for its resolved parent path
and forces every slot in that block to use position (V-3). -/
def keyed_duplicate : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ) (p : IdPath),
    ¬(Keyed.keys v.children).Nodup →
    ∃ k, Keyed.duplicate? v.children = some k ∧
      ⟨p,k⟩ ∈ Keyed.diagnostics (Reconcile.atPath Keyed.resolve old v p) ∧
      ∀ i n, Keyed.resolve (Retained.previous old) v.children i n =
        ⟨(Retained.previous old)[i]?,none⟩

end LeanGtk.Spec
