import LeanGtk.Tree.Transaction

/-! # Transactions on stable presentation identities (Plan.md §4.8 A-6) -/

namespace LeanGtk.Spec

open Transactions

/-- PRIMARY SPEC
A-6. An owner receives animation for a channel exactly when it occurs in
both laid-out trees with the same retained identity and lifetime throughout
its ancestry, the typed attribute differs, and either an explicit action or
a changed local or inherited key requests animation. -/
def transaction_channels : Prop :=
  ∀ (μ : Type) (lim : Limits) (prior next : Lifecycle.Session μ)
    (before after : LaidOut μ lim) (p q : ControlInput) (old current : Snapshot),
    snapshot prior before p = .ok old → snapshot next after q = .ok current →
    ∀ (explicit : Option Animation) (owner : Lifecycle.Owner) (k : Anim.Attribute),
      (∃ tx, (owner,tx) ∈ compute old current explicit ∧ k ∈ tx.channels) ↔
      ∃ x y, Occurs prior p x before [] ∧ Occurs next q y after [] ∧
        x.lineage = y.lineage ∧ y.scope.owner = owner ∧
        x.values.get k ≠ y.values.get k ∧
        (explicit.isSome = true ∨ ∃ pair ∈ slots x y, pair.1.value ≠ pair.2.value)

/-- PRIMARY SPEC
A-6. For each matched pair the first changed modifier wins, nearest node
and innermost slot first. If none changed the explicit request applies.
The effective descriptor respects reduce motion and is absent on unchanged
channels. -/
def transaction_scope : Prop :=
  ∀ (x y : Entry) (explicit : Option Animation) (k : Anim.Attribute) (a : Animation),
    (implicitRequest x y = some a ↔
      ∃ p pre post, slots x y = pre ++ p :: post ∧ p.1.value ≠ p.2.value ∧
        (∀ q ∈ pre, q.1.value = q.2.value) ∧ p.2.animation = a) ∧
    ((transaction explicit x y).animation k = some a ↔
      x.values.get k ≠ y.values.get k ∧ ∃ b, (implicitRequest x y <|> explicit) = some b ∧
        Anim.ReduceMotion.resolve y.reduceMotion b = a)

/-- SECONDARY SPEC
A-6. Matched entries retain both model targets even when no animation is
selected, so unchanged live tracks can continue after an unrelated update. -/
def transaction_matches : Prop :=
  ∀ (old current : Snapshot) (explicit : Option Animation)
    (owner : Lifecycle.Owner) (tx : Anim.Transaction),
    (owner,tx) ∈ compute old current explicit ↔
      ∃ x ∈ old.entries, ∃ y ∈ current.entries, x.lineage = y.lineage ∧
        y.scope.owner = owner ∧ transaction explicit x y = tx

end LeanGtk.Spec
