import LeanGtk.App.Fast.Update

/-! # Certified retained updates (Plan.md §4.7 V-3/V-6, §8.4 P-1/P-3) -/

namespace LeanGtk.Spec
open UpdateSession

/-- PRIMARY SPEC
P-1, P-3, V-6. The combined cache agrees with full reconciliation and
compilation on every input. Repeating a clean key reuses the entire cache. -/
def update_session : Prop :=
  ∀ {κ μ α : Type} [BEq κ] [LawfulBEq κ] (make : κ → Result (Node μ))
    (draw : Retained μ → Result (α × PaintedTree)),
    (∀ key (prior : Prior make draw),
      (step key prior).map Updated.frame = reference make draw key prior.view.current) ∧
    (∀ c : Cache make draw, step c.view.key (.clean c) = .ok ⟨c,.unchanged rfl⟩)

/-- PRIMARY SPEC
V-3. Every change describes the actual live and resulting root children.
An unchanged tree needs no edits. An emitted batch replays in the target
order with minimal relocations. Fallback requires an ineligible block. -/
def update_session_moves : Prop :=
  ∀ {μ : Type} {old : Option (Retained μ)} {tree : Retained μ} (change : Change old tree),
    let before := Retained.previous old
    let after := tree.children
    let xs := before.toList.filterMap Retained.key
    let ys := after.toList.filterMap Retained.key
    let eligible := xs.length = before.size ∧ ys.length = after.size ∧ xs.Nodup ∧ ys.Nodup
    match change with
    | .unchanged _ => old = some tree
    | .planned none _ => ¬ eligible
    | .planned (some batch) _ =>
      eligible ∧ batch.replay xs = some ys ∧
        ∀ moved, KeyedMoves.Trace xs ys xs ys moved → batch.moves.length ≤ moved.length

/-- PRIMARY SPEC
P-1, P-3, V-5. A complete application snapshot including the current
command batch agrees with the standard keyed pipeline, even on an edit. -/
def update_session_snapshot : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} [BEq σ] [LawfulBEq σ] (cfg : Snapshot.Context lim)
    (p : Program σ μ ε ρ) (prior : Snapshot.Incremental.Prior cfg p) (b : Snapshot.Batch σ μ ε),
    (Snapshot.Incremental.step cfg p prior b).map Prod.fst =
      Snapshot.buildWith Snapshot.keyed cfg p prior.view.current b

end LeanGtk.Spec
