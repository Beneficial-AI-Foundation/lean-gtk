import LeanGtk.Tree.Fast.Moves

/-! # Keyed sibling move guarantees (Plan.md §4.7 V-3, §8.4) -/

namespace LeanGtk.Spec
open KeyedMoves

/-- PRIMARY SPEC
V-3, P-1. Executing the sibling batch yields the requested order. Only
departing identities are removed, only new ones inserted, and each relocated
key is a survivor outside the stationary subsequence. -/
def keyed_moves_replay : Prop :=
  ∀ (old new : List Value), old.Nodup → new.Nodup →
    let p := plan old new
    p.replay old = some new ∧
    p.remove = old.filter (fun k => !new.contains k) ∧
    p.insertions = new.filter (fun k => !old.contains k) ∧
    p.moves = new.filter (fun k => old.contains k && !(stationary old new).contains k)

/-- PRIMARY SPEC
V-3. No sequence of individual moves at arbitrary positions interleaved
with insertions and removals preserving surviving identities moves fewer
keys. The exact cost is the survivor count minus the longest common
subsequence length. -/
def keyed_moves_minimal : Prop :=
  ∀ (old new : List Value), old.Nodup → new.Nodup →
    let p := plan old new
    p.moves.length + (stationary old new).length = (new.filter old.contains).length ∧
    (∀ zs : List Value, zs.Sublist old → zs.Sublist new → zs.length ≤ (stationary old new).length) ∧
    (∀ moved : List Value, Trace old new old new moved → p.moves.length ≤ moved.length)

/-- SECONDARY SPEC
V-3. Planning on real siblings is enabled precisely for fully keyed
duplicate-free source and target blocks. Other blocks require fallback. -/
def keyed_moves_eligible : Prop :=
  ∀ {μ : Type} (old : Array (Retained μ)) (new : Array (Node μ)),
    let xs := old.toList.filterMap Retained.key
    let ys := Keyed.keys new
    forChildren? old new =
      if xs.length = old.size ∧ ys.length = new.size ∧ xs.Nodup ∧ ys.Nodup
      then some (plan xs ys) else none

end LeanGtk.Spec
