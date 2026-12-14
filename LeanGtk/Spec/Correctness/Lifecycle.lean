import LeanGtk.Tree.Lifecycle

/-! # Lifetimes and task delivery (Plan.md §4.7 V-2) -/

namespace LeanGtk.Spec

open Lifecycle

/-- PRIMARY SPEC
In the actual output stream for a committed tree, each removed identity
disappears exactly once, each new one appears exactly once and all others
have no event. The callback is selected from the owning tree (V-2). -/
def lifecycle_events : Prop :=
  ∀ (μ : Type) (s : Session μ) (v : Option (Retained μ)) (i : NodeId),
    let b := roster v
    forId i (step s v).2 =
      if i ∈ s.current.ids then
        if i ∈ b.ids then [] else [event s.current .disappear i]
      else if i ∈ b.ids then [event b .appear i] else []

/-- PRIMARY SPEC
Starting with an empty window, projecting successive batches to one identity
gives an alternating sequence beginning with an appearance, if any (V-2). -/
def lifecycle_alternates : Prop :=
  ∀ (μ : Type) (i : NodeId) (bs : List (Roster μ)),
    Alternates false (history i (roster none) bs)
      (alive (bs.getLast?.getD (roster none)) i)

/-- PRIMARY SPEC
The task gate accepts a message exactly for a live owner of the same generation.
Removal revokes an issued ticket through all future snapshots (V-2). -/
def lifecycle_tasks : Prop :=
  ∀ (μ : Type) (s : Session μ) (t : Ticket) (msg : μ),
    (deliver s t msg = some msg ↔
      t.owner.id ∈ s.current.ids ∧ birth s t.owner.id = t.owner.birth) ∧
    (owner? s t.owner.id = some t.owner →
      ∀ (b : Roster μ) (later : List (Roster μ)), t.owner.id ∉ b.ids →
        deliver (later.foldl advance (advance s b)) t msg = none)

/-- SECONDARY SPEC
Moving a live identity within the window preserves its task owner (V-2). -/
def lifecycle_owner : Prop :=
  ∀ (μ : Type) (s : Session μ) (b : Roster μ) (i : NodeId),
    i ∈ s.current.ids → i ∈ b.ids → owner? (advance s b) i = owner? s i

end LeanGtk.Spec
