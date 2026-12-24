import LeanGtk.View.Basic
import LeanGtk.Tree.Reconcile

/-!
# One-entry view memoisation (Plan.md §4.7 V-6, §8.2)

Each cache belongs to a particular function from a complete input to a view.
A caller changing a captured dependency must use a cache for the new function.
Only the declarative roots are cached. Every frame still reconciles them with
the current retained state and the current sibling policy.
-/

namespace LeanGtk

variable {κ μ : Type}

/-- The cached forest is certified for one input of exactly this builder. -/
structure Memo (buildView : κ → View μ) where
  /-- The input that the nodes were built from. -/
  key : κ
  /-- The nodes of the block, ready to be reused. -/
  nodes : Array (Node μ)
  valid : nodes = (buildView key).nodes

/-- Insert the isolated cached block at the current sibling position. -/
def Memo.view {buildView : κ → View μ} (entry : Memo buildView) : View μ :=
  ⟨fun acc => (⟨⟩, acc ++ entry.nodes)⟩

/-- Materialize a block on a cold start or key change. Only a lawful key match
can return the previous forest, including its closures. -/
def memo [BEq κ] [LawfulBEq κ] (buildView : κ → View μ) (key : κ)
    (cache : Option (Memo buildView) := none) : Memo buildView :=
  match cache with
  | some entry =>
    if entry.key == key then entry else ⟨key, (buildView key).nodes, rfl⟩
  | none => ⟨key, (buildView key).nodes, rfl⟩

namespace Memo

variable [BEq κ] [LawfulBEq κ] (buildView : κ → View μ)

/-- A matching key returns the old entry without rebuilding its nodes. -/
theorem hit (entry : Memo buildView) :
    memo buildView entry.key (some entry) = entry := by simp [memo]

/-- The lookup always yields the entry for the current key. -/
theorem lookup (key : κ) (cache : Option (Memo buildView)) :
    memo buildView key cache = ⟨key, (buildView key).nodes, rfl⟩ := by
  cases cache with
  | none => rfl
  | some entry =>
    rcases entry with ⟨k, ns, rfl⟩
    by_cases h : k = key
    · subst k; simp [memo]
    · simp [memo, h]

/-- A cached block appends the freshly built roots, preserving all prior siblings. -/
theorem append (key : κ) (cache : Option (Memo buildView)) (prior : Array (Node μ)) :
    ((memo buildView key cache).view.run prior).2 = prior ++ (buildView key).nodes := by
  rw [lookup]
  rfl

/-- Every handler and property in the emitted array agrees with a fresh build. -/
theorem nodes_eq (key : κ) (cache : Option (Memo buildView)) :
    (memo buildView key cache).view.nodes = (buildView key).nodes := by
  rw [ViewM.nodes, append, Array.empty_append]

/-- Single-root extraction preserves the empty, singleton and grouped cases. -/
theorem one_eq (key : κ) (cache : Option (Memo buildView)) :
    (memo buildView key cache).view.one = (buildView key).one := by
  exact congrArg (fun ns : Array (Node μ) => if h : ns.size = 1 then ns[0] else Node.group ns)
    (nodes_eq buildView key cache)

/-- V-6 applies to any sibling resolver and any live state, including state
changed since the entry was created. -/
theorem retained_eq (key : κ) (cache : Option (Memo buildView))
    (resolve : Reconcile.Resolver μ) (old : Option (Retained μ)) :
    Reconcile.withResolver resolve old (memo buildView key cache).view.one =
      Reconcile.withResolver resolve old (buildView key).one := by rw [one_eq]

/-- Rechecking under the current budget gives the same error or retained tree. -/
theorem checked_eq (key : κ) (cache : Option (Memo buildView))
    (lim : Limits) (old : Option (Retained μ)) :
    reconcileChecked lim old (memo buildView key cache).view.one =
      reconcileChecked lim old (buildView key).one := by rw [one_eq]

end Memo
end LeanGtk
