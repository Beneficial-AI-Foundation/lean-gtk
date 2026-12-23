import LeanGtk.Tree.Fast.Arena

/-! # Dense retained tree guarantees (Plan.md §4.7 V-1, V-2, §4.12 P-2, P-5, §8.4) -/

namespace LeanGtk.Spec
open TreeArena

/-- PRIMARY SPEC
Installing or clearing a retained tree preserves the arena invariant and
recovers the entire installed tree. Direct state lookup agrees with recursive
lookup at every path, including nonexistent paths (P-2, V-1). -/
def arena_tree : Prop :=
  ∀ {μ : Type} (a : Arena μ) next path,
    WellFormed (replace a next).rows ∧ TreeArena.abs (replace a next) = next ∧
      stateAt a path = (TreeArena.abs a).bind (fun t => t.stateAt path)

/-- PRIMARY SPEC
Checked arena updates reproduce keyed reconciliation, including all errors
and duplicate-key diagnostics. A successful update preserves the invariant
and retires all previous handles (P-2, P-5, V-2). -/
def arena_checked : Prop :=
  ∀ {μ : Type} lim (a : Arena μ) v,
    (checked lim a v).map (fun u => (TreeArena.abs u.arena,u.warnings)) =
      (Keyed.checked lim (TreeArena.abs a) v).map (fun u => (some u.tree,u.warnings)) ∧
    ∀ u, checked lim a v = .ok u → WellFormed u.arena.rows ∧
      ∀ path h, handleAt a path = some h → resolve u.arena h = none

/-- PRIMARY SPEC
Exactly the paths in the installed tree yield handles. Each issued handle
resolves to that node's full payload. After replacement, even after any
number of clears or slot reuses, it resolves to nothing (P-5). -/
def arena_handles : Prop :=
  ∀ {μ : Type} (a : Arena μ) path,
    (handleAt a path = none ↔ Retained.prior (TreeArena.abs a) path = none) ∧
    ∀ h, handleAt a path = some h →
      (∃ t r, Retained.prior (TreeArena.abs a) path = some t ∧ resolve a h = some r ∧
        r = row t r.children) ∧
      ∀ next later, resolve (List.foldl replace (replace a next) later) h = none

end LeanGtk.Spec
