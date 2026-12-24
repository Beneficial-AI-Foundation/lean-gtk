import LeanGtk.Tree.Keyed

/-!
# Incremental reconciliation (Plan.md §4.7 V-1, V-2, V-6, §8.4 P-1, P-3)

A clean retained result is a fixed point of reconciliation with its own
declaration. A live edit invalidates that shortcut but leaves the declaration
available. Tie the cache to the checked builder, including captured inputs
such as limits, and to the sibling policy.
-/

namespace LeanGtk.IncrementalReconcile

open Reconcile
variable {μ κ : Type}

/-- A policy that reselects each reconciled child at its original path when
the declaration repeats, regardless of the first pass's candidates. -/
structure Policy (μ : Type) where
  resolve : Resolver μ
  stable : ∀ (prior live : Array (Retained μ)) (xs : Array (Node μ)) (i : Nat)
    (child : Node μ) (r : Retained μ),
    live.map Retained.shape = xs → live[i]? = some r → r.shape = child →
    resolve live xs i child = ⟨some r, (resolve prior xs i child).key⟩

/-- Positional reconciliation always reselects the same slot. -/
def positional : Policy μ where
  resolve := Reconcile.positional
  stable := by
    intro prior live xs i child r _ hr _
    simp [Reconcile.positional,hr]

private theorem entry_keys (live : Array (Retained μ)) :
    (Keyed.entries live).map Prod.fst = Keyed.keys (live.map Retained.shape) := by
  simp only [Keyed.entries, Keyed.keys, Array.toList_map, List.map_filterMap, List.filterMap_map]
  congr 1
  funext r
  rw [Function.comp_apply, Retained.shape]
  dsimp only
  cases r.key <;> rfl

/-- The window policy also handles unkeyed children and duplicate-key fallback. -/
def keyed : Policy μ where
  resolve := Keyed.resolve
  stable := by
    intro prior live xs i child r hm hr hs
    cases hd : Keyed.duplicate? xs with
    | some _ => simp [Keyed.resolve,hd,hr]
    | none =>
      cases hk : child.key with
      | none => simp [Keyed.resolve,hd,hk,hr]
      | some k =>
        have hn := (Keyed.duplicate_none xs).mp hd
        have ho : ((Keyed.entries live).map Prod.fst).Nodup := by rw [entry_keys,hm]; exact hn
        have hrk : r.key = some k := by rw [← hs, Retained.shape] at hk; exact hk
        rw [Keyed.resolve_keep live xs r child i k ho hn (Array.mem_of_getElem? hr) hrk hk]
        simp [Keyed.resolve,hd,hk]

private theorem repeat_at (p : Policy μ) (old : Option (Retained μ)) (n : Node μ)
    (path : IdPath) :
    let r := atPath p.resolve old n path
    atPath p.resolve (some r) n path = r := by
  let r := atPath p.resolve old n path
  have hc : (atPath p.resolve (some r) n path).children = r.children := by
    apply Array.ext_getElem?
    intro i
    rw [atPath_child]
    have h : r.children[i]? = _ := atPath_child p.resolve old n path i
    cases he : n.children[i]? with
    | none => rw [he] at h; exact h.symm
    | some child =>
      rw [he] at h
      let slot := p.resolve (Retained.previous old) n.children i child
      let t := atPath p.resolve slot.old child (path.child i slot.key)
      change r.children[i]? = some t at h
      have hm : r.children.map Retained.shape = n.children := by
        rw [← Retained.shape_children, show r.shape = n from atPath_shape ..]
      have keep := p.stable (Retained.previous old) r.children n.children i child t
        hm h (atPath_shape ..)
      simp only [Option.map_some, Retained.previous, keep, h]
      exact congrArg some (repeat_at p slot.old child (path.child i slot.key))
  have hs : nextState (some r) (n.idAt path) n.initialState = r.state := by
    simp [nextState, show r.id = n.idAt path from atPath_id ..]
  change atPath p.resolve (some r) n path = r
  rw [atPath] at hc ⊢
  dsimp only [Retained.ofNode] at hc
  rw [hc, hs]
  unfold r
  rw [atPath]
  rfl
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? he)
  cases n
  simp at h ⊢
  omega

/-- A second pass with the identical declaration preserves the entire tree. -/
theorem repeat_eq (p : Policy μ) (old : Option (Retained μ)) (n : Node μ) :
    let r := withResolver p.resolve old n
    withResolver p.resolve (some r) n = r :=
  repeat_at p old n _

/-- Successful declaration and retained result for one complete input.
A checked builder can include validation and its budget in the captured function. -/
structure Entry (p : Policy μ) (make : κ → Result (Node μ)) where
  key : κ
  node : Node μ
  tree : Retained μ
  valid : make key = .ok node
  stable : withResolver p.resolve (some tree) node = tree

/-- Keep the dirty flag together with the source of live state. A clean hit can
only read the certified tree. After an edit supply the current tree via dirty. -/
inductive Prior (p : Policy μ) (make : κ → Result (Node μ)) where
  | cold (old : Option (Retained μ))
  | clean (entry : Entry p make)
  | dirty (entry : Entry p make) (current : Option (Retained μ))

variable {p : Policy μ} {make : κ → Result (Node μ)}

/-- The precise input to full reconciliation, including external live edits. -/
def Prior.current : Prior p make → Option (Retained μ)
  | .cold old => old
  | .clean e => some e.tree
  | .dirty _ old => old

private def install (p : Policy μ) (make : κ → Result (Node μ)) (key : κ)
    (old : Option (Retained μ)) (n : Node μ) (h : make key = .ok n) : Entry p make :=
  ⟨key,n,withResolver p.resolve old n,h,repeat_eq ..⟩

private def rebuild (p : Policy μ) (make : κ → Result (Node μ)) (key : κ)
    (old : Option (Retained μ)) : Result (Entry p make) :=
  match h : make key with
  | .error e => .error e
  | .ok n => .ok (install p make key old n h)

/-- Use the complete builder input as a lawful memo key. A clean match skips
both passes. A dirty match skips building but resolves against the edited tree.
Changed keys and cold starts use the ordinary builder and resolver. -/
def step [BEq κ] [LawfulBEq κ] (p : Policy μ) (make : κ → Result (Node μ)) (key : κ)
    (prior : Prior p make) : Result (Entry p make) :=
  match prior with
  | .cold old => rebuild p make key old
  | .clean e => if e.key == key then .ok e else rebuild p make key (some e.tree)
  | .dirty e old =>
    if e.key == key then .ok (install p make e.key old e.node e.valid)
    else rebuild p make key old

private theorem rebuild_eq (p : Policy μ) (make : κ → Result (Node μ)) (key : κ)
    (old : Option (Retained μ)) :
    (rebuild p make key old).map Entry.tree =
      (make key).map (withResolver p.resolve old) := by
  unfold rebuild
  split <;> rename_i h <;> simp only [h] <;> rfl

/-- The retained tree, including handlers, or the exact builder error is
identical to a full rebuild and reconciliation against the current state. -/
theorem step_eq [BEq κ] [LawfulBEq κ] (p : Policy μ) (make : κ → Result (Node μ))
    (key : κ) (prior : Prior p make) :
    (step p make key prior).map Entry.tree =
      (make key).map (withResolver p.resolve prior.current) := by
  cases prior with
  | cold old => exact rebuild_eq ..
  | clean e =>
    simp only [step, Prior.current]
    split
    · rename_i h
      rw [← eq_of_beq h, e.valid]
      exact congrArg Except.ok e.stable.symm
    · exact rebuild_eq ..
  | dirty e old =>
    simp only [step, Prior.current]
    split
    · rename_i h
      rw [← eq_of_beq h, e.valid]
      rfl
    · exact rebuild_eq ..

end LeanGtk.IncrementalReconcile
