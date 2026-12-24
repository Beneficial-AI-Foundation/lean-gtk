import LeanGtk.Tree.Reconcile
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Keyed sibling resolution (Plan.md §4.7 V-3, §5.3)

Index the preceding sibling block once. The first repeated explicit key in
declaration order switches the entire new block to positional identity. The
retained declarations still contain the original keys for reporting. Returning
to unique keys starts new keyed lifetimes because the resolved paths differ.
-/

namespace LeanGtk.Keyed

variable {μ : Type}

private def keyHash : Value → UInt64
  | .int i => hash i
  | .string s => hash s
  | v => hash v.toText

local instance : Hashable Value := ⟨keyHash⟩

private def scan (seen : Std.HashSet Value) : List Value → Option Value
  | [] => none
  | k :: ks => if k ∈ seen then some k else scan (seen.insert k) ks

private theorem scan_none (s : Std.HashSet Value) (ks : List Value) :
    scan s ks = none ↔ ks.Nodup ∧ ∀ k ∈ ks, k ∉ s := by
  induction ks generalizing s with
  | nil => simp [scan]
  | cons k ks ih =>
    rw [scan]
    split
    · simp_all
    · simp only [ih,List.nodup_cons,List.forall_mem_cons,Std.HashSet.mem_insert]
      grind

/-- Explicit keys only. Unkeyed children never conflict. -/
def keys (xs : Array (Node μ)) : List Value := xs.toList.filterMap Node.key

/-- Report the first repeat, even if more conflicts follow in the block. -/
def duplicate? (xs : Array (Node μ)) : Option Value := scan ∅ (keys xs)

private def scanCounted (seen : Std.HashSet Value) : List Value → Option Value × Nat
  | [] => (none,1)
  | k :: ks =>
    if k ∈ seen then (some k,1) else
      let r := scanCounted (seen.insert k) ks
      (r.1,r.2 + 1)

private theorem scanCounted_spec (s : Std.HashSet Value) (ks : List Value) :
    (scanCounted s ks).1 = scan s ks ∧ (scanCounted s ks).2 ≤ ks.length + 1 := by
  induction ks generalizing s with
  | nil => simp [scanCounted,scan]
  | cons k ks ih =>
    rw [scanCounted,scan]
    split
    · simp
    · have h := ih (s.insert k)
      simp only [List.length_cons]
      exact ⟨h.1,by omega⟩

/-- `duplicate?` with the number of children and keys it looks at. -/
def duplicateCounted (xs : Array (Node μ)) : Option Value × Nat :=
  let r := scanCounted ∅ (keys xs)
  (r.1,xs.size + r.2)

/-- The counted scan gives the same answer and visits each child at most twice. -/
theorem duplicateCounted_spec (xs : Array (Node μ)) :
    (duplicateCounted xs).1 = duplicate? xs ∧ (duplicateCounted xs).2 ≤ 2 * xs.size + 1 := by
  have h := scanCounted_spec ∅ (keys xs)
  have l : (keys xs).length ≤ xs.size := by
    simpa [keys] using List.length_filterMap_le Node.key xs.toList
  exact ⟨h.1,by simp only [duplicateCounted]; omega⟩

/-- The duplicate scan accepts exactly the blocks with distinct explicit keys. -/
theorem duplicate_none (xs : Array (Node μ)) :
    duplicate? xs = none ↔ (keys xs).Nodup := by simp [duplicate?,scan_none]

/-- Entries used by the old sibling index. -/
def entries (xs : Array (Retained μ)) : List (Value × Retained μ) :=
  xs.toList.filterMap fun r => r.key.map (fun k => (k,r))

/-- Select keyed candidates independently of position. Unkeyed siblings and
ambiguous blocks use their original indices. -/
def resolve : Reconcile.Resolver μ := fun old xs =>
  match duplicate? xs with
  | some _ => {select := fun i _ => ⟨old[i]?,none⟩}
  | none =>
    let index := Std.HashMap.ofList (entries old)
    ⟨fun i v => match v.key with
      | some k => ⟨index[k]?,some k⟩
      | none => ⟨old[i]?,none⟩,true⟩

/-- The exact old candidate reaches the recursive call at the new index. -/
theorem resolve_keep (old : Array (Retained μ)) (xs : Array (Node μ))
    (r : Retained μ) (v : Node μ) (i : Nat) (k : Value)
    (ho : ((entries old).map Prod.fst).Nodup) (hn : (keys xs).Nodup)
    (hm : r ∈ old) (hr : r.key = some k) (hv : v.key = some k) :
    resolve old xs i v = ⟨some r,some k⟩ := by
  have h : (k,r) ∈ entries old :=
    List.mem_filterMap.mpr ⟨r,by simpa using hm,by simp [hr]⟩
  have hp : (entries old).Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa [List.Nodup,List.pairwise_map] using ho
  simp only [resolve,(duplicate_none xs).mpr hn,hv]
  rw [Std.HashMap.getElem?_ofList_of_mem (by simp : (k == k) = true) hp h]

/-- One positional fallback warning per ambiguous block, identifying its parent. -/
structure Duplicate where
  parent : IdPath
  key : Value
  deriving DecidableEq, Repr

/-- Find a conflict among the immediate children of a retained parent. -/
def conflict? (r : Retained μ) : Option Duplicate :=
  (scan ∅ (r.children.toList.filterMap Retained.key)).map (Duplicate.mk r.id.path)

/-- Collect fallback warnings in preorder, without reconstructing the view. -/
def collect (r : Retained μ) (acc : Array Duplicate) : Array Duplicate :=
  let a := match conflict? r with
    | none => acc
    | some d => acc.push d
  r.children.attach.foldl (fun out child => collect child.val out) a
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases r
  simp at h ⊢
  omega

/-- Positional fallback warnings for the whole tree. -/
def diagnostics (r : Retained μ) : Array Duplicate := collect r #[]

/-- A keyed update, including all warnings. -/
structure Output (μ : Type) where
  tree : Retained μ
  warnings : Array Duplicate

/-- Reconcile a validated declaration and report ambiguous sibling blocks. -/
def run (old : Option (Retained μ)) (v : Node μ) : Output μ :=
  let tree := Reconcile.withResolver resolve old v
  ⟨tree,diagnostics tree⟩

/-- Check declaration budgets before constructing the new tree and indices. -/
def checked (lim : Limits) (old : Option (Retained μ)) (v : Node μ) : Result (Output μ) := do
  v.validate lim
  return run old v

/-- The retained child keys produce exactly the conflict from the new declaration. -/
theorem conflict_atPath (old : Option (Retained μ)) (v : Node μ) (p : IdPath) :
    conflict? (Reconcile.atPath resolve old v p) =
      (duplicate? v.children).map (Duplicate.mk p) := by
  have h : ∀ r : Retained μ, r.shape.key = r.key := by intro r; rw [Retained.shape]
  have hk : ∀ r : Retained μ, keys r.shape.children = r.children.toList.filterMap Retained.key := by
    intro r
    simp [keys,Retained.shape_children,List.filterMap_map,Function.comp_def,h]
  unfold conflict? duplicate?
  rw [← hk,Reconcile.atPath_shape,Reconcile.atPath_id]
  rfl

private theorem collect_mem (r : Retained μ) (a : Array Duplicate) (d : Duplicate)
    (h : d ∈ a ∨ conflict? r = some d) : d ∈ collect r a := by
  rw [collect]
  apply Array.foldl_induction (fun _ out => d ∈ out)
  · split <;> simp_all <;> grind
  · intro i b hb
    exact collect_mem _ _ _ (.inl hb)
termination_by sizeOf r
decreasing_by
  have ht := r.children.attach[i].property
  have hlt := Array.sizeOf_lt_of_mem ht
  cases r
  simp only [Retained.mk.sizeOf_spec] at hlt ⊢
  omega

/-- The warning attached to a conflicting block survives traversal of every child. -/
theorem diagnostic_mem (r : Retained μ) (d : Duplicate) (h : conflict? r = some d) :
    d ∈ diagnostics r := collect_mem r #[] d (.inr h)

end LeanGtk.Keyed
