import LeanGtk.Core.Limits

/-! # Levels and nodes of a tree (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

The declared view, the retained tree, the measured and the placed layout, the painted nodes and the display
list are different types with the same shape: a node and its children. One measure serves all of them, so that
a bound can be carried from one stage to the next. The two functions here are specifications. No stage
computes them.
-/

namespace LeanGtk

/-- A type of trees: the children of a node, each smaller than the node. -/
class Nested (α : Type) where
  /-- The children in order. -/
  kids : α → List α
  /-- Some measure shows that descending ends. It is not a parameter, because a message type can have its
  own `SizeOf`, and the levels of a view must not depend on that. -/
  ends : ∃ size : α → Nat, ∀ (t : α), ∀ c ∈ kids t, size c < size t

namespace Nested

variable {α β : Type} [Nested α] [Nested β]

private noncomputable def size (t : α) : Nat := (Nested.ends (α := α)).choose t

private theorem smaller (t : α) : ∀ c ∈ kids t, size c < size t := (Nested.ends (α := α)).choose_spec t

/-- To prove a claim for every tree, prove it for a node whose children have it. -/
theorem induct {P : α → Prop} (step : ∀ t, (∀ c ∈ kids t, P c) → P t) (t : α) : P t :=
  step t fun c _ => induct step c
termination_by size t
decreasing_by exact smaller t c (by assumption)

/-- The nodes of a tree. -/
inductive Part (t : α) : α → Prop where
  | self : Part t t
  | kid {a c : α} : Part t a → c ∈ kids a → Part t c

/-- What is in a child is in the tree. -/
theorem Part.up {t c a : α} (mem : c ∈ kids t) (h : Part c a) : Part t a := by
  induction h with
  | self => exact .kid .self mem
  | kid _ inside ih => exact .kid ih inside

/-- The number of levels, the root included. A leaf has one. -/
def depth (t : α) : Nat := 1 + ((kids t).attach.map fun c => depth c.val).foldl max 0
termination_by size t
decreasing_by exact smaller t _ c.property

/-- The number of nodes, the root included. -/
def nodes (t : α) : Nat := 1 + ((kids t).attach.map fun c => nodes c.val).sum
termination_by size t
decreasing_by exact smaller t _ c.property

private theorem foldl_max (xs : List Nat) (a n : Nat) :
    xs.foldl max a ≤ n ↔ a ≤ n ∧ ∀ x ∈ xs, x ≤ n := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,Nat.max_le,List.forall_mem_cons,and_assoc]

/-- A tree has at most so many levels if each child has one less. -/
theorem depth_le {t : α} {n : Nat} : depth t ≤ n+1 ↔ ∀ c ∈ kids t, depth c ≤ n := by
  rw [depth,Nat.add_comm,Nat.add_le_add_iff_right,foldl_max]
  simp

/-- There is always a level. -/
theorem depth_pos (t : α) : 0 < depth t := by rw [depth]; omega

/-- A child has fewer levels. -/
theorem depth_kid {t c : α} (h : c ∈ kids t) : depth c < depth t := by
  have pos := depth_pos t
  obtain ⟨n,eq⟩ : ∃ n, depth t = n+1 := ⟨depth t-1,by omega⟩
  have := depth_le.mp (Nat.le_of_eq eq) c h
  omega

/-- The sum over the children without the membership proofs. -/
theorem nodes_eq (t : α) : nodes t = 1 + ((kids t).map nodes).sum := by
  rw [nodes]; simp

/-- Two trees whose children have the same numbers of levels have the same number of levels. -/
theorem depth_congr {t : α} {u : β} (h : (kids t).map depth = (kids u).map depth) :
    depth t = depth u := by
  rw [depth,depth]
  simp only [List.map_attach_eq_pmap,List.pmap_eq_map,h]

/-- The same for the numbers of nodes. -/
theorem nodes_congr {t : α} {u : β} (h : (kids t).map nodes = (kids u).map nodes) :
    nodes t = nodes u := by rw [nodes_eq,nodes_eq,h]

private theorem le_sum {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The levels are never more than the nodes. -/
theorem depth_nodes (t : α) : depth t ≤ nodes t := by
  rw [nodes_eq,Nat.add_comm]
  refine depth_le.mpr fun c mem => ?_
  exact Nat.le_trans (depth_nodes c) (le_sum (List.mem_map_of_mem mem))
termination_by size t
decreasing_by exact smaller t _ mem

/-- The tree is within the two limits that every accepted tree obeys. -/
def Fits (lim : Limits) (t : α) : Prop := depth t ≤ lim.treeDepth ∧ nodes t ≤ lim.nodes

/-- A tree of the same shape is within the same limits. -/
theorem Fits.congr {lim : Limits} {t : α} {u : β} (h : Fits lim t)
    (same : depth u = depth t ∧ nodes u = nodes t) : Fits lim u := by
  unfold Fits
  rw [same.1,same.2]
  exact h

/-! ### Loops over the children -/

/-- A loop that ended without an error keeps what each round keeps. The claim is about the elements so far. -/
theorem loop_ok {ε γ δ : Type} {f : γ → δ → Except ε (ForInStep δ)} {xs : List γ} {a b : δ}
    (I : List γ → δ → Prop) (start : I [] a)
    (step : ∀ front x a s, x ∈ xs → I front a → f x a = .ok s → ∃ v, s = .yield v ∧ I (front ++ [x]) v)
    (ok : forIn xs a f = .ok b) : I xs b := by
  have go (front rest : List γ) (a : δ) (sub : ∀ x ∈ rest, x ∈ xs) (h : I front a)
      (ok : forIn rest a f = .ok b) : I (front ++ rest) b := by
    induction rest generalizing front a with
    | nil => cases ok; rwa [List.append_nil]
    | cons x rest ih =>
      rw [List.forIn_cons] at ok
      cases one : f x a with
      | error => rw [one] at ok; contradiction
      | ok s =>
        rw [one] at ok
        obtain ⟨v,rfl,h⟩ := step front x a s (sub x (.head _)) h one
        have := ih (front ++ [x]) v (fun y mem => sub y (.tail _ mem)) h ok
        simpa using this
  exact go [] xs a (fun _ mem => mem) start ok

/-- The same for a loop that can stop early: the claim is then about a front part of the elements. -/
theorem loop_front {ε γ δ : Type} {f : γ → δ → Except ε (ForInStep δ)} {xs : List γ} {a b : δ}
    (I : List γ → δ → Prop) (start : I [] a)
    (step : ∀ front x a s, x ∈ xs → I front a → f x a = .ok s →
      s = .done a ∨ ∃ v, s = .yield v ∧ I (front ++ [x]) v)
    (ok : forIn xs a f = .ok b) : ∃ front rest, xs = front ++ rest ∧ I front b := by
  have go (front rest : List γ) (a : δ) (eq : xs = front ++ rest) (h : I front a)
      (ok : forIn rest a f = .ok b) : ∃ front rest, xs = front ++ rest ∧ I front b := by
    induction rest generalizing front a with
    | nil => cases ok; exact ⟨front,[],eq,h⟩
    | cons x rest ih =>
      rw [List.forIn_cons] at ok
      cases one : f x a with
      | error => rw [one] at ok; contradiction
      | ok s =>
        rw [one] at ok
        rcases step front x a s (by simp [eq]) h one with rfl | ⟨v,rfl,h⟩
        · cases ok; exact ⟨front,_,eq,h⟩
        · exact ih (front ++ [x]) v (by simp [eq]) h ok
  exact go [] xs a rfl start ok

/-- An error of a loop is the error of one round. -/
theorem loop_error {ε γ δ : Type} {f : γ → δ → Except ε (ForInStep δ)} {xs : List γ} {a : δ} {e : ε}
    (bad : forIn xs a f = .error e) : ∃ x a, f x a = .error e := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at bad
    cases one : f x a with
    | error => rw [one] at bad; cases bad; exact ⟨x,a,one⟩
    | ok s =>
      rw [one] at bad
      cases s with
      | done => contradiction
      | yield => exact ih bad

/-- A loop that carries membership proofs it does not use is the plain loop. -/
theorem loop_attach {ε γ δ : Type} (xs : Array γ) (f : γ → δ → Except ε (ForInStep δ)) (a : δ) :
    forIn xs.attach a (fun c a => f c.val a) = forIn xs a f := by
  have h : xs.attach.map Subtype.val = xs := Array.attach_map_subtype_val xs
  conv => rhs; rw [← h,Array.forIn_map]

end Nested
end LeanGtk
