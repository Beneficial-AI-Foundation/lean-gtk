/-!
# A fold over a tree with an explicit stack (Plan.md §4.1 S-4, §6.3, review/PLAN.md §7c)

A recursion over a tree uses stack for each level. Below a check of `Limits.treeDepth` that is bounded. A tree
that an application has just built was not checked yet, so a function that runs before the check must not
recurse. `Walk.fold` is the plain recursion and the specification. `Walk.run` keeps the unfinished nodes in a
list on the heap, and every call in it is a tail call. `Walk.run_eq` shows that both are equal.
-/

namespace LeanGtk.Walk

variable {α β : Type}

/-- What the recursion needs to know of a type: the children of a value, and that they get smaller. -/
structure Shape (α : Type) where
  /-- The children in order. -/
  kids : α → Array α
  /-- Every child is smaller, so the tree is finite. The measure itself is never computed. -/
  ends : ∃ size : α → Nat, ∀ a, ∀ c ∈ kids a, size c < size a

/-- A measure of the tree, for proofs. -/
noncomputable def Shape.size (s : Shape α) : α → Nat := Classical.choose s.ends

/-- Every child is smaller. -/
theorem Shape.smaller (s : Shape α) : ∀ a, ∀ c ∈ s.kids a, s.size c < s.size a := Classical.choose_spec s.ends

/-- Induction on a tree. -/
theorem Shape.induct (s : Shape α) {P : α → Prop} (step : ∀ a, (∀ c ∈ s.kids a, P c) → P a) (a : α) : P a :=
  step a fun c _ => induct s step c
termination_by s.size a
decreasing_by exact s.smaller a c (by assumption)

/-- Build a result from the results of the children, from below. One call inside another for each level. -/
def fold (s : Shape α) (make : α → Array β → β) (a : α) : β :=
  make a ((s.kids a).attach.map fun c => fold s make c.val)
termination_by s.size a
decreasing_by exact s.smaller a _ c.property

/-- The recursion without the proofs of membership. -/
theorem fold_eq (s : Shape α) (make : α → Array β → β) (a : α) :
    fold s make a = make a ((s.kids a).map (fold s make)) := by
  rw [fold]
  simp

/-- A node that waits for the children from `next` on. -/
structure Frame (α β : Type) where
  /-- The node. -/
  node : α
  /-- Its children. -/
  below : Array α
  /-- The first child that was not visited. -/
  next : Nat
  /-- The results of the children before. -/
  done : Array β

-- Steps that a subtree takes: one to enter it, and one to leave it.
private noncomputable def cost (s : Shape α) (a : α) : Nat :=
  2 + ((s.kids a).attach.toList.map fun c => cost s c.val).sum
termination_by s.size a
decreasing_by exact s.smaller a _ c.property

private theorem cost_eq (s : Shape α) (a : α) : cost s a = 2 + ((s.kids a).toList.map (cost s)).sum := by
  rw [cost,← Array.toList_map,← Array.toList_map]
  simp

private noncomputable def left (s : Shape α) (f : Frame α β) : Nat :=
  1 + ((f.below.toList.drop f.next).map (cost s)).sum

private theorem left_child (s : Shape α) (f : Frame α β) (h : f.next < f.below.size) :
    left s f = cost s f.below[f.next] + left s {f with next := f.next + 1} := by
  simp only [left]
  rw [List.drop_eq_getElem_cons (by simpa using h),List.map_cons,List.sum_cons,Array.getElem_toList]
  omega

/-- Visit the children of the current node, then hand its result to the node above. `up` has the nodes above it,
nearest first. -/
@[specialize] def loop (s : Shape α) (make : α → Array β → β) (f : Frame α β) (up : List (Frame α β)) : β :=
  if h : f.next < f.below.size then
    let c := f.below[f.next]
    let below := s.kids c
    loop s make ⟨c,below,0,.mkEmpty below.size⟩ ({f with next := f.next + 1} :: up)
  else match up with
    | [] => make f.node f.done
    | g :: up => loop s make {g with done := g.done.push (make f.node f.done)} up
termination_by left s f + (up.map (left s)).sum
decreasing_by
  · rw [left_child s f h,cost_eq]
    simp only [left,List.drop_zero,List.map_cons,List.sum_cons]
    omega
  · simp only [left,List.map_cons,List.sum_cons]
    omega

/-- The same result as `fold`, with the unfinished nodes in a list instead of on the stack. -/
@[inline] def run (s : Shape α) (make : α → Array β → β) (a : α) : β :=
  let below := s.kids a
  loop s make ⟨a,below,0,.mkEmpty below.size⟩ []

private def finish (s : Shape α) (make : α → Array β → β) (f : Frame α β) : β :=
  make f.node (f.done ++ ((f.below.toList.drop f.next).map (fold s make)).toArray)

private def unwind (s : Shape α) (make : α → Array β → β) (b : β) : List (Frame α β) → β
  | [] => b
  | g :: up => unwind s make (finish s make {g with done := g.done.push b}) up

private theorem finish_child (s : Shape α) (make : α → Array β → β) (f : Frame α β)
    (h : f.next < f.below.size) :
    finish s make f = finish s make
      {f with next := f.next + 1, done := f.done.push (fold s make f.below[f.next])} := by
  simp only [finish]
  rw [List.drop_eq_getElem_cons (by simpa using h),List.map_cons,Array.getElem_toList]
  congr 1
  apply Array.ext'
  simp

private theorem finish_fresh (s : Shape α) (make : α → Array β → β) (a : α) (n : Nat) :
    finish s make ⟨a,s.kids a,0,.mkEmpty n⟩ = fold s make a := by
  rw [fold_eq]
  simp only [finish,List.drop_zero]
  congr 1
  apply Array.ext'
  simp

private theorem loop_eq (s : Shape α) (make : α → Array β → β) (f : Frame α β) (up : List (Frame α β)) :
    loop s make f up = unwind s make (finish s make f) up := by
  induction f, up using loop.induct s make with
  | case1 f up h c below ih =>
    rw [loop.eq_def,dite_eq_left_of_eq_true (eq_true h)]
    refine ih.trans ?_
    rw [unwind,finish_child s make f h]
    simp only [below,finish_fresh,c]
  | case2 f h =>
    rw [loop.eq_def,dite_eq_right_of_eq_false (eq_false h)]
    simp [unwind,finish,List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
  | case3 f h g up ih =>
    rw [loop.eq_def,dite_eq_right_of_eq_false (eq_false h)]
    refine ih.trans ?_
    rw [unwind]
    simp [finish,List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

/-- The loop and the recursion agree for every tree and every function. -/
theorem run_eq (s : Shape α) (make : α → Array β → β) (a : α) : run s make a = fold s make a := by
  rw [run,loop_eq,unwind,finish_fresh]

/-- Pushing the children of a node onto a list of work, first child first. -/
theorem foldr_cons {γ δ : Type} (g : γ → δ) (xs : List γ) (rest : List δ) :
    xs.foldr (fun x rest => g x :: rest) rest = xs.map g ++ rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih]; rfl

/-- The children together are smaller than their array. -/
theorem sum_sizeOf_lt {γ : Type} [SizeOf γ] (xs : Array γ) :
    (xs.toList.map sizeOf).sum < sizeOf xs := by
  obtain ⟨xs⟩ := xs
  have : (xs.map sizeOf).sum < sizeOf xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp; omega
  simp
  omega

end LeanGtk.Walk
