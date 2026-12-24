import LeanGtk.Tree.Keyed

/-!
# Counted keyed reconciliation (Plan.md §4.1 S-6, §4.7 V-3)

A twin of `Reconcile.withResolver Keyed.resolve` that also returns a number of steps. One step is
one child or key that a scan looks at, one entry put into the index, one lookup, or one node built.
A hash table operation counts as one step, and so do the comparison of two keys and the
construction of one path component.

The twin prepares the index of a sibling block once, as `Reconcile.atPath` is written. That the
compiled program does the same is not a theorem. A definition with a bare function type once made
it build the index for every child (task 21.9), and the test suite `core.stress` watches for that.
-/

namespace LeanGtk

variable {μ : Type}

/-- Number of nodes in a declaration, the root included. -/
def Node.count (n : Node μ) : Nat :=
  1 + (n.children.attach.toList.map fun c => c.val.count).sum
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- Number of nodes in a retained tree, the root included. -/
def Retained.count (r : Retained μ) : Nat :=
  1 + (r.children.attach.toList.map fun c => c.val.count).sum
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- Number of nodes in the previous window. There is none before the first frame. -/
def Retained.countOld : Option (Retained μ) → Nat
  | none => 0
  | some r => r.count

/-- Some children of one block have a key and others have none. -/
def Node.mixes (n : Node μ) : Bool :=
  n.children.any (·.key.isSome) && n.children.any (·.key.isNone)

/-- The largest number of mixed blocks on one way from the root to a leaf. -/
def Node.mixed (n : Node μ) : Nat :=
  (if n.mixes then 1 else 0) + (n.children.attach.toList.map fun c => c.val.mixed).foldr max 0
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

namespace Keyed

attribute [local instance] instHashableValue

/-- `Keyed.resolve` with the steps that prepare the block. -/
def resolveCounted (old : Array (Retained μ)) (xs : Array (Node μ)) :
    Reconcile.Selector μ × Nat :=
  let (dup,steps) := duplicateCounted xs
  match dup with
  | some _ => ({select := fun i _ => ⟨old[i]?,none⟩},steps)
  | none =>
    let es := entries old
    let index := Std.HashMap.ofList es
    (⟨fun i v => match v.key with
      | some k => ⟨index[k]?,some k⟩
      | none => ⟨old[i]?,none⟩,true⟩,steps + old.size + es.length)

/-- `Reconcile.atPath` with this policy and the steps of the whole subtree. -/
def atPathCounted (old : Option (Retained μ)) (n : Node μ) (path : IdPath) : Retained μ × Nat :=
  let (select,prepared) := resolveCounted (Retained.previous old) n.children
  let out := n.children.attach.mapIdx fun i child =>
    let slot := select i child.val
    atPathCounted slot.old child.val (path.child i slot.key)
  (Retained.ofNode n path (Reconcile.nextState old (n.idAt path) n.initialState) (out.map Prod.fst),
    1 + prepared + n.children.size + (out.map Prod.snd).toList.sum)
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

/-- The reconciliation of a window with its number of steps. -/
def counted (old : Option (Retained μ)) (v : Node μ) : Retained μ × Nat :=
  atPathCounted old v (IdPath.root.child 0 v.key)

private theorem entries_length (old : Array (Retained μ)) : (entries old).length ≤ old.size := by
  simpa [entries] using List.length_filterMap_le
    (fun r : Retained μ => r.key.map (fun k => (k,r))) old.toList

private theorem resolveCounted_spec (old : Array (Retained μ)) (xs : Array (Node μ)) :
    (resolveCounted old xs).1 = resolve old xs ∧
      (resolveCounted old xs).2 ≤ 2 * xs.size + 1 + 2 * old.size := by
  have h := duplicateCounted_spec xs
  have e := entries_length old
  unfold resolveCounted resolve
  rw [← h.1]
  rcases hd : duplicateCounted xs with ⟨dup,steps⟩
  rw [hd] at h
  dsimp only at h ⊢
  cases dup with
  | some _ => exact ⟨rfl,by dsimp only; omega⟩
  | none => exact ⟨rfl,by dsimp only; omega⟩

/-- The counted twin builds the tree of the real definition. -/
theorem atPathCounted_eq (old : Option (Retained μ)) (n : Node μ) (path : IdPath) :
    (atPathCounted old n path).1 = Reconcile.atPath resolve old n path := by
  rw [atPathCounted,Reconcile.atPath]
  dsimp only
  rw [(resolveCounted_spec _ _).1]
  congr 1
  apply Array.ext
  · simp
  intro i hi hj
  have hn : i < n.children.size := by simpa using hi
  simp only [Array.getElem_map,Array.getElem_mapIdx,Array.getElem_attach]
  exact atPathCounted_eq _ n.children[i] _
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem hn)
  cases n
  simp only [Node.mk.sizeOf_spec] at h ⊢
  omega

/-! ### The bound -/

private theorem sum_le_of_subset {α : Type} (f : α → Nat) (xs ys : List α)
    (h : xs.Nodup) (hs : xs ⊆ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ ys := hs List.mem_cons_self
    rw [List.nodup_cons] at h
    have := ih (ys.erase x) h.2 fun a ha =>
      (List.mem_erase_of_ne (fun e : a = x => h.1 (e ▸ ha))).mpr (hs (List.mem_cons_of_mem _ ha))
    have e := (((List.perm_cons_erase hx).map f).sum_nat)
    simp only [List.map_cons, List.sum_cons] at e ⊢
    omega

-- Four for each old node less two, which pay for the scan of its place in the parent's block.
private def weight (r : Retained μ) : Nat := 4 * r.count - 2

private def share : Option (Retained μ) → Nat
  | none => 0
  | some r => weight r

private def block (old : Array (Retained μ)) : Nat := (old.toList.map weight).sum

private theorem weight_eq (r : Retained μ) : weight r = 2 + 2 * r.children.size + block r.children := by
  have pos : ∀ r : Retained μ, 1 ≤ r.count := by intro r; rw [Retained.count]; omega
  have aux (xs : List (Retained μ)) :
      4 * (xs.map Retained.count).sum = 2 * xs.length + (xs.map weight).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have := pos x
      simp only [List.map_cons,List.sum_cons,List.length_cons,weight] at ih ⊢
      omega
  have h := aux r.children.toList
  have c : r.count = 1 + (r.children.toList.map Retained.count).sum := by
    rw [Retained.count]
    simp only [Array.toList_attach,List.map_attachWith_eq_pmap,List.pmap_eq_map]
  simp only [Array.length_toList] at h
  simp only [block]
  rw [weight,c]
  omega

private theorem share_previous (old : Option (Retained μ)) :
    2 * (Retained.previous old).size + block (Retained.previous old) ≤ share old := by
  cases old with
  | none => simp [Retained.previous,block,share]
  | some r => simp only [Retained.previous,share,weight_eq]; omega

-- Children that take the old child at their own position.
private theorem positions {α : Type} (xs : List α) (old : List (Retained μ)) (p : α → Bool) :
    (xs.mapIdx fun i x => if p x then share old[i]? else 0).sum ≤ (old.map weight).sum := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapIdx_cons,List.sum_cons]
    cases old with
    | nil =>
      have := ih []
      simp [share] at this ⊢
      exact this
    | cons r rs =>
      have := ih rs
      have first : share (some r) = weight r := rfl
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.map_cons,List.sum_cons,first]
      split <;> omega

private theorem index_mem (es : List (Value × Retained μ)) (k : Value) (r : Retained μ)
    (h : (Std.HashMap.ofList es)[k]? = some r) : (k,r) ∈ es := by
  have aux (es : List (Value × Retained μ)) (m : Std.HashMap Value (Retained μ))
      (h : (m.insertMany es)[k]? = some r) :
      (k,r) ∈ es ∨ m[k]? = some r := by
    induction es generalizing m with
    | nil => exact .inr (by simpa using h)
    | cons e es ih =>
      rw [Std.HashMap.insertMany_cons] at h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i same
          cases h
          exact .inl (by rw [← eq_of_beq same]; exact List.mem_cons_self)
        · exact .inr h
  rcases aux es ∅ (by rwa [← Std.HashMap.ofList_eq_insertMany_empty]) with h | h
  · exact h
  · simp at h

-- Children that take the old child of their key, once for each key.
private theorem matches_le (old : Array (Retained μ)) (ks : List Value) (h : ks.Nodup) :
    (ks.map fun k => share (Std.HashMap.ofList (entries old))[k]?).sum ≤ block old := by
  have inside := index_mem (entries old)
  generalize Std.HashMap.ofList (entries old) = index at inside ⊢
  let hits := ks.filterMap fun k => index[k]?.map fun r => (k,r)
  have total : (ks.map fun k => share index[k]?).sum = (hits.map fun e => weight e.2).sum := by
    simp only [hits]
    clear h hits
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filterMap_cons]
      cases index[k]? <;> simp [share]
  have nodup : hits.Nodup := by
    have keys : (hits.map Prod.fst).Sublist ks := by
      simp only [hits]
      clear h total hits
      induction ks with
      | nil => simp
      | cons k ks ih =>
        rw [List.filterMap_cons]
        cases index[k]? with
        | none => exact ih.cons _
        | some r => exact ih.cons_cons _
    exact List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg _ eq)) (h.sublist keys)
  have found : hits ⊆ entries old := by
    intro e he
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp he
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hk
    exact inside k r hr
  have all : ((entries old).map fun e => weight e.2).sum ≤ block old := by
    unfold entries block
    generalize old.toList = rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.filterMap_cons]
      cases r.key <;> simp only [Option.map_none,Option.map_some,List.map_cons,List.sum_cons] <;> omega
  rw [total]
  exact Nat.le_trans (sum_le_of_subset _ _ _ nodup found) all

-- What the children of one block can take from the old block, together.
private theorem taken (old : Array (Retained μ)) (n : Node μ) :
    (n.children.toList.mapIdx fun i c => share (resolve old n.children i c).old).sum ≤
      2 ^ (if n.mixes then 1 else 0) * block old := by
  have free := positions n.children.toList old.toList
  cases hd : duplicate? n.children with
  | some k =>
    have h := free fun _ => true
    simp only [↓reduceIte,Array.getElem?_toList] at h
    have one := Nat.le_mul_of_pos_left (block old)
      (Nat.two_pow_pos (if n.mixes then 1 else 0))
    simp only [resolve,hd]
    exact Nat.le_trans h one
  | none =>
    have h := free fun c => c.key.isNone
    have m := matches_le old _ ((duplicate_none n.children).mp hd)
    simp only [Array.getElem?_toList] at h
    have parts : (n.children.toList.mapIdx fun i c => share (resolve old n.children i c).old).sum =
        (n.children.toList.mapIdx fun i c => if c.key.isNone then share old[i]? else 0).sum +
        ((keys n.children).map fun k =>
          share (Std.HashMap.ofList (entries old))[k]?).sum := by
      simp only [resolve,hd,keys]
      generalize Std.HashMap.ofList (entries old) = index
      have aux (xs : List (Node μ)) (f : Nat → Option (Retained μ)) :
          (xs.mapIdx fun i c => share (Reconcile.Slot.old (match c.key with
            | some k => ⟨index[k]?,some k⟩
            | none => ⟨f i,none⟩))).sum =
          (xs.mapIdx fun i c => if c.key.isNone then share (f i) else 0).sum +
            ((xs.filterMap Node.key).map fun k => share index[k]?).sum := by
        induction xs generalizing f with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.mapIdx_cons,List.sum_cons,List.filterMap_cons,ih fun i => f (i + 1)]
          cases x.key <;> simp <;> omega
      exact aux n.children.toList fun i => old[i]?
    rw [parts]
    cases hm : n.mixes with
    | true => simp only [↓reduceIte]; simp only [block] at m ⊢; omega
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Nat.pow_zero,Nat.one_mul]
      simp only [Node.mixes,Bool.and_eq_false_iff,Array.any_eq_false'] at hm
      rcases hm with hm | hm
      · have none : keys n.children = [] := by
          simp only [keys,List.filterMap_eq_nil_iff]
          intro c hc
          simpa using hm c (by simpa using hc)
        rw [none]
        simpa [block] using h
      · have zero : (n.children.toList.mapIdx fun i c =>
            if c.key.isNone then share old[i]? else 0).sum = 0 := by
          apply List.sum_eq_zero_iff_forall_eq_nat.mpr
          intro x hx
          obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hx
          exact ite_eq_right (hm _ (Array.mem_toList_iff.mp (List.getElem_mem hi)))
        rw [zero,Nat.zero_add]
        exact m

private theorem sums {α : Type} (xs : List α) (f c w : Nat → α → Nat) (k : Nat)
    (h : ∀ i x, x ∈ xs → f i x + 3 ≤ 5 * c i x + k * w i x) :
    (xs.mapIdx f).sum + 3 * xs.length ≤ 5 * (xs.mapIdx c).sum + k * (xs.mapIdx w).sum := by
  induction xs generalizing f c w with
  | nil => simp
  | cons x xs ih =>
    have one := h 0 x List.mem_cons_self
    have rest := ih (fun i => f (i + 1)) (fun i => c (i + 1)) (fun i => w (i + 1))
      fun i y hy => h (i + 1) y (List.mem_cons_of_mem _ hy)
    simp only [List.mapIdx_cons,List.sum_cons,List.length_cons,Nat.mul_add] at rest ⊢
    omega

private theorem le_foldr (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

private theorem count_eq (n : Node μ) :
    n.count = 1 + (n.children.toList.map Node.count).sum := by
  rw [Node.count]
  simp only [Array.toList_attach,List.map_attachWith_eq_pmap,List.pmap_eq_map]

private theorem mixed_eq (n : Node μ) :
    n.mixed = (if n.mixes then 1 else 0) + (n.children.toList.map Node.mixed).foldr max 0 := by
  rw [Node.mixed]
  simp only [Array.toList_attach,List.map_attachWith_eq_pmap,List.pmap_eq_map]

private theorem steps_le (old : Option (Retained μ)) (n : Node μ) (path : IdPath) :
    (atPathCounted old n path).2 + 3 ≤ 5 * n.count + 2 ^ n.mixed * share old := by
  let prev := Retained.previous old
  let below := (n.children.toList.map Node.mixed).foldr max 0
  let f : Nat → Node μ → Nat := fun i c =>
    let slot := resolve prev n.children i c
    (atPathCounted slot.old c (path.child i slot.key)).2
  have each : ∀ i c, c ∈ n.children.toList →
      f i c + 3 ≤ 5 * c.count + 2 ^ below * share (resolve prev n.children i c).old := by
    intro i c hc
    have ih := steps_le (resolve prev n.children i c).old c
      (path.child i (resolve prev n.children i c).key)
    have deep : 2 ^ c.mixed ≤ 2 ^ below :=
      Nat.pow_le_pow_right (by decide) (le_foldr _ _ (List.mem_map_of_mem hc))
    exact Nat.le_trans ih (Nat.add_le_add_left (Nat.mul_le_mul_right _ deep) _)
  have total := sums n.children.toList f (fun _ c => c.count)
    (fun i c => share (resolve prev n.children i c).old) (2 ^ below) each
  have steps : (atPathCounted old n path).2 =
      1 + (resolveCounted prev n.children).2 + n.children.size + (n.children.toList.mapIdx f).sum := by
    rw [atPathCounted]
    simp only [prev,(resolveCounted_spec _ _).1]
    congr 2
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp [f,prev]
  have prep := (resolveCounted_spec prev n.children).2
  have block_le := taken prev n
  have old_le := share_previous old
  have counts : (n.children.toList.mapIdx fun _ c => c.count).sum + 1 = n.count := by
    have plain : (n.children.toList.mapIdx fun _ c => c.count) = n.children.toList.map Node.count :=
      List.ext_getElem (by simp) (by simp)
    rw [count_eq,plain,Nat.add_comm]
  have scaled : 2 ^ below * (n.children.toList.mapIdx fun i c =>
      share (resolve prev n.children i c).old).sum + 2 * prev.size ≤ 2 ^ n.mixed * share old := by
    have grow : 2 ^ n.mixed = 2 ^ below * 2 ^ (if n.mixes then 1 else 0) := by
      rw [mixed_eq,Nat.pow_add,Nat.mul_comm]
    have pos : 1 ≤ 2 ^ n.mixed := Nat.two_pow_pos _
    calc
      _ ≤ 2 ^ below * (2 ^ (if n.mixes then 1 else 0) * block prev) + 2 ^ n.mixed * (2 * prev.size) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ block_le) (Nat.le_mul_of_pos_left _ pos)
      _ = 2 ^ n.mixed * (2 * prev.size + block prev) := by
        rw [← Nat.mul_assoc,← grow,← Nat.mul_add,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ old_le
  simp only [Array.length_toList] at total
  omega
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp hc)
  cases n
  simp only [Node.mk.sizeOf_spec] at h ⊢
  omega

/-- Steps of a whole window: linear in both trees, and the part of the old tree doubles with each
level at which one block has children with a key beside children without one. Such a pair can name
the same old child twice, once by its key and once by its position. -/
theorem counted_le (old : Option (Retained μ)) (v : Node μ) :
    (counted old v).2 ≤ 5 * v.count + 2 ^ v.mixed * (4 * Retained.countOld old) := by
  have h := steps_le old v (IdPath.root.child 0 v.key)
  have w : share old ≤ 4 * Retained.countOld old := by
    cases old with
    | none => exact Nat.le_refl _
    | some r => exact Nat.sub_le ..
  have := Nat.mul_le_mul_left (2 ^ v.mixed) w
  unfold counted
  omega

/-- The counted twin of a whole window builds the real tree. -/
theorem counted_eq (old : Option (Retained μ)) (v : Node μ) :
    (counted old v).1 = Reconcile.withResolver resolve old v := atPathCounted_eq ..

end Keyed
end LeanGtk
