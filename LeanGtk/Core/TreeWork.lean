import Std.Data.TreeMap.Lemmas

/-! # What one operation on a tree map visits (Plan.md §4.7, review/PLAN.md §8)

The tables of the readers are the balanced trees of the standard library. This file counts the nodes that a search,
an insertion and an erasure visit. A counted operation is the text of the operation of the library with a
count, and gives the same tree or value. At each visited node there is at most one comparison of keys and one
rebalancing, which looks at a fixed number of nodes near it.

The count is at most the number of levels of the tree, and that is logarithmic in the number of entries.
-/

namespace LeanGtk.TreeWork
open Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

universe u v
variable {α : Type u} {β : α → Type v} {δ : Type v}

/-- The levels of a tree. -/
def depth : Impl α β → Nat
  | .leaf => 0
  | .inner _ _ _ l r => max (depth l) (depth r) + 1

private theorem depth_power (t : Impl α β) (h : t.Balanced) (some_ : 0 < depth t) :
    4 ^ (depth t - 1) ≤ 3 ^ (depth t - 1) * t.size := by
  induction t with
  | leaf => cases some_
  | inner sz k v l r il ir =>
    obtain ⟨hl,hr,root,rfl⟩ := Impl.balanced_inner_iff.mp h
    have child (c : Impl α β) (n : Nat) (bound : 4 * c.size ≤ 3 * n) (pos : 0 < depth c)
        (ih : 4 ^ (depth c - 1) ≤ 3 ^ (depth c - 1) * c.size) : 4 ^ depth c ≤ 3 ^ depth c * n := by
      obtain ⟨d,eq⟩ : ∃ d, depth c = d + 1 := ⟨depth c - 1,by omega⟩
      rw [eq,Nat.add_sub_cancel] at ih
      rw [eq,Nat.pow_succ,Nat.pow_succ]
      calc 4 ^ d * 4 ≤ (3 ^ d * c.size) * 4 := Nat.mul_le_mul_right _ ih
        _ = 3 ^ d * (4 * c.size) := by rw [Nat.mul_assoc,Nat.mul_comm c.size]
        _ ≤ 3 ^ d * (3 * n) := Nat.mul_le_mul_left _ bound
        _ = 3 ^ d * 3 * n := (Nat.mul_assoc ..).symm
    unfold BalancedAtRoot delta at root
    have left : 4 * l.size ≤ 3 * (l.size + 1 + r.size) := by omega
    have right : 4 * r.size ≤ 3 * (l.size + 1 + r.size) := by omega
    simp only [depth,Nat.add_sub_cancel,Impl.size_inner]
    by_cases zero : max (depth l) (depth r) = 0
    · rw [zero]; simp; omega
    · rcases Nat.le_total (depth l) (depth r) with le | le
      · rw [Nat.max_eq_right le] at zero ⊢
        exact child r _ right (by omega) (ir hr (by omega))
      · rw [Nat.max_eq_left le] at zero ⊢
        exact child l _ left (by omega) (il hl (by omega))

/-- What `n` entries allow at most as levels. -/
def levels (n : Nat) : Nat := 3 * (n.log2 + 1)

theorem levels_mono {m n : Nat} (h : m ≤ n) : levels m ≤ levels n := by
  unfold levels
  have : m.log2 ≤ n.log2 := by
    by_cases z : m = 0
    · subst z; simp
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) h)
  omega

/-- A balanced tree has few levels. -/
theorem depth_le (t : Impl α β) (h : t.Balanced) : depth t ≤ levels t.size := by
  unfold levels
  by_cases pos : 0 < depth t
  · have power := depth_power t h pos
    have some_ : t.size ≠ 0 := by
      intro z
      rw [z,Nat.mul_zero] at power
      have := Nat.pow_pos (n := depth t - 1) (show 0 < 4 by decide)
      omega
    refine Decidable.byContradiction fun big => ?_
    obtain ⟨k,rest,eq⟩ : ∃ k rest, depth t - 1 = 3 * k + rest ∧ k = t.size.log2 + 1 :=
      ⟨t.size.log2 + 1,depth t - 1 - 3 * (t.size.log2 + 1),by omega,rfl⟩
    have less : t.size < 2 ^ k := by rw [eq.2]; exact Nat.lt_log2_self
    have a : 3 ^ rest ≤ 4 ^ rest := Nat.pow_le_pow_left (by decide) _
    have b : 2 ^ k * 27 ^ k ≤ 64 ^ k := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
    rw [eq.1,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul] at power
    have c : 64 ^ k * 3 ^ rest ≤ 27 ^ k * t.size * 3 ^ rest :=
      calc 64 ^ k * 3 ^ rest ≤ 64 ^ k * 4 ^ rest := Nat.mul_le_mul_left _ a
        _ ≤ 27 ^ k * 3 ^ rest * t.size := power
        _ = 27 ^ k * t.size * 3 ^ rest := by rw [Nat.mul_assoc,Nat.mul_comm (3 ^ rest),← Nat.mul_assoc]
    have d := Nat.le_of_mul_le_mul_right c (Nat.pow_pos (by decide))
    have e : 27 ^ k * t.size < 27 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left less (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2 ^ k)] at b
    omega
  · omega

/-! ## Counted operations -/

/-- `contains` with the number of visited nodes. -/
def containsW [Ord α] (k : α) : Impl α β → Bool × Nat
  | .leaf => (false,0)
  | .inner _ k' _ l r => match compare k k' with
    | .lt => let x := containsW k l; (x.1,x.2 + 1)
    | .gt => let x := containsW k r; (x.1,x.2 + 1)
    | .eq => (true,1)

/-- The search for a value with the number of visited nodes. -/
def getW [Ord α] (k : α) : Impl α (fun _ => δ) → Option δ × Nat
  | .leaf => (none,0)
  | .inner _ k' v l r => match compare k k' with
    | .lt => let x := getW k l; (x.1,x.2 + 1)
    | .gt => let x := getW k r; (x.1,x.2 + 1)
    | .eq => (some v,1)

/-- `insert` with the number of visited nodes. -/
def insertW [Ord α] (k : α) (v : β k) (t : Impl α β) (hl : t.Balanced) :
    SizedBalancedTree α β t.size (t.size + 1) × Nat :=
  match t with
  | leaf => (⟨.inner 1 k v .leaf .leaf, ✓, ✓, ✓⟩,0)
  | inner sz k' v' l' r' =>
    match compare k k' with
    | .lt =>
        let (⟨d, hd, hd₁, hd₂⟩,n) := insertW k v l' ✓
        (⟨balanceL k' v' d r' ✓ ✓ ✓, ✓, ✓, ✓⟩,n + 1)
    | .gt =>
        let (⟨d, hd, hd₁, hd₂⟩,n) := insertW k v r' ✓
        (⟨balanceR k' v' l' d ✓ ✓ ✓, ✓, ✓, ✓⟩,n + 1)
    | .eq => (⟨.inner sz k v l' r', ✓, ✓, ✓⟩,1)

/-- `minView` with the number of visited nodes. -/
def minViewW (k : α) (v : β k) (l r : Impl α β) (hl : l.Balanced) (hr : r.Balanced)
    (hlr : BalancedAtRoot l.size r.size) : View α β (l.size + r.size) × Nat :=
  match l with
  | leaf => (⟨k, v, ⟨r, hr, ✓⟩⟩,1)
  | inner _ k' v' l' r' =>
    let (⟨dk, dv, ⟨dt, hdt, hdt'⟩⟩,n) := minViewW k' v' l' r' ✓ ✓ ✓
    (⟨dk, dv, ⟨balanceRErase k v dt r ✓ ✓ (by
      as_aux_lemma =>
        exact hlr.erase_left
          (by simp only [hdt', hl.eq, size_inner]; omega)
          (by simp only [hdt', hl.eq, size_inner]; omega)), ✓, ✓⟩⟩,n + 1)

/-- `maxView` with the number of visited nodes. -/
def maxViewW (k : α) (v : β k) (l r : Impl α β) (hl : l.Balanced) (hr : r.Balanced)
    (hlr : BalancedAtRoot l.size r.size) : View α β (l.size + r.size) × Nat :=
  match r with
  | leaf => (⟨k, v, ⟨l, hl, ✓⟩⟩,1)
  | inner _ k' v' l' r' =>
    let (⟨dk, dv, ⟨dt, hdt, hdt'⟩⟩,n) := maxViewW k' v' l' r' ✓ ✓ ✓
    (⟨dk, dv, ⟨balanceLErase k v l dt ✓ ✓ (by
      as_aux_lemma =>
        simp only [hdt', size_inner, hr.eq] at *
        apply hlr.erase_right <;> omega), ✓, ✓⟩⟩,n + 1)

/-- `glue` with the number of visited nodes. -/
def glueW (l r : Impl α β) (hl : l.Balanced) (hr : r.Balanced) (hlr : BalancedAtRoot l.size r.size) :
    Impl α β × Nat :=
  match l with
  | .leaf => (r,0)
  | .inner sz k v l' r' =>
    match r with
    | .leaf => (.inner sz k v l' r',0)
    | .inner sz' k' v' l'' r'' =>
      if sz < sz' then
        let (⟨dk, dv, ⟨dt, hdt, hdt'⟩⟩,n) := minViewW k' v' l'' r'' ✓ ✓ ✓
        (balanceLErase dk dv (.inner sz k v l' r') dt hl ✓
          (by as_aux_lemma =>
                simp only [hdt', size_inner, hr.eq] at *
                apply hlr.erase_right <;> omega),n)
      else
        let (⟨dk, dv, ⟨dt, hdt, hdt'⟩⟩,n) := maxViewW k v l' r' ✓ ✓ ✓
        (balanceRErase dk dv dt (.inner sz' k' v' l'' r'') ✓ hr
          (by as_aux_lemma =>
                simp only [hdt', size_inner, hl.eq] at *
                apply hlr.erase_left <;> omega),n)

private theorem minViewW_spec (k : α) (v : β k) (l r : Impl α β) (hl hr hlr) :
    (minViewW k v l r hl hr hlr).1 = minView k v l r hl hr hlr ∧ (minViewW k v l r hl hr hlr).2 ≤ depth l + 1 := by
  induction l generalizing k v r with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v' l' r' il _ =>
    have := il k' v' r' hl.left hl.right (Impl.balanced_inner_iff.mp hl).2.2.1
    unfold minViewW minView depth
    exact ⟨by rw [← this.1],by dsimp only; omega⟩

private theorem maxViewW_spec (k : α) (v : β k) (l r : Impl α β) (hl hr hlr) :
    (maxViewW k v l r hl hr hlr).1 = maxView k v l r hl hr hlr ∧ (maxViewW k v l r hl hr hlr).2 ≤ depth r + 1 := by
  induction r generalizing k v l with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v' l' r' _ ir =>
    have := ir k' v' l' hr.left hr.right (Impl.balanced_inner_iff.mp hr).2.2.1
    unfold maxViewW maxView depth
    exact ⟨by rw [← this.1],by dsimp only; omega⟩

private theorem glueW_spec (l r : Impl α β) (hl hr hlr) :
    (glueW l r hl hr hlr).1 = glue l r hl hr hlr ∧ (glueW l r hl hr hlr).2 ≤ max (depth l) (depth r) := by
  cases l with
  | leaf => exact ⟨rfl,Nat.zero_le _⟩
  | inner sz k v l' r' =>
    cases r with
    | leaf => exact ⟨rfl,Nat.zero_le _⟩
    | inner sz' k' v' l'' r'' =>
      have a := minViewW_spec k' v' l'' r'' hr.left hr.right (Impl.balanced_inner_iff.mp hr).2.2.1
      have b := maxViewW_spec k v l' r' hl.left hl.right (Impl.balanced_inner_iff.mp hl).2.2.1
      unfold glueW glue
      simp only [depth]
      split
      · exact ⟨by rw [← a.1],by dsimp only; omega⟩
      · exact ⟨by rw [← b.1],by dsimp only; omega⟩

/-- `erase` with the number of visited nodes. -/
def eraseW [Ord α] (k : α) (t : Impl α β) (h : t.Balanced) :
    SizedBalancedTree α β (t.size - 1) t.size × Nat :=
  match t with
  | leaf => (⟨.leaf, ✓, ✓, ✓⟩,0)
  | inner sz k' v' l r =>
    match compare k k' with
    | .lt =>
      let (⟨l', hl'₁, hl'₂, hl'₃⟩,n) := eraseW k l ✓
      (⟨balanceRErase k' v' l' r ✓ ✓ ✓, ✓, ✓, ✓⟩,n + 1)
    | .gt =>
      let (⟨r', hr'₁, hr'₂, hr'₃⟩,n) := eraseW k r ✓
      (⟨balanceLErase k' v' l r' ✓ ✓ ✓, ✓, ✓, ✓⟩,n + 1)
    | .eq =>
      have same := (glueW_spec l r h.left h.right (Impl.balanced_inner_iff.mp h).2.2.1).1
      (⟨(glueW l r h.left h.right (Impl.balanced_inner_iff.mp h).2.2.1).1,
        by rw [same]; exact ✓,
        by rw [same,size_glue]; have := (Impl.balanced_inner_iff.mp h).2.2.2; simp only [size_inner]; omega,
        by rw [same,size_glue]; have := (Impl.balanced_inner_iff.mp h).2.2.2; simp only [size_inner]; omega⟩,
        (glueW l r h.left h.right (Impl.balanced_inner_iff.mp h).2.2.1).2 + 1)

theorem containsW_spec [Ord α] (k : α) (t : Impl α β) :
    (containsW k t).1 = t.contains k ∧ (containsW k t).2 ≤ depth t := by
  induction t with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v l r il ir =>
    cases o : compare k k' <;> simp only [containsW,Impl.contains,depth,o]
    · exact ⟨il.1,by omega⟩
    · exact ⟨trivial,by omega⟩
    · exact ⟨ir.1,by omega⟩

theorem getW_spec [Ord α] (k : α) (t : Impl α (fun _ => δ)) :
    (getW k t).1 = Impl.Const.get? t k ∧ (getW k t).2 ≤ depth t := by
  induction t with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v l r il ir =>
    cases o : compare k k' <;> simp only [getW,Impl.Const.get?,depth,o]
    · exact ⟨il.1,by omega⟩
    · exact ⟨trivial,by omega⟩
    · exact ⟨ir.1,by omega⟩

theorem insertW_spec [Ord α] (k : α) (v : β k) (t : Impl α β) (h) :
    (insertW k v t h).1 = t.insert k v h ∧ (insertW k v t h).2 ≤ depth t := by
  induction t with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v' l r il ir =>
    have il := il h.left
    have ir := ir h.right
    unfold insertW Impl.insert depth
    cases compare k k' <;> dsimp only
    · exact ⟨by rw [← il.1],by omega⟩
    · exact ⟨rfl,by omega⟩
    · exact ⟨by rw [← ir.1],by omega⟩

theorem eraseW_spec [Ord α] (k : α) (t : Impl α β) (h) :
    (eraseW k t h).1 = t.erase k h ∧ (eraseW k t h).2 ≤ depth t := by
  induction t with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | inner sz k' v' l r il ir =>
    have g := glueW_spec l r h.left h.right (Impl.balanced_inner_iff.mp h).2.2.1
    have il := il h.left
    have ir := ir h.right
    unfold eraseW Impl.erase depth
    cases compare k k' <;> dsimp only
    · exact ⟨by rw [← il.1],by omega⟩
    · exact ⟨by simp only [g.1],by omega⟩
    · exact ⟨by rw [← ir.1],by omega⟩

/-! ## The maps of the readers -/

section Map
variable {κ : Type u} {γ : Type v} {cmp : κ → κ → Ordering}

/-- What one operation on this map visits at most. -/
def price (t : Std.TreeMap κ γ cmp) : Nat := depth t.inner.inner

/-- It is logarithmic in the number of entries. -/
theorem price_le (t : Std.TreeMap κ γ cmp) : price t ≤ levels t.size := by
  letI : Ord κ := ⟨cmp⟩
  exact depth_le _ t.inner.wf.balanced

/-- Each operation of the map is a counted one, and visits at most `price` nodes. -/
theorem operations (t : Std.TreeMap κ γ cmp) (k : κ) (v : γ) : letI : Ord κ := ⟨cmp⟩
    ((containsW k t.inner.inner).1 = t.contains k ∧ (containsW k t.inner.inner).2 ≤ price t) ∧
    ((getW k t.inner.inner).1 = t[k]? ∧ (getW k t.inner.inner).2 ≤ price t) ∧
    ((insertW k v t.inner.inner t.inner.wf.balanced).1.impl = (t.insert k v).inner.inner ∧
      (insertW k v t.inner.inner t.inner.wf.balanced).2 ≤ price t) ∧
    ((eraseW k t.inner.inner t.inner.wf.balanced).1.impl = (t.erase k).inner.inner ∧
      (eraseW k t.inner.inner t.inner.wf.balanced).2 ≤ price t) := by
  letI : Ord κ := ⟨cmp⟩
  have a := insertW_spec (β := fun _ => γ) k v t.inner.inner t.inner.wf.balanced
  have b := eraseW_spec (β := fun _ => γ) k t.inner.inner t.inner.wf.balanced
  exact ⟨containsW_spec k _,getW_spec k _,⟨congrArg _ a.1,a.2⟩,⟨congrArg _ b.1,b.2⟩⟩

/-- What a search for this key visits. -/
def sought (t : Std.TreeMap κ γ cmp) (k : κ) : Nat :=
  letI : Ord κ := ⟨cmp⟩
  (getW k t.inner.inner).2

/-- What an insertion at this key visits. -/
def placed (t : Std.TreeMap κ γ cmp) (k : κ) (v : γ) : Nat :=
  letI : Ord κ := ⟨cmp⟩
  (insertW k v t.inner.inner t.inner.wf.balanced).2

/-- What the erasure of this key visits. -/
def erased (t : Std.TreeMap κ γ cmp) (k : κ) : Nat :=
  letI : Ord κ := ⟨cmp⟩
  (eraseW k t.inner.inner t.inner.wf.balanced).2

/-- In a table of at most `n` entries each of the three visits at most `levels n` nodes. -/
theorem visits_le (t : Std.TreeMap κ γ cmp) (k : κ) (v : γ) {n : Nat} (small : t.size ≤ n) :
    sought t k ≤ levels n ∧ placed t k v ≤ levels n ∧ erased t k ≤ levels n := by
  have all := operations t k v
  have most := Nat.le_trans (price_le t) (levels_mono small)
  exact ⟨Nat.le_trans all.2.1.2 most,Nat.le_trans all.2.2.1.2 most,Nat.le_trans all.2.2.2.2 most⟩

end Map

end LeanGtk.TreeWork
