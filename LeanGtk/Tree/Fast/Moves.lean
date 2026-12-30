import LeanGtk.Core.Fold
import LeanGtk.Tree.Keyed

/-!
# Minimal keyed sibling moves (Plan.md §4.7 V-3, §8.4)

Preserve a longest common subsequence of old and new keys in place. Retire
departing keys and detach each other survivor once, then merge those survivors
and new arrivals into the untouched sequence. Positions refer to the final
order. Cost counts moves of surviving identities, excluding the mandatory
arrivals and retirements.
-/

namespace LeanGtk.KeyedMoves

private structure Cell where
  keys : List Value := []
  size : Nat := 0
  valid : size = keys.length := by rfl

private structure Best (xs ys : List Value) (c : Cell) : Prop where
  left : c.keys.Sublist xs
  right : c.keys.Sublist ys
  longest : ∀ zs : List Value, zs.Sublist xs → zs.Sublist ys → zs.length ≤ c.size

private def choose (x y : Value) (down right diag : Cell) : Cell :=
  if x = y then ⟨x :: diag.keys,diag.size + 1,by simp [diag.valid]⟩
  else if down.size ≥ right.size then down else right

private theorem choose_best {xs ys : List Value} {x y : Value} {d r a : Cell}
    (hd : Best xs (y :: ys) d) (hr : Best (x :: xs) ys r) (ha : Best xs ys a) :
    Best (x :: xs) (y :: ys) (choose x y d r a) := by
  unfold choose
  split
  · subst y
    refine ⟨ha.left.cons_cons _,ha.right.cons_cons _,?_⟩
    intro zs hl ht
    cases zs with
    | nil => exact Nat.zero_le _
    | cons z zs => exact Nat.succ_le_succ (ha.longest zs hl.of_cons_cons ht.of_cons_cons)
  · rename_i hne
    have bound (zs : List Value) (hl : zs.Sublist (x :: xs)) (ht : zs.Sublist (y :: ys)) :
        zs.length ≤ d.size ∨ zs.length ≤ r.size := by
      rcases List.sublist_cons_iff.mp hl with h | ⟨tail,rfl,_⟩
      · exact .inl (hd.longest _ h ht)
      rcases List.sublist_cons_iff.mp ht with h | ⟨_,eq,_⟩
      · exact .inr (hr.longest _ hl h)
      exact False.elim (hne (List.cons.inj eq).1)
    split
    · exact ⟨hd.left.cons _,hd.right,fun zs hl ht => by have := bound zs hl ht; omega⟩
    · exact ⟨hr.left,hr.right.cons _,fun zs hl ht => by have := bound zs hl ht; omega⟩

-- Each row stores a solution for every nonempty suffix of the second list.
-- Matched cells share their solution tails. No backtracking table is needed.
private inductive Row (xs : List Value) : List Value → List Cell → Prop where
  | nil : Row xs [] []
  | cons {y : Value} {ys : List Value} {c : Cell} {cs : List Cell} :
    Best xs (y :: ys) c → Row xs ys cs → Row xs (y :: ys) (c :: cs)

private def first (cs : List Cell) := cs.headD {}

private theorem Row.best {xs ys : List Value} {cs : List Cell} (h : Row xs ys cs) :
    Best xs ys (first cs) := by
  cases h with
  | nil => exact ⟨List.nil_sublist _,List.nil_sublist _,by simp [first]⟩
  | cons hc _ => exact hc

private def fill (x : Value) (ys : List Value) (prev : List Cell) :=
  (ys.zip prev).foldr (fun (y,d) (diag,out) =>
    (d,choose x y d (first out) diag :: out)) (({} : Cell),([] : List Cell))

private theorem filled (x : Value) {xs ys : List Value} {cs : List Cell} (h : Row xs ys cs) :
    (fill x ys cs).1 = first cs ∧ Row (x :: xs) ys (fill x ys cs).2 := by
  induction h with
  | nil => exact ⟨rfl,.nil⟩
  | @cons y ys c cs hc ht ih =>
    have diag := ht.best
    rw [← ih.1] at diag
    exact ⟨rfl,.cons (choose_best hc ih.2.best diag) ih.2⟩

private def solve (xs ys : List Value) :=
  xs.foldr (fun x cs => (fill x ys cs).2) (ys.map fun _ => ({} : Cell))

private theorem solved (xs ys : List Value) : Row xs ys (solve xs ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact .nil
    | cons y ys ih =>
      exact .cons ⟨List.nil_sublist _,List.nil_sublist _,by simp⟩ ih
  | cons x xs ih => exact (filled x ih).2

private def keyHash : Value → UInt64
  | .int i => hash i
  | .string t => hash t
  | v => hash v.toText

local instance : Hashable Value := ⟨keyHash⟩

-- Build once per list. Only membership, never hash table iteration, affects output.
-- Pass the table to the loops explicitly so arity expansion cannot put
-- construction inside the predicate for every key.
private def index (xs : List Value) : Std.HashSet Value := Std.HashSet.ofList xs

private abbrev member (xs : List Value) := (index xs).contains

@[noinline] private def within (xs : List Value) (table : Std.HashSet Value) :=
  xs.filter table.contains

@[noinline] private def outside (xs : List Value) (table : Std.HashSet Value) :=
  xs.filter fun k => !table.contains k

private theorem outside_eq (xs ys : List Value) :
    outside xs (index ys) = xs.filter (fun k => !member ys k) := rfl

private theorem member_eq (xs : List Value) : member xs = xs.contains := by
  funext k
  exact Std.HashSet.contains_ofList

/-- Find a maximum ordered set of survivors. Insertions and removals alone
need only the membership scans. Reordered survivors use one dynamic program
over their two orders, with quadratic worst-case comparison count. -/
def stationary (old new : List Value) : List Value :=
  let xs := within old (index new)
  let ys := within new (index old)
  if xs = ys then xs else (first (solve xs ys)).keys

private theorem shared {zs old new : List Value} (ho : zs.Sublist old) (hn : zs.Sublist new) :
    zs.Sublist (old.filter (member new)) := by
  have h := ho.filter (member new)
  rw [List.filter_eq_self.mpr (by intro k hk; simp [member_eq,hn.subset hk])] at h
  exact h

/-- Every possible ordered survivor sequence fits in the one we retain. -/
theorem stationary_spec (old new : List Value) :
    (stationary old new).Sublist old ∧ (stationary old new).Sublist new ∧
    ∀ zs : List Value, zs.Sublist old → zs.Sublist new → zs.length ≤ (stationary old new).length := by
  let xs := old.filter (member new)
  let ys := new.filter (member old)
  have lo : xs.Sublist old := List.filter_sublist
  have ln : ys.Sublist new := List.filter_sublist
  unfold stationary
  dsimp only
  split
  · rename_i h
    exact ⟨lo, h.symm ▸ ln,fun _ l r => (shared l r).length_le⟩
  · have h := (solved xs ys).best
    exact ⟨h.left.trans lo,h.right.trans ln,fun zs l r => by
      rw [← Cell.valid]
      exact h.longest zs (shared l r) (shared r l)⟩

/-- A target slot consumes the next untouched key, relocates a detached
survivor, or creates a new child. -/
inductive Slot where
  | keep
  | move (key : Value)
  | insert (key : Value)
  deriving DecidableEq, Repr

/-- Remove retired keys and lift all moves before filling target slots. -/
structure Plan where
  remove : List Value
  slots : List Slot
  deriving DecidableEq, Repr

private def classify (known fixed : Value → Bool) (k : Value) : Slot :=
  if fixed k then .keep else if known k then .move k else .insert k

@[noinline] private def arrange (xs : List Value) (known fixed : Std.HashSet Value) :=
  xs.map (classify known.contains fixed.contains)

private theorem arrange_eq (xs known fixed : List Value) :
    arrange xs (index known) (index fixed) = xs.map (classify (member known) (member fixed)) := rfl

/-- Produce a batch for a pair of duplicate-free keyed sibling orders. -/
def plan (old new : List Value) : Plan :=
  ⟨outside old (index new),arrange new (index old) (index (stationary old new))⟩

/-- Keys detached for reuse, in target order. -/
def Plan.moves (p : Plan) : List Value :=
  p.slots.filterMap fun s => match s with
    | .move k => some k
    | _ => none

private def merge (fixed acc : List Value) : List Slot → Option (List Value)
  | [] => if fixed.isEmpty then some acc.reverse else none
  | .keep :: slots =>
    match fixed with
    | [] => none
    | k :: ks => merge ks (k :: acc) slots
  | .move k :: slots | .insert k :: slots => merge fixed (k :: acc) slots

/-- Execute the batch on key identities, consuming the untouched keys in order.
A mismatched number of untouched keys fails. -/
def Plan.replay (p : Plan) (old : List Value) : Option (List Value) :=
  merge (outside old (index (p.remove ++ p.moves))) [] p.slots

private theorem merge_map (known fixed : Value → Bool) (xs acc : List Value) :
    merge (xs.filter fixed) acc (xs.map (classify known fixed)) = some (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [merge]
  | cons x xs ih =>
    cases hf : fixed x <;> cases hk : known x <;>
      simp [classify, hf, hk, merge, ih]

private theorem fixed_eq {xs keep : List Value} (hn : xs.Nodup) (h : keep.Sublist xs) :
    xs.filter keep.contains = keep := by
  have sub := h.filter keep.contains
  rw [List.filter_eq_self.mpr (by simp)] at sub
  exact (sub.eq_of_length_le (List.Nodup.length_le_of_subset (hn.filter _) (by simp [List.subset_def]))).symm

/-- Every moved key is a survivor outside the fixed subsequence, exactly
once when the target is duplicate-free. -/
theorem moves_eq (old new : List Value) :
    (plan old new).moves =
      new.filter (fun k => old.contains k && !(stationary old new).contains k) := by
  simp only [plan,arrange_eq,Plan.moves,member_eq,List.filterMap_map]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext k
  dsimp only [Function.comp_apply, classify]
  cases h : (stationary old new).contains k <;> cases g : old.contains k <;> simp only [Option.guard,h,g] <;> rfl

/-- New children requested by the batch in target order. -/
def Plan.insertions (p : Plan) : List Value :=
  p.slots.filterMap fun s => match s with
    | .insert k => some k
    | _ => none

/-- Only departed keys are retired and only genuinely new keys are inserted.
A surviving key cannot be removed and reinserted to avoid a move. -/
theorem changes_eq (old new : List Value) :
    (plan old new).remove = old.filter (fun k => !new.contains k) ∧
    (plan old new).insertions = new.filter (fun k => !old.contains k) := by
  simp only [plan, arrange_eq, Plan.insertions, outside_eq, member_eq, List.filterMap_map, true_and]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext k
  have sub := (stationary_spec old new).1
  dsimp only [Function.comp_apply, classify, Option.guard]
  by_cases hk : k ∈ stationary old new
  · simp [hk,sub.subset hk]
  · by_cases ho : k ∈ old <;> simp [hk,ho]

/-- Executing removals and target slots yields exactly the requested keys. -/
theorem replay_eq {old new : List Value} (ho : old.Nodup) (hn : new.Nodup) :
    (plan old new).replay old = some new := by
  let keep := stationary old new
  obtain ⟨h₁,h₂,_⟩ := stationary_spec old new
  have hf : old.filter (fun k => !member ((plan old new).remove ++ (plan old new).moves) k) =
      new.filter (member keep) := by
    rw [member_eq,member_eq, fixed_eq hn h₂, ← fixed_eq ho h₁]
    apply List.filter_congr
    intro k hk
    have sub : k ∈ keep → k ∈ new := fun h => h₂.subset h
    rw [moves_eq]
    simp [plan, outside_eq, member_eq, hk, keep] at *
    grind
  unfold Plan.replay
  rw [outside_eq, hf]
  exact merge_map (member old) (member keep) new []

/-- An arbitrary sequential competitor, recording each relocated identity.
Insertions must be fresh relative to the source, removals absent from the
target. Removing and recreating a survivor would destroy its state (V-3).
The two splits of the same remainder allow any single-key relocation. -/
inductive Trace (old new : List Value) : List Value → List Value → List Value → Prop where
  | done (xs) : Trace old new xs xs []
  | insert {a b rest moved k} : k ∉ old →
    Trace old new (a ++ k :: b) rest moved → Trace old new (a ++ b) rest moved
  | remove {a b rest moved k} : k ∉ new →
    Trace old new (a ++ b) rest moved → Trace old new (a ++ k :: b) rest moved
  | move {a b c d rest moved k} : a ++ b = c ++ d →
    Trace old new (c ++ k :: d) rest moved → Trace old new (a ++ k :: b) rest (k :: moved)

private theorem Trace.project {old new xs ys moved : List Value}
    (t : Trace old new xs ys moved) (p : Value → Bool)
    (h : ∀ k, p k = true → k ∈ old ∧ k ∈ new ∧ k ∉ moved) :
    xs.filter p = ys.filter p := by
  induction t with
  | done => rfl
  | @insert a b rest moved k hk _ ih =>
    have hp : p k = false := by cases he : p k <;> grind
    simpa [hp] using ih h
  | @remove a b rest moved k hk _ ih =>
    have hp : p k = false := by cases he : p k <;> grind
    simpa [hp] using ih h
  | @move a b c d rest moved k he _ ih =>
    have hp : p k = false := by
      cases hv : p k <;> grind
    have ht := ih (fun v hv => by specialize h v hv; simp at h; exact ⟨h.1,h.2.1,h.2.2.2⟩)
    have eq := congrArg (List.filter p) he
    simp [hp] at ht eq ⊢
    exact eq.trans ht

private theorem count_split (xs : List Value) (p : Value → Bool) :
    (xs.filter p).length + (xs.filter fun k => !p k).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons k xs ih => cases h : p k <;> simp [h] <;> omega

/-- The exact move count is the number of survivors minus the longest
common subsequence length. -/
theorem cost_eq (old new : List Value) (hn : new.Nodup) :
    (plan old new).moves.length + (stationary old new).length =
      (new.filter old.contains).length := by
  obtain ⟨ho,ht,_⟩ := stationary_spec old new
  have hs := count_split (new.filter old.contains) (stationary old new).contains
  have hsub := ht.filter old.contains
  rw [List.filter_eq_self.mpr (by intro a h; simpa using ho.subset h)] at hsub
  rw [fixed_eq (hn.filter _) hsub,List.filter_filter] at hs
  rw [moves_eq,Nat.add_comm]
  simpa only [Bool.and_comm] using hs

/-- No interleaving of single-key relocations, arrivals and retirements
can use fewer moves while retaining every surviving identity. -/
theorem minimal {old new moved : List Value} (hn : new.Nodup)
    (trace : Trace old new old new moved) :
    (plan old new).moves.length ≤ moved.length := by
  let survivors := new.filter old.contains
  let fixed := survivors.filter fun k => !moved.contains k
  have left : fixed.Sublist old := by
    unfold fixed survivors
    rw [List.filter_filter]
    have sub : ∀ k ∈ new, (!moved.contains k && old.contains k) =
        (old.contains k && new.contains k && !moved.contains k) := by
      intro k hk; simp [hk,Bool.and_comm]
    rw [List.filter_congr sub, ← trace.project _ (by simp; grind)]
    exact List.filter_sublist
  have right : fixed.Sublist new := List.filter_sublist.trans List.filter_sublist
  have maxLen := (stationary_spec old new).2.2 fixed left right
  have n : survivors.Nodup := hn.filter _
  have movedBound : (survivors.filter moved.contains).length ≤ moved.length :=
    List.Nodup.length_le_of_subset (n.filter _) (by simp [List.subset_def])
  have count : (survivors.filter moved.contains).length + fixed.length = survivors.length :=
    count_split survivors moved.contains
  have cost : (plan old new).moves.length + (stationary old new).length = survivors.length :=
    cost_eq old new hn
  omega

private def unique (seen : Std.HashSet Value) : List Value → Bool
  | [] => true
  | k :: ks => if seen.contains k then false else unique (seen.insert k) ks

private theorem unique_eq (seen : Std.HashSet Value) (ks : List Value) :
    unique seen ks = true ↔ ks.Nodup ∧ ∀ k ∈ ks, k ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [unique]
  | cons k ks ih =>
    simp only [unique]
    split
    · simp_all
    · simp_all [List.nodup_cons,Std.HashSet.mem_insert]
      grind

/-- Plan only fully keyed, unambiguous blocks. On a miss the caller retains
the ordinary resolver and its duplicate-key diagnostics. -/
def forChildren? {μ : Type} (old : Array (Retained μ)) (new : Array (Node μ)) : Option Plan :=
  let xs := old.toList.filterMap Retained.key
  let ys := Keyed.keys new
  if xs.length == old.size && ys.length == new.size && unique ∅ xs && unique ∅ ys then
    some (plan xs ys)
  else none

/-- The array adapter accepts exactly complete duplicate-free key lists. -/
theorem forChildren_eq {μ : Type} (old : Array (Retained μ)) (new : Array (Node μ)) :
    let xs := old.toList.filterMap Retained.key
    let ys := Keyed.keys new
    forChildren? old new =
      if xs.length = old.size ∧ ys.length = new.size ∧ xs.Nodup ∧ ys.Nodup
      then some (plan xs ys) else none := by
  simp [forChildren?,unique_eq,and_assoc]

end LeanGtk.KeyedMoves
