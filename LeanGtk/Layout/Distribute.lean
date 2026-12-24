import LeanGtk.Core.Fold
import LeanGtk.Layout.Node

/-!
# Stack main-axis allocation (Plan.md §4.5 L-4, §5.4)

All arithmetic is in 1/64 px. Reserve nonnegative gaps and minima even on overflow.
Grant requests up to natural size in descending priority, breaking ties by child order.
Only the surplus beyond all natural sizes is distributed by flex weight. A child's
share is the difference of two cumulative quotients, so every remainder is carried
forward. Restore source order before handing out sizes. The common uniform-priority
case needs no sorting.
-/

namespace LeanGtk.Distribute

/-- One child's logical lengths and policy on the main axis. -/
structure Demand where
  minimum : Len := 0
  natural : Len := 0
  flex : Nat := 0
  priority : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- Select width or height from the summary without another intrinsic query. -/
def Demand.ofIntrinsic (main : Size → Len) (x : Intrinsics) : Demand :=
  ⟨main x.minimum, main x.natural, x.flex, x.priority⟩

/-- Nonnegative minimum in logical subpixels. -/
def Demand.base (x : Demand) : Nat := x.minimum.units.toNat

/-- Additional space requested by the natural size. -/
def Demand.want (x : Demand) : Nat := x.natural.units.toNat - x.base

/-- Total of a per-child quantity. -/
def total (f : Demand → Nat) (xs : List Demand) : Nat := (xs.map f).sum

/-- `total` in one pass and constant stack: a stack can have 2²⁰ children. -/
def totalFast (f : Demand → Nat) (xs : List Demand) : Nat := Fold.weigh f xs

/-- Compiled code uses the single pass. -/
@[csimp] theorem total_eq_fast : @total = @totalFast := by
  funext f xs
  exact (Fold.weigh_eq f xs).symm

/-- Cost of the interior gaps. -/
def gaps (spacing : Len) (count : Nat) : Nat := spacing.units.toNat * (count - 1)

/-- Minimum occupied space including gaps. -/
def required (xs : List Demand) (spacing : Len) : Nat :=
  total Demand.base xs + gaps spacing xs.length

/-- Natural occupied space for an unbounded proposal. -/
def natural (xs : List Demand) (spacing : Len) : Nat :=
  required xs spacing + total Demand.want xs

/-- Indexed demand so priority order can be undone after allocation. -/
abbrev Item := Demand × Nat

/-- A grant carries its source, natural growth and flex bonus separately. -/
structure Grant where
  item : Item
  growth : Nat
  bonus : Nat
  deriving Repr, DecidableEq

/-- Main length, including reserved minimum, in logical subpixels. -/
def Grant.units (g : Grant) : Nat := g.item.1.base + g.growth + g.bonus

/-- Main length ready for a tight child constraint. -/
def Grant.size (g : Grant) : Len := ⟨g.units⟩

/-- Share of surplus for a prefix of the priority-ordered children. Division by zero
returns zero when there is no flexibility. -/
def share (surplus weight seen : Nat) : Nat := surplus * seen / weight

/-- Cumulative natural requests and flex weight, with grants in reverse order. -/
structure Cursor where
  demand : Nat := 0
  seen : Nat := 0
  rev : List Grant := []

/-- Issue one grant. Natural requests saturate at the available budget. -/
def step (budget surplus weight : Nat) (acc : Cursor) (x : Item) : Cursor :=
  let seen := acc.seen + x.1.flex
  let growth := min x.1.want (budget - acc.demand)
  let bonus := share surplus weight seen - share surplus weight acc.seen
  ⟨acc.demand + x.1.want, seen, ⟨x,growth,bonus⟩ :: acc.rev⟩

/-- Natural growth and weighted flex in priority order. -/
def issue (budget surplus weight : Nat) (items : List Item) : List Grant :=
  (items.foldl (step budget surplus weight) {}).rev.reverse

/-- Higher priorities are served first. -/
def higher (a b : Item) : Bool := decide (a.1.priority ≥ b.1.priority)

/-- Restore increasing source indices. -/
def earlier (a b : Grant) : Bool := decide (a.item.2 ≤ b.item.2)

/-- Allocate a stack and return one grant per child in source order. -/
def allocate (xs : List Demand) (available spacing : Len) : List Grant :=
  let budget := available.units.toNat - required xs spacing
  let surplus := budget - total Demand.want xs
  let give := issue budget surplus (total Demand.flex xs)
  if xs.all (fun x => x.priority == (xs.head?.getD {}).priority) then give xs.zipIdx
  else (give (xs.zipIdx.mergeSort higher)).mergeSort earlier

/-- Array adapter for constructing `LayoutPlan.proposals`. -/
def sizes (xs : Array Intrinsics) (main : Size → Len) (available spacing : Len) : Array Len :=
  ((allocate (xs.toList.map (Demand.ofIntrinsic main)) available spacing).map Grant.size).toArray

/-- Occupied subpixels in the actual allocation, including gaps. -/
def occupied (gs : List Grant) (spacing : Len) : Nat :=
  (gs.map Grant.units).sum + gaps spacing gs.length

/-- A larger prefix of flex demand cannot receive fewer subpixels. -/
theorem share_mono (s w : Nat) {i j : Nat} (h : i ≤ j) : share s w i ≤ share s w j :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- A complete positive flex denominator assigns the entire surplus. -/
theorem share_full (s w : Nat) (h : 0 < w) : share s w w = s :=
  Nat.mul_div_cancel _ h

/-- The grant list follows the supplied processing order. -/
theorem issue_items (b s w : Nat) (is : List Item) :
    (issue b s w is).map Grant.item = is := by
  suffices ∀ a : Cursor, ((is.foldl (step b s w) a).rev.reverse.map Grant.item) =
      a.rev.reverse.map Grant.item ++ is by simpa [issue] using this {}
  induction is with
  | nil => simp
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, ih]
    simp [step]

/-- The complete size sum, with all remainders carried across child boundaries. -/
theorem issue_sum (b s w : Nat) (is : List Item) :
    ((issue b s w is).map Grant.units).sum =
      total Demand.base (is.map Prod.fst) + min b (total Demand.want (is.map Prod.fst)) +
      share s w (total Demand.flex (is.map Prod.fst)) := by
  suffices ∀ a : Cursor,
      ((is.foldl (step b s w) a).rev.map Grant.units).sum + min b a.demand + share s w a.seen =
      (a.rev.map Grant.units).sum + total Demand.base (is.map Prod.fst) +
      min b (a.demand + total Demand.want (is.map Prod.fst)) +
      share s w (a.seen + total Demand.flex (is.map Prod.fst)) by
    simpa [issue, share] using this {}
  induction is with
  | nil => simp [total]
  | cons x xs ih =>
    intro a
    have h := ih (step b s w a x)
    have hm := share_mono s w (Nat.le_add_right a.seen x.1.flex)
    simp only [List.foldl_cons, step, List.map_cons, List.sum_cons, Grant.units, total,
      Nat.add_assoc] at h ⊢
    omega

private theorem source_order (xs : List Demand) (n : Nat) :
    (xs.zipIdx n).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨?_, ih _⟩
    intro a ha
    have := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp ha).1
    exact Nat.le_trans (Nat.le_succ n) this

/-- Sorting for priorities preserves each child's identity and its original index. -/
theorem allocate_items (xs : List Demand) (a g : Len) :
    (allocate xs a g).map Grant.item = xs.zipIdx := by
  unfold allocate
  dsimp only
  split
  · exact issue_items ..
  · generalize h : issue _ _ _ _ = gs
    have hp : (gs.mergeSort earlier |>.map Grant.item).Perm xs.zipIdx := by
      refine ((List.mergeSort_perm _ _).map _).trans ?_
      rw [← h, issue_items]
      exact List.mergeSort_perm _ _
    refine List.Perm.eq_of_pairwise (le := fun x y => x.2 ≤ y.2) ?_ ?_ (source_order xs 0) hp
    · intro x y hx hy hxy hyx
      have he := Nat.le_antisymm hxy hyx
      have ha := List.mem_zipIdx_iff_getElem?.mp (hp.subset hx)
      rw [he, List.mem_zipIdx_iff_getElem?.mp hy] at ha
      exact Prod.ext (Option.some.inj ha.symm) he
    · rw [List.pairwise_map]
      have hs := List.pairwise_mergeSort (le := earlier)
        (by simp [earlier]; intros; omega) (by simp [earlier]; intros; omega) gs
      simpa [earlier, Function.comp_def] using hs

/-- One grant per child. -/
@[simp] theorem allocate_length (xs : List Demand) (a g : Len) :
    (allocate xs a g).length = xs.length := by
  simpa using congrArg List.length (allocate_items xs a g)

/-- One proposal size per child. -/
@[simp] theorem sizes_size (xs : Array Intrinsics) (main : Size → Len) (a g : Len) :
    (sizes xs main a g).size = xs.size := by simp [sizes]

private theorem issue_perm (xs : List Demand) {is : List Item} (hp : is.Perm xs.zipIdx)
    (b s w : Nat) :
    ((issue b s w is).map Grant.units).sum =
      total Demand.base xs + min b (total Demand.want xs) + share s w (total Demand.flex xs) := by
  have ht (f : Demand → Nat) : total f (is.map Prod.fst) = total f xs := by
    have hh : (is.map Prod.fst).Perm xs := by simpa using hp.map Prod.fst
    exact (hh.map f).sum_nat
  rw [issue_sum, ht, ht, ht]

/-- The actual allocation sum in closed form, including overflow, rigid and flexible
children. This identity also covers the empty stack. -/
theorem occupied_eq (xs : List Demand) (a g : Len) :
    occupied (allocate xs a g) g =
      if total Demand.flex xs = 0 then max (required xs g) (min (natural xs g) a.units.toNat)
      else max (required xs g) a.units.toNat := by
  let b := a.units.toNat - required xs g
  let s := b - total Demand.want xs
  let w := total Demand.flex xs
  have hs : ((allocate xs a g).map Grant.units).sum =
      total Demand.base xs + min b (total Demand.want xs) + share s w w := by
    unfold allocate
    dsimp only
    split
    · exact issue_perm xs (.refl _) ..
    · refine ((List.mergeSort_perm _ _).map _).sum_nat.trans ?_
      exact issue_perm xs (List.mergeSort_perm _ _) ..
  rw [occupied, allocate_length, hs]
  change _ = if w = 0 then _ else _
  split
  · next h =>
      rw [h]
      simp only [share, Nat.mul_zero, Nat.zero_div]
      unfold b natural required
      omega
  · next h =>
      rw [share_full _ _ (Nat.pos_of_ne_zero h)]
      unfold s b required
      omega

/-- Every processing prefix receives exactly its cumulative quotient. In particular
the carry over that prefix is strictly smaller than the denominator when positive. -/
theorem issue_bonus (b s w : Nat) (is : List Item) :
    ((issue b s w is).map Grant.bonus).sum =
      share s w (total Demand.flex (is.map Prod.fst)) := by
  suffices ∀ a : Cursor,
      ((is.foldl (step b s w) a).rev.map Grant.bonus).sum + share s w a.seen =
      (a.rev.map Grant.bonus).sum + share s w (a.seen + total Demand.flex (is.map Prod.fst)) by
    simpa [issue, share] using this {}
  induction is with
  | nil => simp [total]
  | cons x xs ih =>
    intro a
    have h := ih (step b s w a x)
    have hm := share_mono s w (Nat.le_add_right a.seen x.1.flex)
    simp only [List.foldl_cons, step, List.map_cons, List.sum_cons, total, Nat.add_assoc] at h ⊢
    omega

/-- Processing more children never changes a grant already issued. -/
theorem issue_prefix (b s w : Nat) (is rest : List Item) :
    (issue b s w (is ++ rest)).take is.length = issue b s w is := by
  have grow (a : Cursor) : ∃ tail, (rest.foldl (step b s w) a).rev.reverse =
      a.rev.reverse ++ tail := by
    induction rest generalizing a with
    | nil => exact ⟨[],by simp⟩
    | cons x xs ih =>
      rw [List.foldl_cons]
      obtain ⟨ys,h⟩ := ih (step b s w a x)
      rw [h]
      simp [step]
  have len : (issue b s w is).length = is.length := by
    simpa using congrArg List.length (issue_items b s w is)
  obtain ⟨ys,h⟩ := grow (is.foldl (step b s w) {})
  unfold issue at *
  rw [List.foldl_append,h,← len,List.take_left]

/-- Convert the public array of sizes to the same total used in the allocation law. -/
theorem sizes_sum (xs : Array Intrinsics) (main : Size → Len) (a g : Len) :
    ((sizes xs main a g).toList.map (fun l => l.units.toNat)).sum + gaps g xs.size =
      occupied (allocate (xs.toList.map (Demand.ofIntrinsic main)) a g) g := by
  simp [sizes, occupied, Function.comp_def, Grant.size]

/-- No request grows beyond natural size unless the child has positive flex. -/
theorem allocate_limits (xs : List Demand) (a g : Len) (r : Grant) (h : r ∈ allocate xs a g) :
    r.growth ≤ r.item.1.want ∧ (r.item.1.flex = 0 → r.bonus = 0) := by
  have issued (b s w : Nat) (is : List Item) (h : r ∈ issue b s w is) :
      r.growth ≤ r.item.1.want ∧ (r.item.1.flex = 0 → r.bonus = 0) := by
    simp only [issue, List.mem_reverse] at h
    suffices ∀ c : Cursor, r ∈ (is.foldl (step b s w) c).rev →
        r ∈ c.rev ∨ r.growth ≤ r.item.1.want ∧ (r.item.1.flex = 0 → r.bonus = 0) by
      exact (this {} h).resolve_left (by simp)
    clear h
    induction is with
    | nil => exact fun _ hh => .inl hh
    | cons x xs ih =>
      intro c hh
      rcases ih (step b s w c x) hh with hmem | done
      · simp only [step,List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · right
          refine ⟨Nat.min_le_left .., ?_⟩
          simp only
          intro hz
          simp [hz]
        · exact .inl hmem
      · exact .inr done
  unfold allocate at h
  dsimp only at h
  split at h
  · exact issued _ _ _ _ h
  · rw [List.mem_mergeSort] at h
    exact issued _ _ _ _ h

end LeanGtk.Distribute
