/-!
# Stack-safe folds

Plan.md §6.3 (patterns: the triple, imperative kernels) and the Gotcha "deep recursion":
per-element non-tail recursion overflows the stack near 64 Mi elements, so every loop over a
payload (pixels, bytes, glyphs, children) is one of these tail-recursive folds.

* `Fold.range lo hi init f` folds `f` over the indices `lo, lo+1, …, hi-1`.
* `Fold.array a init f` folds `f` over the elements of an `Array`, reading `a[i]'h` with a
  proven bound.
* `Fold.bytes b init f` folds `f` over the bytes of a `ByteArray`, reading `b[i]'h`; the
  boxed list `b.data.toList` appears only in the specification lemmas.
* `Fold.weigh cost xs` is the sum of a natural cost over a list.
* `Fold.sum` replaces the core `List.sum`, which recurses once per element, in compiled code of
  every module that imports this one.
* `Fold.zip` replaces the core `List.zip` in the same way.
* `Fold.ball` replaces the core test that something holds of every element of a list.

Each fold has an equation with `List.foldl` (its specification) and an invariant principle:
a property preserved by every step holds of the result. Nothing here performs `IO`.
-/

namespace LeanGtk
namespace Fold

/-! ## Ranges -/

/-- Fold `f` over the indices `lo, lo+1, …, hi-1`, left to right; tail-recursive. -/
def range {β : Type} (lo hi : Nat) (init : β) (f : β → Nat → β) : β :=
  if lo < hi then range (lo + 1) hi (f init lo) f else init
termination_by hi - lo

/-- One step of `range` when the range is non-empty. -/
theorem range_lt {β : Type} {lo hi : Nat} (h : lo < hi) (init : β) (f : β → Nat → β) :
    range lo hi init f = range (lo + 1) hi (f init lo) f := by
  rw [range]; simp [h]

/-- `range` over an empty range returns the initial value. -/
theorem range_ge {β : Type} {lo hi : Nat} (h : hi ≤ lo) (init : β) (f : β → Nat → β) :
    range lo hi init f = init := by
  rw [range]; simp [Nat.not_lt.mpr h]

/-- Specification: `range` is `List.foldl` over `List.range' lo (hi - lo)`. -/
theorem range_eq_list_foldl {β : Type} (lo hi : Nat) (init : β) (f : β → Nat → β) :
    range lo hi init f = (List.range' lo (hi - lo)).foldl f init := by
  suffices ∀ n lo (init : β), hi - lo = n →
      range lo hi init f = (List.range' lo n).foldl f init from this _ lo init rfl
  intro n
  induction n with
  | zero =>
    intro lo init hn
    rw [range_ge (by omega)]; rfl
  | succ n ih =>
    intro lo init hn
    rw [range_lt (by omega), List.range'_succ, List.foldl_cons, ih (lo + 1) _ (by omega)]

/-- Invariant principle for `range`: if `P lo init` holds and every step from index `i`
(with `lo ≤ i < hi`) preserves `P`, then `P hi` holds of the result. -/
theorem range_induction {β : Type} (P : Nat → β → Prop) {lo hi : Nat} (hle : lo ≤ hi)
    (init : β) (f : β → Nat → β) (h0 : P lo init)
    (step : ∀ i acc, lo ≤ i → i < hi → P i acc → P (i + 1) (f acc i)) :
    P hi (range lo hi init f) := by
  suffices ∀ n i (acc : β), hi - i = n → lo ≤ i → i ≤ hi → P i acc →
      P hi (range i hi acc f) from this _ lo init rfl (Nat.le_refl _) hle h0
  intro n
  induction n with
  | zero =>
    intro i acc hn _ hih hp
    have : i = hi := by omega
    subst this
    rw [range_ge (Nat.le_refl _)]; exact hp
  | succ n ih =>
    intro i acc hn hli _ hp
    rw [range_lt (by omega)]
    exact ih (i + 1) _ (by omega) (by omega) (by omega) (step i acc hli (by omega) hp)

/-! ## Arrays -/

/-- The loop of `Fold.array` from index `i`; tail-recursive with a proven bound. -/
def arrayFrom {α β : Type} (a : Array α) (f : β → α → β) (i : Nat) (acc : β) : β :=
  if h : i < a.size then arrayFrom a f (i + 1) (f acc (a[i]'h)) else acc
termination_by a.size - i

/-- Fold `f` over the elements of `a`, left to right; tail-recursive, no bounds checks. -/
def array {α β : Type} (a : Array α) (init : β) (f : β → α → β) : β :=
  arrayFrom a f 0 init

/-- The loop of `Fold.array` from index `i` folds over the elements from `i` on. -/
theorem arrayFrom_eq {α β : Type} (a : Array α) (f : β → α → β) (i : Nat) (acc : β) :
    arrayFrom a f i acc = (a.toList.drop i).foldl f acc := by
  suffices ∀ n i (acc : β), a.size - i = n →
      arrayFrom a f i acc = (a.toList.drop i).foldl f acc from this _ i acc rfl
  intro n
  induction n with
  | zero =>
    intro i acc hn
    rw [arrayFrom, dite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)]
    rfl
  | succ n ih =>
    intro i acc hn
    have h : i < a.size := by omega
    rw [arrayFrom, dite_eq_left_of_eq_true (eq_true h), ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by simp only [Array.length_toList]; exact h),
      List.foldl_cons, Array.getElem_toList]

/-- Specification: `Fold.array` is `List.foldl` over `a.toList`. -/
theorem array_eq_list_foldl {α β : Type} (a : Array α) (init : β) (f : β → α → β) :
    array a init f = a.toList.foldl f init := by
  simp only [array, arrayFrom_eq, List.drop_zero]

/-- `Fold.array` agrees with `Array.foldl`. -/
theorem array_eq_foldl {α β : Type} (a : Array α) (init : β) (f : β → α → β) :
    array a init f = a.foldl f init := by
  rw [array_eq_list_foldl, Array.foldl_toList]

/-- Invariant principle for `Fold.array`: if `P 0 init` holds and every step at a valid
index `i` preserves `P`, then `P a.size` holds of the result. -/
theorem array_induction {α β : Type} (a : Array α) (P : Nat → β → Prop) (init : β)
    (f : β → α → β) (h0 : P 0 init)
    (step : ∀ i (h : i < a.size) acc, P i acc → P (i + 1) (f acc (a[i]'h))) :
    P a.size (array a init f) := by
  suffices ∀ n i (acc : β), a.size - i = n → i ≤ a.size → P i acc →
      P a.size (arrayFrom a f i acc) from this _ 0 init rfl (Nat.zero_le _) h0
  intro n
  induction n with
  | zero =>
    intro i acc hn hi hp
    have : i = a.size := by omega
    subst this
    rw [arrayFrom, dite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl _))]; exact hp
  | succ n ih =>
    intro i acc hn _ hp
    have h : i < a.size := by omega
    rw [arrayFrom, dite_eq_left_of_eq_true (eq_true h)]
    exact ih (i + 1) _ (by omega) (by omega) (step i h acc hp)

/-! ## Byte arrays -/

/-- The loop of `Fold.bytes` from index `i`; tail-recursive with a proven bound. -/
def bytesFrom {β : Type} (b : ByteArray) (f : β → UInt8 → β) (i : Nat) (acc : β) : β :=
  if h : i < b.size then bytesFrom b f (i + 1) (f acc (b[i]'h)) else acc
termination_by b.size - i

/-- Fold `f` over the bytes of `b`, left to right; tail-recursive, unboxed reads. -/
def bytes {β : Type} (b : ByteArray) (init : β) (f : β → UInt8 → β) : β :=
  bytesFrom b f 0 init

/-- The loop of `Fold.bytes` from index `i` folds over the bytes from `i` on. -/
theorem bytesFrom_eq {β : Type} (b : ByteArray) (f : β → UInt8 → β) (i : Nat) (acc : β) :
    bytesFrom b f i acc = (b.data.toList.drop i).foldl f acc := by
  suffices ∀ n i (acc : β), b.size - i = n →
      bytesFrom b f i acc = (b.data.toList.drop i).foldl f acc from this _ i acc rfl
  intro n
  induction n with
  | zero =>
    intro i acc hn
    have hs : b.data.size = b.size := rfl
    rw [bytesFrom, dite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)]
    rfl
  | succ n ih =>
    intro i acc hn
    have h : i < b.size := by omega
    have hs : b.data.size = b.size := rfl
    rw [bytesFrom, dite_eq_left_of_eq_true (eq_true h), ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by simp only [Array.length_toList]; omega),
      List.foldl_cons, Array.getElem_toList, ByteArray.getElem_eq_getElem_data]

/-- Specification: `Fold.bytes` is `List.foldl` over the bytes `b.data.toList`. -/
theorem bytes_eq_list_foldl {β : Type} (b : ByteArray) (init : β) (f : β → UInt8 → β) :
    bytes b init f = b.data.toList.foldl f init := by
  simp only [bytes, bytesFrom_eq, List.drop_zero]

/-- Invariant principle for `Fold.bytes`: if `P 0 init` holds and every step at a valid
index `i` preserves `P`, then `P b.size` holds of the result. -/
theorem bytes_induction {β : Type} (b : ByteArray) (P : Nat → β → Prop) (init : β)
    (f : β → UInt8 → β) (h0 : P 0 init)
    (step : ∀ i (h : i < b.size) acc, P i acc → P (i + 1) (f acc (b[i]'h))) :
    P b.size (bytes b init f) := by
  suffices ∀ n i (acc : β), b.size - i = n → i ≤ b.size → P i acc →
      P b.size (bytesFrom b f i acc) from this _ 0 init rfl (Nat.zero_le _) h0
  intro n
  induction n with
  | zero =>
    intro i acc hn hi hp
    have : i = b.size := by omega
    subst this
    rw [bytesFrom, dite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl _))]; exact hp
  | succ n ih =>
    intro i acc hn _ hp
    have h : i < b.size := by omega
    rw [bytesFrom, dite_eq_left_of_eq_true (eq_true h)]
    exact ih (i + 1) _ (by omega) (by omega) (step i h acc hp)

/-! ## Sums -/

/-- Sum of a cost over a list, with one accumulator and no intermediate list. -/
def weigh {α : Type} (cost : α → Nat) (xs : List α) : Nat := xs.foldl (fun n x => n + cost x) 0

/-- Specification: `Fold.weigh` is the sum of the costs. -/
theorem weigh_eq {α : Type} (cost : α → Nat) (xs : List α) :
    weigh cost xs = (xs.map cost).sum := by
  rw [weigh, List.sum_eq_foldl_nat, List.foldl_map]

/-- `List.sum` without a stack frame per element. The additions keep their order and grouping, so
no law of the addition is needed. -/
def sum {α : Type _} [Add α] [Zero α] (xs : List α) : α := xs.toArray.foldr (· + ·) 0

/-- Compiled code sums lists in constant stack. -/
@[csimp] theorem sum_eq : @List.sum = @sum := by
  funext α _ _ xs
  simp [sum, List.sum]

/-! ## Pairs -/

/-- `List.zip` as a loop. The library compiles `zip` before it has a loop for `zipWith`, so its own `zip` uses
stack for each pair. -/
def zip {α : Type _} {β : Type _} (xs : List α) (ys : List β) : List (α × β) := List.zipWithTR Prod.mk xs ys

/-- Compiled code pairs lists in constant stack. -/
@[csimp] theorem zip_eq : @List.zip = @zip := by
  funext α β xs ys
  rw [zip,← List.zipWith_eq_zipWithTR]
  rfl

/-! ## Tests -/

/-- Whether `p` holds of every element. The library's `List.decidableBAll` uses stack for each element. -/
def ball {α : Type _} (p : α → Prop) [DecidablePred p] (xs : List α) : Decidable (∀ x, x ∈ xs → p x) :=
  decidable_of_iff (xs.all (fun x => decide (p x)) = true) (by simp)

/-- Compiled code tests lists in constant stack. -/
@[csimp] theorem ball_eq : @List.decidableBAll = @ball := by
  funext α p _ xs
  exact Subsingleton.elim _ _

end Fold
end LeanGtk
