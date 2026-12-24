import LeanGtk.Graphics.FillLemmas

/-! # Sorting tiny arrays by an integer key (Plan.md §4.3 R-7, §8.4 P-1)

A sample line of a glyph has two or four crossings. `Array.mergeSort` splits
such an array into slices and allocates each part again. `sortBy` inserts in
place instead and keeps the merge sort above `insertionMax` entries, so the
work bound of the filler stays. The result equals the merge sort for every
array, ties included, because both sorts are stable.
-/

namespace LeanGtk.Raster.SmallSort

variable {α : Type}

/-- Longest array that is sorted by insertion. Chosen by measurement
(`docs/perf/experiments/fill-19.16.md`): most outlines of glyphs have fewer edges. -/
def insertionMax : Nat := 64

/-- Move entry `i` left past every entry with a larger key. -/
@[specialize] private def sink (key : α → Int) (xs : Array α) (i : Nat) (h : i < xs.size) : Array α :=
  match i with
  | 0 => xs
  | j+1 =>
    if key xs[j+1] < key xs[j] then
      sink key (xs.swap j (j+1)) j (by simp; omega)
    else xs

/-- `sink` moves entries and drops none. -/
private theorem size_sink (key : α → Int) (xs : Array α) (i : Nat) (h : i < xs.size) :
    (sink key xs i h).size = xs.size := by
  induction i generalizing xs with
  | zero => rfl
  | succ j ih =>
    rw [sink]
    split
    · rw [ih, Array.size_swap]
    · rfl

/-- Insert the entries `i, i+1, …` into the sorted front. -/
@[specialize] private def insertFrom (key : α → Int) (xs : Array α) (i : Nat) : Array α :=
  if h : i < xs.size then insertFrom key (sink key xs i h) (i+1) else xs
termination_by xs.size - i
decreasing_by rw [size_sink]; omega

/-- Stable sort by an integer key. -/
@[inline] def sortBy (key : α → Int) (xs : Array α) : Array α :=
  if xs.size ≤ insertionMax then insertFrom key xs 1
  else xs.mergeSort (fun a b => key a ≤ key b)

/-! ## Stable insertion on lists -/

private def order (key : α → Int) (a b : α) : Bool := decide (key a ≤ key b)

private def before (key : α → Int) (a : α) : List α → List α
  | [] => [a]
  | b :: t => if key a ≤ key b then a :: b :: t else b :: before key a t

private def behind (key : α → Int) (x : α) : List α → List α
  | [] => [x]
  | b :: t => if key b ≤ key x then b :: behind key x t else x :: b :: t

private theorem before_append (key : α → Int) (a : α) (l r : List α)
    (hl : ∀ b ∈ l, key b < key a) (hr : ∀ b ∈ r, key a ≤ key b) :
    before key a (l ++ r) = l ++ a :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [before, hr b (by simp)]
  | cons b l ih =>
    have := hl b (by simp)
    rw [List.cons_append, before, Buf.ite_neg (by omega),
      ih fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    rfl

private theorem order_trans (key : α → Int) (a b c : α) (h : order key a b) (g : order key b c) :
    order key a c := by simp [order] at *; omega

private theorem order_total (key : α → Int) (a b : α) : order key a b || order key b a := by
  simp [order]; omega

private theorem mergeSort_cons (key : α → Int) (a : α) (l : List α) :
    (a :: l).mergeSort (order key) = before key a (l.mergeSort (order key)) := by
  obtain ⟨l₁,l₂,h,g,lt⟩ := List.mergeSort_cons (order_trans key) (order_total key) a l
  have sorted := List.pairwise_mergeSort (order_trans key) (order_total key) (a :: l)
  rw [h] at sorted
  rw [h, g, before_append]
  · intro b hb; have := lt b hb; simp [order] at this; omega
  · intro b hb
    have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 b hb
    simpa [order] using this

private theorem commute (key : α → Int) (a x : α) (l : List α) :
    before key a (behind key x l) = behind key x (before key a l) := by
  induction l with
  | nil => simp only [before, behind]
  | cons b t ih =>
    by_cases h : key b ≤ key x <;> by_cases g : key a ≤ key b <;>
      by_cases k : key a ≤ key x <;> simp [before, behind, h, g, k, ih] <;> omega

private theorem mergeSort_snoc (key : α → Int) (l : List α) (x : α) :
    (l ++ [x]).mergeSort (order key) = behind key x (l.mergeSort (order key)) := by
  induction l with
  | nil => simp [behind]
  | cons a l ih => rw [List.cons_append, mergeSort_cons, ih, commute, ← mergeSort_cons]

private theorem behind_last (key : α → Int) (x y : α) (l : List α)
    (sorted : (l ++ [y]).Pairwise fun a b => key a ≤ key b) :
    behind key x (l ++ [y]) =
      if key x < key y then behind key x l ++ [y] else l ++ [y,x] := by
  induction l with
  | nil =>
    by_cases h : key x < key y
    · simp [behind, h, show ¬ key y ≤ key x by omega]
    · simp [behind, h, show key y ≤ key x by omega]
  | cons b l ih =>
    rw [List.cons_append] at sorted ⊢
    have tail := ih (List.pairwise_cons.mp sorted).2
    have := (List.pairwise_cons.mp sorted).1 y (by simp)
    by_cases h : key x < key y <;> by_cases g : key b ≤ key x <;>
      simp [behind, h, g, tail] <;> omega

/-! ## The array sort -/

private theorem sink_eq (key : α → Int) (xs : Array α) (i : Nat) (h : i < xs.size)
    (l r : List α) (x : α) (shape : xs.toList = l ++ x :: r) (len : l.length = i)
    (sorted : l.Pairwise fun a b => key a ≤ key b) :
    (sink key xs i h).toList = behind key x l ++ r := by
  induction i generalizing xs l r with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero len
    subst this
    simpa [sink, behind] using shape
  | succ j ih =>
    obtain ⟨m,y,rfl⟩ : ∃ m y, l = m ++ [y] :=
      ⟨l.dropLast, l.getLast (by intro e; simp [e] at len), (List.dropLast_concat_getLast _).symm⟩
    have hm : m.length = j := by simpa using len
    have ex : xs[j+1] = x := by
      rw [← Array.getElem_toList]
      simp only [shape]
      rw [List.getElem_append_right (by omega)]
      simp [hm]
    have ey : xs[j] = y := by
      rw [← Array.getElem_toList]
      simp only [shape, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp [hm]
    rw [sink, ex, ey, behind_last key x y m sorted]
    split
    · rw [ih (xs.swap j (j+1)) (by simp; omega) m (y :: r) ?_ hm
        (List.pairwise_append.mp sorted).1]
      · simp
      · rw [Array.toList_swap, ex, ey, shape]
        subst hm
        simp
    · simp [shape]

private theorem insertFrom_eq (key : α → Int) (xs : Array α) (i : Nat) (l r : List α)
    (shape : xs.toList = l.mergeSort (order key) ++ r) (len : l.length = i) :
    (insertFrom key xs i).toList = (l ++ r).mergeSort (order key) := by
  induction r generalizing xs i l with
  | nil =>
    have size : xs.size = i := by
      have := congrArg List.length shape
      simpa [len] using this
    rw [insertFrom, dite_eq_right (by omega), shape, List.append_nil, List.append_nil]
  | cons x r ih =>
    have size : i < xs.size := by
      have := congrArg List.length shape
      simp [len] at this
      omega
    rw [insertFrom, dite_eq_left size, ih _ (i+1) (l ++ [x]) ?_ (by simp [len])]
    · simp
    · rw [mergeSort_snoc]
      apply sink_eq key xs i size _ r x shape (by simpa using len)
      exact (List.pairwise_mergeSort (order_trans key) (order_total key) l).imp
        fun h => of_decide_eq_true h

/-- Insertion and merge sort give the same array, also among equal keys. -/
theorem sortBy_eq (key : α → Int) (xs : Array α) :
    sortBy key xs = xs.mergeSort (fun a b => key a ≤ key b) := by
  unfold sortBy
  split
  · rw [Array.mergeSort_eq_toArray_mergeSort_toList]
    apply Array.toList_inj.mp
    obtain ⟨xs⟩ := xs
    cases xs with
    | nil => simp [insertFrom]
    | cons x xs => exact insertFrom_eq key _ 1 [x] xs (by simp) rfl
  · rfl

/-! ## Crossings and edges -/

/-- The crossings of a sample line, sorted by position. -/
def crossings (act : Array Edge) (ys : Int) : Array (Int × Int) :=
  sortBy (·.1) (act.foldl (crossStep ys) #[])

/-- The reference order is kept, also among crossings at one position. -/
theorem crossings_eq : crossings = Raster.crossings := by
  funext act ys
  exact sortBy_eq ..

/-- The edges sorted by their top. -/
def sortEdges (edges : Array Edge) : Array Edge := sortBy (·.y0) edges

/-- The reference order is kept, also among edges with one top. -/
theorem sortEdges_eq : sortEdges = Raster.sortEdges := by
  funext edges
  exact sortBy_eq ..

end LeanGtk.Raster.SmallSort
