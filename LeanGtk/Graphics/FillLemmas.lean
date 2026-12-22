import LeanGtk.Graphics.Fill

/-!
# The scanline filler equals the coverage specification (Plan.md §4.3 R-7; task 2.3)

`fill_eq_spec`: for every device pixel `(x, y)`,
`(fill es rule clip cfg).get x y = Coverage.spec es rule clip cfg x y`.

The proof follows the filler's structure:

1. **Accumulator** (`psum`, `psum_addSpan`): after a prefix sum, `addSpan` adds to pixel `i`
   the number of subpixel cells of `[256·i, 256·i + 256)` inside the span.
2. **Sweep** (`sweep_psum`): sweeping sorted crossings adds to each pixel the number of its
   cells whose running winding is inside the rule and that have a crossing to their right
   (`cellIn`); this depends only on the multiset of crossings (`cellIn_perm`).
3. **Crossings** (`cellIn_crossings`): the crossings of the active edges are those of all
   edges once the active list holds exactly the edges crossing the line, so `cellIn` is
   `Coverage.insideAt`.
4. **Activation** (`Inv`, `rowStep_spec`): before each row the active list is the consumed
   prefix of the sorted edges minus those ended above the row; after activation no
   unconsumed edge reaches the row.
5. **Rows** (`rowLoop_rd`): row `j` of the mask holds `covByte S (area …)` of its pixels.
6. **Bounding box** (`insideAt_outside_bbox`): outside the edges' bounding box no cell is
   inside (`Edge.xAt` lies between the edge's endpoints, `xAt_bounds`), so the specification
   is 0 there, where the mask reads 0.
-/

namespace LeanGtk

namespace Raster

open Coverage

namespace FillProof

/-! ## 1. The accumulator -/

/-- Prefix sum `acc[0] + … + acc[n - 1]` (entries past the end count 0). -/
def psum (acc : Array Int) : Nat → Int
  | 0 => 0
  | n + 1 => psum acc n + acc.getD n 0

/-- Adding `d` at index `m` adds `d` to every prefix sum longer than `m`. -/
theorem psum_modify (acc : Array Int) (m : Nat) (f : Int → Int) (d : Int)
    (hf : ∀ v, f v = v + d) (hm : m < acc.size) :
    ∀ n, psum (acc.modify m f) n = psum acc n + if m < n then d else 0
  | 0 => by simp [psum]
  | n + 1 => by
    simp only [psum]
    rw [psum_modify acc m f d hf hm n]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases e : m = n
    · subst e
      simp only [ite_true, Nat.lt_irrefl, ite_false, Nat.lt_succ_self]
      rw [Array.getElem?_eq_getElem hm]
      simp [hf]; omega
    · simp only [e, ite_false]
      by_cases h : m < n
      · simp only [h, ite_true, show m < n + 1 by omega]; omega
      · simp only [h, ite_false, show ¬ m < n + 1 by omega]; omega

/-- The prefix sums of a zero accumulator are 0. -/
theorem psum_replicate (k : Nat) : ∀ n, psum (Array.replicate k (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [psum, psum_replicate k n, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl

/-- Number of the cells `p + k`, `k < n`, inside `[a, b)`. -/
theorem natSum_interval (a b p : Int) : ∀ n,
    ((natSum (fun k => if a ≤ p + k ∧ p + k < b then 1 else 0) n : Nat) : Int) =
      max 0 (min b (p + n) - max a p)
  | 0 => by simp [natSum]; omega
  | n + 1 => by
    simp only [natSum]
    have ih := natSum_interval a b p n
    by_cases h : a ≤ p + n ∧ p + n < b
    · simp only [h, and_self, ite_true]; push_cast; omega
    · simp only [h, ite_false]; push_cast; omega

/-- **`addSpan` adds the span's cells to each pixel.** For a pixel `i < w` of an accumulator
of size `w + 2`, after a prefix sum the span `[xa, xb)` adds the number of cells of
`[256·i, 256·i + 256)` inside it. -/
theorem psum_addSpan (acc : Array Int) (w : Nat) (xa xb : Int) (hs : acc.size = w + 2)
    (i : Nat) (hi : i < w) :
    psum (addSpan acc w xa xb) (i + 1) = psum acc (i + 1) +
      ((natSum (fun k => if xa ≤ 256 * (i : Int) + k ∧ 256 * (i : Int) + k < xb then 1 else 0)
        256 : Nat) : Int) := by
  rw [natSum_interval]
  unfold addSpan subUnit
  dsimp only
  generalize hA : max 0 (min ((w : Int) * 256) xa) = a
  generalize hB : max 0 (min ((w : Int) * 256) xb) = b
  split
  · rename_i hab
    split
    · rename_i he
      rw [psum_modify _ _ _ (-(b - a)) (fun v => by omega) (by simp only [Array.size_modify]; omega),
        psum_modify _ _ _ (b - a) (fun v => rfl) (by omega)]
      split <;> split <;> omega
    · rename_i he
      rw [psum_modify _ _ _ (-(b % 256)) (fun v => by omega)
          (by simp only [Array.size_modify]; omega),
        psum_modify _ _ _ (b % 256 - 256) (fun v => rfl)
          (by simp only [Array.size_modify]; omega),
        psum_modify _ _ _ (a % 256) (fun v => rfl)
          (by simp only [Array.size_modify]; omega),
        psum_modify _ _ _ (256 - a % 256) (fun v => rfl) (by omega)]
      split <;> split <;> split <;> split <;> omega
  · omega

/-! ## 2. The sweep -/

/-- Equal summands give equal sums after a common offset (avoids `congr`, which unfolds the
256-term sum). -/
theorem add_natSum_congr {a : Int} {f g : Nat → Nat} (h : ∀ k, k < 256 → f k = g k) :
    a + ((natSum f 256 : Nat) : Int) = a + ((natSum g 256 : Nat) : Int) := by
  rw [natSum_congr h]

/-- Running winding of the crossings `cs` at cell `u`: the sum of the windings of the
crossings at or left of `u`. -/
def wnL (cs : List (Int × Int)) (u : Int) : Int := (cs.map fun c => if c.1 ≤ u then c.2 else 0).sum

/-- Is cell `u` inside, given the crossings `cs` of its line: the rule accepts its running
winding and some crossing lies right of it. -/
def cellIn (rule : FillRule) (cs : List (Int × Int)) (u : Int) : Bool :=
  inside rule (wnL cs u) && cs.any (fun c => decide (u < c.1))

/-- Crossings sorted by `x`. -/
abbrev Sorted (cs : List (Int × Int)) : Prop := cs.Pairwise (fun a b => a.1 ≤ b.1)

/-- No crossings, winding 0. -/
theorem wnL_nil (u : Int) : wnL [] u = 0 := rfl

/-- Appending a crossing adds its winding when it is at or left of the cell. -/
theorem wnL_append (P : List (Int × Int)) (c : Int × Int) (u : Int) :
    wnL (P ++ [c]) u = wnL P u + if c.1 ≤ u then c.2 else 0 := by
  simp [wnL, List.map_append, List.sum_append]

/-- Right of every crossing the running winding is the total winding. -/
theorem wnL_all (P : List (Int × Int)) (u : Int) (h : ∀ d ∈ P, d.1 ≤ u) :
    wnL P u = (P.map (·.2)).sum := by
  induction P with
  | nil => rfl
  | cons d l ih =>
    simp only [wnL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    simp [h d List.mem_cons_self]

/-- Invariant of the sweep after the crossings `P`: state `(wn, px, acc)` with `wn` the total
winding of `P`, `px` its last (largest) crossing, and the cells left of `px` whose running
winding is inside added to `acc` (relative to the start accumulator `acc0`). -/
def SInv (rule : FillRule) (w : Nat) (bx : Int) (acc0 : Array Int) (P : List (Int × Int))
    (st : Int × Int × Array Int) : Prop :=
  st.1 = (P.map (·.2)).sum ∧ (∀ d ∈ P, d.1 ≤ st.2.1) ∧ (P = [] ∨ ∃ d ∈ P, d.1 = st.2.1) ∧
    st.2.2.size = w + 2 ∧
    ∀ i, i < w → psum st.2.2 (i + 1) = psum acc0 (i + 1) +
      ((natSum (fun k => if (decide (bx + 256 * (i : Int) + k < st.2.1) &&
        inside rule (wnL P (bx + 256 * (i : Int) + k))) = true then 1 else 0) 256 : Nat) : Int)

/-- One cell across one sweep step. -/
theorem cell_step (rule : FillRule) (P : List (Int × Int)) (c : Int × Int) (wn px u : Int)
    (hwn : wn = (P.map (·.2)).sum) (hle : ∀ d ∈ P, d.1 ≤ px)
    (hex : P = [] ∨ ∃ d ∈ P, d.1 = px) (hc : ∀ d ∈ P, d.1 ≤ c.1) :
    (if (decide (u < px) && inside rule (wnL P u)) = true then 1 else 0) +
      (if inside rule wn = true ∧ px ≤ u ∧ u < c.1 then 1 else 0) =
    (if (decide (u < c.1) && inside rule (wnL (P ++ [c]) u)) = true then 1 else 0) := by
  rw [wnL_append]
  rcases hex with rfl | ⟨d, hd, hdx⟩
  · simp only [List.map_nil, List.sum_nil] at hwn
    subst hwn
    by_cases hu : u < c.1
    · have : ¬ c.1 ≤ u := by omega
      simp [wnL_nil, this, inside_zero]
    · simp [wnL_nil, inside_zero, hu]
  · have hpx : px ≤ c.1 := hdx ▸ hc d hd
    by_cases h1 : u < px
    · have h2 : u < c.1 := by omega
      have h3 : ¬ c.1 ≤ u := by omega
      have h4 : ¬ px ≤ u := by omega
      simp [h1, h2, h3, h4]
    · by_cases h2 : u < c.1
      · have h3 : ¬ c.1 ≤ u := by omega
        have hw : wnL P u = wn := by
          rw [hwn]; exact wnL_all P u (fun e he => by have := hle e he; omega)
        simp [h1, h2, h3, hw, show px ≤ u by omega]
      · simp [h1, h2]

/-- One sweep step keeps the invariant. -/
theorem sweepStep_inv (rule : FillRule) (w : Nat) (bx : Int) (acc0 : Array Int)
    (P : List (Int × Int)) (st : Int × Int × Array Int) (c : Int × Int)
    (h : SInv rule w bx acc0 P st) (hc : ∀ d ∈ P, d.1 ≤ c.1) :
    SInv rule w bx acc0 (P ++ [c]) (sweepStep rule w bx st c) := by
  obtain ⟨hwn, hle, hex, hs, hp⟩ := h
  have hstep : ∀ i, i < w → psum (sweepStep rule w bx st c).2.2 (i + 1) = psum st.2.2 (i + 1) +
      ((natSum (fun k => if inside rule st.1 = true ∧ st.2.1 ≤ bx + 256 * (i : Int) + k ∧
        bx + 256 * (i : Int) + k < c.1 then 1 else 0) 256 : Nat) : Int) := by
    intro i hi
    unfold sweepStep
    dsimp only
    by_cases hin : inside rule st.1 = true
    · simp only [hin, ite_true, true_and]
      rw [psum_addSpan _ w _ _ hs i hi]
      apply add_natSum_congr
      intro k _
      have : (st.2.1 - bx ≤ 256 * (i : Int) + k ∧ 256 * (i : Int) + k < c.1 - bx) ↔
          (st.2.1 ≤ bx + 256 * (i : Int) + k ∧ bx + 256 * (i : Int) + k < c.1) := by omega
      simp only [this]
    · simp only [hin, Bool.false_eq_true, false_and, ite_false]
      have : natSum (fun _ => 0) 256 = 0 := by rw [natSum_const]
      rw [this]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sweepStep, hwn, List.map_append, List.sum_append]
  · intro d hd
    simp only [sweepStep]
    rcases List.mem_append.mp hd with hd | hd
    · exact hc d hd
    · simp at hd; subst hd; exact Int.le_refl _
  · exact Or.inr ⟨c, by simp, rfl⟩
  · unfold sweepStep; dsimp only; split
    · unfold addSpan; dsimp only; split
      · split <;> simp [hs]
      · exact hs
    · exact hs
  · intro i hi
    rw [hstep i hi, hp i hi, Int.add_assoc, ← Int.natCast_add, ← natSum_add]
    apply add_natSum_congr
    intro k _
    exact cell_step rule P c st.1 st.2.1 _ hwn hle hex hc

/-- The sweep over sorted crossings keeps the invariant. -/
theorem foldl_sweepStep_inv (rule : FillRule) (w : Nat) (bx : Int) (acc0 : Array Int) :
    ∀ (R P : List (Int × Int)) (st : Int × Int × Array Int), SInv rule w bx acc0 P st →
      Sorted (P ++ R) → SInv rule w bx acc0 (P ++ R) (R.foldl (sweepStep rule w bx) st)
  | [], P, st, h, _ => by simpa using h
  | c :: R, P, st, h, hs => by
    simp only [List.foldl_cons]
    have hc : ∀ d ∈ P, d.1 ≤ c.1 := by
      intro d hd
      exact (List.pairwise_append.mp hs).2.2 d hd c List.mem_cons_self
    have := foldl_sweepStep_inv rule w bx acc0 R (P ++ [c]) (sweepStep rule w bx st c)
      (sweepStep_inv rule w bx acc0 P st c h hc) (by simpa using hs)
    simpa using this

/-- **The sweep adds the inside cells.** Sweeping sorted crossings over an accumulator of size
`w + 2` adds to pixel `i < w` the number of its cells `bx + 256·i + k` that are inside
(`cellIn`), and keeps the size. -/
theorem sweep_psum (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (acc : Array Int) (hsort : Sorted cs.toList) (hs : acc.size = w + 2) :
    (sweep rule w bx cs acc).size = w + 2 ∧
    ∀ i, i < w → psum (sweep rule w bx cs acc) (i + 1) = psum acc (i + 1) +
      ((natSum (fun k => if cellIn rule cs.toList (bx + 256 * (i : Int) + k) = true then 1 else 0)
        256 : Nat) : Int) := by
  have h0 : SInv rule w bx acc [] (0, 0, acc) := by
    refine ⟨rfl, by simp, Or.inl rfl, hs, fun i _ => ?_⟩
    have : natSum (fun k => if (decide (bx + 256 * (i : Int) + k < 0) &&
        inside rule (wnL [] (bx + 256 * (i : Int) + k))) = true then 1 else 0) 256 = 0 := by
      rw [natSum_congr (g := fun _ => 0) (fun k _ => by simp [wnL_nil, inside_zero]),
        natSum_const]
    rw [this]; simp
  have h := foldl_sweepStep_inv rule w bx acc cs.toList [] (0, 0, acc) h0 (by simpa using hsort)
  simp only [List.nil_append] at h
  obtain ⟨_, hle, hex, hsz, hp⟩ := h
  unfold sweep
  rw [← Array.foldl_toList]
  refine ⟨hsz, fun i hi => ?_⟩
  rw [hp i hi]
  apply add_natSum_congr
  intro k _
  generalize bx + 256 * (i : Int) + k = u
  unfold cellIn
  rcases hex with he | ⟨d, hd, hdx⟩
  · rw [he]; simp [wnL_nil, inside_zero]
  · have : decide (u < (cs.toList.foldl (sweepStep rule w bx) (0, 0, acc)).2.1) =
        cs.toList.any (fun c => decide (u < c.1)) := by
      by_cases hu : u < (cs.toList.foldl (sweepStep rule w bx) (0, 0, acc)).2.1
      · simp only [hu, decide_true]
        symm; rw [List.any_eq_true]; exact ⟨d, hd, by simp; omega⟩
      · simp only [hu, decide_false]
        symm; rw [List.any_eq_false]
        intro c hc; have := hle c hc; simp; omega
    rw [this, Bool.and_comm]

/-! ## 3. Crossings -/

/-- Sums of integers are invariant under permutation. -/
theorem perm_sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `any` is invariant under permutation. -/
theorem perm_any {α : Type} {l₁ l₂ : List α} (p : α → Bool) (h : l₁.Perm l₂) :
    l₁.any p = l₂.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hp⟩; exact ⟨a, h.mem_iff.mp ha, hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨a, h.mem_iff.mpr ha, hp⟩

/-- `cellIn` depends only on the multiset of crossings. -/
theorem cellIn_perm (rule : FillRule) {l₁ l₂ : List (Int × Int)} (h : l₁.Perm l₂) (u : Int) :
    cellIn rule l₁ u = cellIn rule l₂ u := by
  unfold cellIn wnL
  rw [perm_sum_int (h.map _), perm_any _ h]

/-- The crossing `(x, winding)` of an edge with line `ys`. -/
def crossOf (ys : Int) (e : Edge) : Int × Int := (e.xAt ys, e.wind)

/-- The crossings collected by `crossStep`, in edge order. -/
theorem foldl_crossStep (ys : Int) : ∀ (l : List Edge) (init : Array (Int × Int)),
    (l.foldl (crossStep ys) init).toList =
      init.toList ++ ((l.filter fun e => crosses e ys).map (crossOf ys))
  | [], init => by simp
  | e :: l, init => by
    simp only [List.foldl_cons]
    rw [foldl_crossStep ys l]
    unfold crossStep crosses
    by_cases h : e.y0 ≤ ys ∧ ys < e.y1
    · simp [h, crossOf]
    · simp only [h, ite_false]
      have : (decide (e.y0 ≤ ys) && decide (ys < e.y1)) = false := by
        by_cases h1 : e.y0 ≤ ys
        · have h2 : ¬ ys < e.y1 := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp [this]

/-- `crossings` is a sorted permutation of the crossings of the active edges. -/
theorem crossings_spec (act : Array Edge) (ys : Int) :
    (crossings act ys).toList.Perm ((act.toList.filter fun e => crosses e ys).map (crossOf ys)) ∧
      Sorted (crossings act ys).toList := by
  unfold crossings
  constructor
  · have h1 := Array.mergeSort_perm (xs := act.foldl (crossStep ys) #[])
      (le := fun a b => decide (a.1 ≤ b.1))
    rw [Array.perm_iff_toList_perm] at h1
    refine h1.trans ?_
    rw [← Array.foldl_toList, foldl_crossStep]
    simp
  · have := Array.pairwise_mergeSort (xs := act.foldl (crossStep ys) #[])
      (le := fun a b => decide (a.1 ≤ b.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega)
    exact this.imp (fun h => by simpa using h)

/-- The running winding of the crossings of an edge list is the sum of `Coverage.windAt`. -/
theorem wnL_edges (ys u : Int) : ∀ L : List Edge,
    wnL ((L.filter fun e => crosses e ys).map (crossOf ys)) u = (L.map fun e => windAt e ys u).sum
  | [] => rfl
  | e :: l => by
    have ih := wnL_edges ys u l
    have hw : windAt e ys u =
        if crosses e ys = true then (if e.xAt ys ≤ u then e.wind else 0) else 0 := by
      unfold windAt; cases crosses e ys <;> simp
    unfold wnL at ih ⊢
    rw [List.map_cons, List.sum_cons, ← ih, hw]
    cases hc : crosses e ys <;> simp [hc, crossOf]

/-- A crossing of an edge list right of `u` is an edge crossing the line right of `u`. -/
theorem any_edges (ys u : Int) : ∀ L : List Edge,
    ((L.filter fun e => crosses e ys).map (crossOf ys)).any (fun c => decide (u < c.1)) =
      L.any fun e => crosses e ys && decide (u < e.xAt ys)
  | [] => rfl
  | e :: l => by
    have ih := any_edges ys u l
    rw [List.any_cons, ← ih]
    cases hc : crosses e ys <;> simp [hc, crossOf]

/-- `cellIn` on the crossings of an edge list is the winding test of `Coverage.insideAt`. -/
theorem cellIn_edges (rule : FillRule) (ys u : Int) (L : List Edge) :
    cellIn rule ((L.filter fun e => crosses e ys).map (crossOf ys)) u =
      (inside rule (L.map fun e => windAt e ys u).sum &&
        L.any fun e => crosses e ys && decide (u < e.xAt ys)) := by
  unfold cellIn
  rw [wnL_edges, any_edges]

/-- **The sweep's cells are the specification's cells.** When the active edges crossing line
`ys` are those of `edges` up to order, a cell is inside for the crossings of the active edges
exactly when `Coverage.insideAt` says so. -/
theorem cellIn_crossings (rule : FillRule) (edges act : Array Edge) (ys u : Int)
    (h : (act.toList.filter fun e => crosses e ys).Perm
      (edges.toList.filter fun e => crosses e ys)) :
    cellIn rule (crossings act ys).toList u = insideAt rule edges ys u := by
  rw [cellIn_perm rule (crossings_spec act ys).1, cellIn_perm rule (h.map _), cellIn_edges]
  rfl

/-! ## 4. Activation -/

/-- Edges sorted by their top `y0`, as index comparisons. -/
def SortedY (es : Array Edge) : Prop :=
  ∀ i j (hi : i < es.size) (hj : j < es.size), i ≤ j → es[i].y0 ≤ es[j].y0

/-- `sortEdges` sorts. -/
theorem sortEdges_sorted (edges : Array Edge) : SortedY (sortEdges edges) := by
  intro i j hi hj hij
  have hp := Array.pairwise_mergeSort (xs := edges) (le := fun a b => decide (a.y0 ≤ b.y0))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega)
  rcases Nat.lt_or_eq_of_le hij with h | h
  · have := List.pairwise_iff_getElem.mp hp i j (by simpa [sortEdges] using hi) (by simpa [sortEdges] using hj) h
    simpa [sortEdges] using this
  · subst h; exact Int.le_refl _

/-- **What `activate` does**: with enough fuel it appends the edges `es[idx … idx')` to the
active list, and every edge from `idx'` on starts at or below `bot`. -/
theorem activate_spec (es : Array Edge) (hs : SortedY es) (bot : Int) :
    ∀ fuel idx act, idx ≤ es.size → es.size ≤ idx + fuel →
      idx ≤ (activate es bot fuel idx act).1 ∧ (activate es bot fuel idx act).1 ≤ es.size ∧
      (activate es bot fuel idx act).2.toList =
        act.toList ++ (es.toList.take (activate es bot fuel idx act).1).drop idx ∧
      ∀ k (hk : k < es.size), (activate es bot fuel idx act).1 ≤ k → bot ≤ es[k].y0
  | 0, idx, act, h1, h2 => by
    simp only [activate]
    refine ⟨Nat.le_refl _, h1, ?_, fun k hk hk' => by omega⟩
    have : idx = es.size := by omega
    subst this; simp
  | fuel + 1, idx, act, h1, h2 => by
    simp only [activate]
    split
    · rename_i e he
      have hlt : idx < es.size := by
        rcases Nat.lt_or_ge idx es.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at he; cases he
      have hee : es[idx] = e := by
        rw [Array.getElem?_eq_getElem hlt] at he; exact Option.some.inj he
      split
      · have ih := activate_spec es hs bot fuel (idx + 1) (act.push e) (by omega) (by omega)
        generalize activate es bot fuel (idx + 1) (act.push e) = ev at ih
        obtain ⟨i1, i2, i3, i4⟩ := ih
        refine ⟨by omega, i2, ?_, i4⟩
        rw [i3, Array.toList_push, List.append_assoc]
        congr 1
        have hl : idx < (es.toList.take ev.1).length := by simp; omega
        rw [List.drop_eq_getElem_cons (i := idx) hl]
        simp [hee]
      · rename_i hnot
        refine ⟨Nat.le_refl _, h1, by simp, fun k hk hk' => ?_⟩
        have := hs idx k hlt hk hk'
        rw [hee] at this; omega
    · rename_i he
      have : es.size ≤ idx := by
        rcases Nat.lt_or_ge idx es.size with h | h
        · rw [Array.getElem?_eq_getElem h] at he; cases he
        · exact h
      have : idx = es.size := by omega
      subst this
      refine ⟨Nat.le_refl _, Nat.le_refl _, by simp, fun k hk hk' => by omega⟩

/-- Row invariant before pixel row `r`: the active list is the consumed prefix of the sorted
edges minus the edges ending at or above some height `T ≤ 256·r`. -/
def Inv (es : Array Edge) (r : Int) (st : RState) : Prop :=
  st.idx ≤ es.size ∧
    ∃ T : Int, T ≤ r * 256 ∧ st.active.toList = (es.toList.take st.idx).filter fun e => decide (T < e.y1)

/-- The initial state satisfies the invariant at every row. -/
theorem inv_init (es : Array Edge) (r : Int) : Inv es r {} :=
  ⟨Nat.zero_le _, r * 256, Int.le_refl _, by simp⟩

/-- **Activation of a row.** Under the invariant, after activating the edges of row `r` and
dropping those ending at or above its top, the active edges crossing any line of the row are
exactly the sorted edges crossing it, and the invariant holds before row `r + 1`. -/
theorem activate_row (es : Array Edge) (hs : SortedY es) (r : Int) (st : RState)
    (h : Inv es r st) :
    let ev := activate es (r * subUnit + subUnit) es.size st.idx st.active
    let act := ev.2.filter (fun e => r * subUnit < e.y1)
    (∀ ys, r * 256 ≤ ys → ys < r * 256 + 256 →
      (act.toList.filter fun e => crosses e ys) = es.toList.filter fun e => crosses e ys) ∧
    ev.1 ≤ es.size ∧
    act.toList = (es.toList.take ev.1).filter fun e => decide (r * 256 < e.y1) := by
  intro ev act
  obtain ⟨hidx, T, hT, hact⟩ := h
  have ha := activate_spec es hs (r * subUnit + subUnit) es.size st.idx st.active hidx (by omega)
  obtain ⟨a1', a2', a3', a4'⟩ := ha
  have a1 : st.idx ≤ ev.1 := a1'
  have a2 : ev.1 ≤ es.size := a2'
  have a3 : ev.2.toList = st.active.toList ++ (es.toList.take ev.1).drop st.idx := a3'
  have a4 : ∀ k (hk : k < es.size), ev.1 ≤ k → r * subUnit + subUnit ≤ es[k].y0 := a4'
  clear a1' a2' a3' a4'
  have hsub : subUnit = 256 := rfl
  have hacts : act.toList = (es.toList.take ev.1).filter fun e => decide (r * 256 < e.y1) := by
    simp only [act, Array.toList_filter, hsub]
    show (ev.2.toList.filter _) = _
    rw [a3, hact, List.filter_append, List.filter_filter]
    have e1 : ((es.toList.take st.idx).filter fun e =>
        decide (r * 256 < e.y1) && decide (T < e.y1)) =
        (es.toList.take st.idx).filter fun e => decide (r * 256 < e.y1) := by
      apply List.filter_congr
      intro e _
      by_cases h1 : r * 256 < e.y1
      · simp [h1, show T < e.y1 by omega]
      · simp [h1]
    rw [e1, ← List.filter_append]
    congr 1
    have := List.take_append_drop st.idx (es.toList.take ev.1)
    rw [List.take_take, Nat.min_eq_left a1] at this
    exact this
  refine ⟨fun ys hy1 hy2 => ?_, a2, hacts⟩
  rw [hacts, List.filter_filter]
  conv => rhs; rw [← List.take_append_drop ev.1 es.toList]
  rw [List.filter_append]
  have hnil : ((es.toList.drop ev.1).filter fun e => crosses e ys) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_drop]
    have hk' : ev.1 + k < es.size := by simp at hk; omega
    have := a4 (ev.1 + k) hk' (by omega)
    simp only [Array.getElem_toList, crosses, hsub] at this ⊢
    simp; omega
  rw [hnil, List.append_nil]
  apply List.filter_congr
  intro e _
  unfold crosses
  by_cases h1 : e.y0 ≤ ys <;> by_cases h2 : ys < e.y1 <;> simp [h1, h2] <;> omega

/-! ## 5. Rows -/

/-- Peel off the first summand. -/
theorem natSum_succ' (f : Nat → Nat) : ∀ n, natSum f (n + 1) = f 0 + natSum (fun k => f (k + 1)) n
  | 0 => by simp [natSum]
  | n + 1 => by
    rw [natSum, natSum_succ' f n, natSum]; omega

/-- **The sample lines of a row.** When the active edges crossing each line of row `r` are
those of `edges` up to order, `sampleLoop` adds to pixel `i < w` the exact lengths
(`Coverage.lineLen`) of the lines `j, j + 1, …` of pixel `(x0 + i, r)`. -/
theorem sampleLoop_psum (rule : FillRule) (edges act : Array Edge) (S w : Nat) (x0 r : Int)
    (hact : ∀ ys, r * 256 ≤ ys → ys < r * 256 + 256 →
      (act.toList.filter fun e => crosses e ys).Perm (edges.toList.filter fun e => crosses e ys)) :
    ∀ fuel j (acc : Array Int), acc.size = w + 2 → j + fuel ≤ S →
      (sampleLoop rule S w (x0 * subUnit) (r * subUnit) act fuel j acc).size = w + 2 ∧
      ∀ i, i < w → psum (sampleLoop rule S w (x0 * subUnit) (r * subUnit) act fuel j acc) (i + 1) =
        psum acc (i + 1) +
          ((natSum (fun t => lineLen edges rule (sampleY S r (j + t)) (x0 + i)) fuel : Nat) : Int)
  | 0, j, acc, hs, _ => ⟨hs, fun i _ => by simp [sampleLoop, natSum]⟩
  | fuel + 1, j, acc, hs, hj => by
    simp only [sampleLoop]
    have hY : r * subUnit + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int) = sampleY S r j :=
      rfl
    rw [hY]
    have hys := sampleY_bounds S r j (by omega)
    have hsw := sweep_psum rule w (x0 * subUnit) (crossings act (sampleY S r j)) acc
      (crossings_spec act _).2 hs
    have ih := sampleLoop_psum rule edges act S w x0 r hact fuel (j + 1) _ hsw.1 (by omega)
    refine ⟨ih.1, fun i hi => ?_⟩
    rw [ih.2 i hi, hsw.2 i hi,
      natSum_succ' (fun t => lineLen edges rule (sampleY S r (j + t)) (x0 + i)) fuel]
    have hline : natSum (fun k => if cellIn rule (crossings act (sampleY S r j)).toList
        (x0 * subUnit + 256 * (i : Int) + k) = true then 1 else 0) 256 =
        lineLen edges rule (sampleY S r (j + 0)) (x0 + i) := by
      unfold lineLen
      apply natSum_congr
      intro k _
      have e1 : x0 * subUnit + 256 * (i : Int) + k = (x0 + i) * subUnit + k := by
        unfold subUnit; omega
      rw [e1, cellIn_crossings rule edges act _ _ (hact _ hys.1 hys.2)]
      rfl
    have hrest : natSum (fun t => lineLen edges rule (sampleY S r (j + 1 + t)) (x0 + i)) fuel =
        natSum (fun k => lineLen edges rule (sampleY S r (j + (k + 1))) (x0 + i)) fuel :=
      natSum_congr fun k _ => by rw [show j + 1 + k = j + (k + 1) by omega]
    rw [hline, hrest]
    push_cast
    omega

/-- Reading `pushRow`: earlier bytes are kept, and byte `t` of the row is the byte of the
prefix sum through `i + t`. -/
theorem pushRow_rd (acc : Array Int) (S : Nat) : ∀ fuel i out,
    (∀ k, k < out.size → Buf.rd (pushRow acc S fuel i (psum acc i) out) k = Buf.rd out k) ∧
    ∀ t, t < fuel → Buf.rd (pushRow acc S fuel i (psum acc i) out) (out.size + t) =
      covByte S (psum acc (i + t + 1))
  | 0, i, out => ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | fuel + 1, i, out => by
    simp only [pushRow]
    have e : psum acc i + acc.getD i 0 = psum acc (i + 1) := rfl
    rw [e]
    have ih := pushRow_rd acc S fuel (i + 1) (out.push (covByte S (psum acc (i + 1))))
    have hs : (out.push (covByte S (psum acc (i + 1)))).size = out.size + 1 := ByteArray.size_push
    refine ⟨fun k hk => ?_, fun t ht => ?_⟩
    · rw [ih.1 k (by omega), Buf.rd_push]; simp [hk]
    · cases t with
      | zero =>
        rw [show out.size + 0 = out.size from rfl, ih.1 out.size (by omega), Buf.rd_push]; simp
      | succ t =>
        have := ih.2 t (by omega)
        rw [hs, show i + 1 + t + 1 = i + (t + 1) + 1 by omega] at this
        rw [show out.size + (t + 1) = out.size + 1 + t by omega, this]

/-- The sorted edges crossing a line are the edges crossing it, up to order. -/
theorem sortEdges_perm (edges : Array Edge) (ys : Int) :
    ((sortEdges edges).toList.filter fun e => crosses e ys).Perm
      (edges.toList.filter fun e => crosses e ys) := by
  have h := Array.mergeSort_perm (xs := edges) (le := fun a b => decide (a.y0 ≤ b.y0))
  rw [Array.perm_iff_toList_perm] at h
  exact h.filter _

/-- **One row of the filler.** Under the invariant, `rowStep` appends `w` bytes, the byte of
pixel `(x0 + i, r)` being `covByte S (area …)`, and keeps the invariant for row `r + 1`. -/
theorem rowStep_spec (rule : FillRule) (edges : Array Edge) (cfg : Config) (w : Nat)
    (x0 r : Int) (st : RState) (h : Inv (sortEdges edges) r st) :
    Inv (sortEdges edges) (r + 1) (rowStep rule (sortEdges edges) cfg.samples w (x0 * subUnit) r st) ∧
    (rowStep rule (sortEdges edges) cfg.samples w (x0 * subUnit) r st).out.size = st.out.size + w ∧
    (∀ k, k < st.out.size →
      Buf.rd (rowStep rule (sortEdges edges) cfg.samples w (x0 * subUnit) r st).out k =
        Buf.rd st.out k) ∧
    ∀ i, i < w → Buf.rd (rowStep rule (sortEdges edges) cfg.samples w (x0 * subUnit) r st).out
      (st.out.size + i) = covByte cfg.samples (area edges rule cfg (x0 + i) r) := by
  have hrow := activate_row (sortEdges edges) (sortEdges_sorted edges) r st h
  simp only at hrow
  obtain ⟨hcross, hidx, hact⟩ := hrow
  simp only [rowStep]
  generalize hev : activate (sortEdges edges) (r * subUnit + subUnit) (sortEdges edges).size
    st.idx st.active = ev at hcross hidx hact
  have hperm : ∀ ys, r * 256 ≤ ys → ys < r * 256 + 256 →
      ((ev.2.filter fun e => decide (r * subUnit < e.y1)).toList.filter fun e => crosses e ys).Perm
        (edges.toList.filter fun e => crosses e ys) := by
    intro ys h1 h2
    rw [hcross ys h1 h2]; exact sortEdges_perm edges ys
  have hsl := sampleLoop_psum rule edges (ev.2.filter fun e => decide (r * subUnit < e.y1))
    cfg.samples w x0 r hperm cfg.samples 0 (Array.replicate (w + 2) 0) (by simp) (by omega)
  generalize sampleLoop rule cfg.samples w (x0 * subUnit) (r * subUnit)
    (ev.2.filter fun e => decide (r * subUnit < e.y1)) cfg.samples 0
    (Array.replicate (w + 2) 0) = acc at hsl
  have hp := pushRow_rd acc cfg.samples w 0 st.out
  have h0 : psum acc 0 = 0 := rfl
  rw [h0] at hp
  refine ⟨⟨hidx, r * 256, by omega, hact⟩, pushRow_size _ _ _ _ _ _, hp.1, fun i hi => ?_⟩
  rw [hp.2 i hi, Nat.zero_add, hsl.2 i hi, psum_replicate, Int.zero_add]
  unfold area
  rw [natSum_congr (g := fun j => lineLen edges rule (sampleY cfg.samples r j) (x0 + i))
    (fun t _ => by rw [Nat.zero_add])]

/-- **The rows of the filler.** From a state satisfying the invariant at row `r`, `rowLoop`
keeps the bytes already written and writes, at row `j < fuel` and column `i < w`, the byte
`covByte S (area …)` of pixel `(x0 + i, r + j)`. -/
theorem rowLoop_rd (rule : FillRule) (edges : Array Edge) (cfg : Config) (w : Nat) (x0 : Int) :
    ∀ fuel r st, Inv (sortEdges edges) r st →
      (∀ k, k < st.out.size →
        Buf.rd (rowLoop rule (sortEdges edges) cfg.samples w (x0 * subUnit) fuel r st).out k =
          Buf.rd st.out k) ∧
      ∀ j i, j < fuel → i < w →
        Buf.rd (rowLoop rule (sortEdges edges) cfg.samples w (x0 * subUnit) fuel r st).out
          (st.out.size + j * w + i) = covByte cfg.samples (area edges rule cfg (x0 + i) (r + j))
  | 0, _, _, _ => ⟨fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | fuel + 1, r, st, h => by
    simp only [rowLoop]
    have hs := rowStep_spec rule edges cfg w x0 r st h
    have ih := rowLoop_rd rule edges cfg w x0 fuel (r + 1) _ hs.1
    refine ⟨fun k hk => ?_, fun j i hj hi => ?_⟩
    · rw [ih.1 k (by omega), hs.2.2.1 k hk]
    · cases j with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, ih.1 _ (by omega), hs.2.2.2 i hi]
        simp
      | succ j =>
        have := ih.2 j i (by omega) hi
        rw [hs.2.1, show r + 1 + (j : Int) = r + ((j + 1 : Nat) : Int) by omega] at this
        rw [show st.out.size + (j + 1) * w + i = st.out.size + w + j * w + i by
          rw [Nat.succ_mul]; omega, this]

/-! ## 6. The bounding box -/

/-- The crossing of an edge with a line it crosses lies between the edge's endpoints. -/
theorem xAt_bounds (e : Edge) (ys : Int) (h1 : e.y0 ≤ ys) (h2 : ys < e.y1) :
    min e.x0 e.x1 ≤ e.xAt ys ∧ e.xAt ys ≤ max e.x0 e.x1 := by
  unfold Edge.xAt
  have hD : 0 < e.y1 - e.y0 := by omega
  have ht0 : 0 ≤ ys - e.y0 := by omega
  have htD : ys - e.y0 ≤ e.y1 - e.y0 := by omega
  generalize e.y1 - e.y0 = D at hD htD
  generalize ys - e.y0 = t at ht0 htD
  by_cases hdx : 0 ≤ e.x1 - e.x0
  · have hq0 : 0 ≤ t * (e.x1 - e.x0) / D := Int.ediv_nonneg (Int.mul_nonneg ht0 hdx) (by omega)
    have hm : t * (e.x1 - e.x0) ≤ D * (e.x1 - e.x0) := Int.mul_le_mul_of_nonneg_right htD hdx
    have hq1 : t * (e.x1 - e.x0) / D ≤ e.x1 - e.x0 := by
      apply Int.ediv_le_of_le_mul hD
      rw [Int.mul_comm (e.x1 - e.x0) D]; exact hm
    omega
  · have hm : D * (e.x1 - e.x0) ≤ t * (e.x1 - e.x0) :=
      Int.mul_le_mul_of_nonpos_right htD (by omega)
    have hq0 : e.x1 - e.x0 ≤ t * (e.x1 - e.x0) / D := by
      rw [Int.le_ediv_iff_mul_le hD, Int.mul_comm]; exact hm
    have hq1 : t * (e.x1 - e.x0) / D ≤ 0 :=
      Int.ediv_nonpos_of_nonpos_of_neg (Int.mul_nonpos_of_nonneg_of_nonpos ht0 (by omega)) hD
    omega

/-- Left of every crossing a cell is outside (its winding number is 0). -/
theorem insideAt_of_left (rule : FillRule) (es : Array Edge) (ys u : Int)
    (h : ∀ e ∈ es.toList, crosses e ys = true → u < e.xAt ys) :
    insideAt rule es ys u = false := by
  have hw : winding es ys u = 0 := by
    unfold winding
    revert h
    induction es.toList with
    | nil => intro _; rfl
    | cons e l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
      have : windAt e ys u = 0 := by
        unfold windAt
        cases hc : crosses e ys
        · simp
        · have := h e List.mem_cons_self hc
          simp; omega
      rw [this]; rfl
  unfold insideAt; rw [hw, inside_zero]; rfl

/-- Right of every crossing a cell is outside (no crossing to its right). -/
theorem insideAt_of_right (rule : FillRule) (es : Array Edge) (ys u : Int)
    (h : ∀ e ∈ es.toList, crosses e ys = true → e.xAt ys ≤ u) :
    insideAt rule es ys u = false := by
  have hr : hasRight es ys u = false := by
    unfold hasRight
    rw [List.any_eq_false]
    intro e he
    cases hc : crosses e ys
    · simp
    · have := h e he hc; simp; omega
  unfold insideAt; rw [hr, Bool.and_false]

/-- The edges lie in the box `(minx, miny, maxx, maxy)`. -/
def Within (bb : Int × Int × Int × Int) (e : Edge) : Prop :=
  bb.1 ≤ e.x0 ∧ bb.1 ≤ e.x1 ∧ bb.2.1 ≤ e.y0 ∧ e.x0 ≤ bb.2.2.1 ∧ e.x1 ≤ bb.2.2.1 ∧
    e.y1 ≤ bb.2.2.2

/-- `edgeBBox.go` only widens the box and contains the edges it visits. -/
theorem edgeBBox_go (es : Array Edge) : ∀ fuel i a b c d, es.size ≤ i + fuel →
    (edgeBBox.go es fuel i a b c d).1 ≤ a ∧ (edgeBBox.go es fuel i a b c d).2.1 ≤ b ∧
    c ≤ (edgeBBox.go es fuel i a b c d).2.2.1 ∧ d ≤ (edgeBBox.go es fuel i a b c d).2.2.2 ∧
    ∀ k (hk : k < es.size), i ≤ k → Within (edgeBBox.go es fuel i a b c d) es[k]
  | 0, i, a, b, c, d, h => by
    simp only [edgeBBox.go]
    exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _, fun k hk hk' => by omega⟩
  | fuel + 1, i, a, b, c, d, h => by
    simp only [edgeBBox.go]
    split
    · rename_i hi
      have ih := edgeBBox_go es fuel (i + 1) (min a (min es[i].x0 es[i].x1)) (min b es[i].y0)
        (max c (max es[i].x0 es[i].x1)) (max d es[i].y1) (by omega)
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      refine ⟨by omega, by omega, by omega, by omega, fun k hk hk' => ?_⟩
      rcases Nat.lt_or_eq_of_le hk' with hlt | heq
      · exact i5 k hk hlt
      · subst heq
        unfold Within
        omega
    · rename_i hi
      exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
        fun k hk hk' => by omega⟩

/-- The bounding box contains every edge. -/
theorem edgeBBox_within (edges : Array Edge) :
    ∀ e ∈ edges.toList, Within (edgeBBox (sortEdges edges)) e := by
  intro e he
  have hm : e ∈ sortEdges edges := by
    unfold sortEdges; rw [Array.mem_mergeSort]; exact Array.mem_toList_iff.mp he
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hm
  exact (edgeBBox_go _ _ 0 _ _ _ _ (by omega)).2.2.2.2 k hk (Nat.zero_le _)

/-- **Outside the bounding box no cell is inside.** -/
theorem insideAt_outside (rule : FillRule) (edges : Array Edge) (bb : Int × Int × Int × Int)
    (hb : ∀ e ∈ edges.toList, Within bb e) (x y : Int)
    (hout : x < floorSub bb.1 ∨ ceilSub bb.2.2.1 ≤ x ∨ y < floorSub bb.2.1 ∨
      ceilSub bb.2.2.2 ≤ y)
    (ys u : Int) (hys : y * 256 ≤ ys ∧ ys < y * 256 + 256) (hu : x * 256 ≤ u ∧ u < x * 256 + 256) :
    insideAt rule edges ys u = false := by
  unfold floorSub ceilSub subUnit at hout
  rcases hout with h | h | h | h
  · apply insideAt_of_left
    intro e he hc
    simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := xAt_bounds e ys hc.1 hc.2
    have := hb e he
    unfold Within at this
    omega
  · apply insideAt_of_right
    intro e he hc
    simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := xAt_bounds e ys hc.1 hc.2
    have := hb e he
    unfold Within at this
    omega
  · apply insideAt_of_left
    intro e he hc
    simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hb e he
    unfold Within at this
    omega
  · apply insideAt_of_left
    intro e he hc
    simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hb e he
    unfold Within at this
    omega

/-- With no inside cell on any sample line of a pixel, its area is 0. -/
theorem area_eq_zero (rule : FillRule) (edges : Array Edge) (cfg : Config) (x y : Int)
    (h : ∀ j, j < cfg.samples → ∀ k : Nat, k < 256 →
      insideAt rule edges (sampleY cfg.samples y j) (x * subUnit + k) = false) :
    area edges rule cfg x y = 0 := by
  unfold area
  rw [natSum_congr (g := fun _ => 0) (fun j hj => ?_), natSum_const, Nat.mul_zero]
  unfold lineLen
  rw [natSum_congr (g := fun _ => 0) (fun k hk => by simp [h j hj k hk]), natSum_const]

end FillProof

open FillProof

/-- **The filler equals the coverage specification (R-7).** For every polygon, fill rule,
clip, configuration and device pixel `(x, y)`, the coverage the scanline filler writes is
`Coverage.spec`: inside the mask the rounded mean exact inside length, and 0 outside it, where
the specification is 0 too (outside the clip by definition, outside the edges' bounding box
because no cell is inside there). -/
theorem fill_eq_spec (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config)
    (x y : Int) : (fill edges rule clip cfg).get x y = spec edges rule clip cfg x y := by
  have hbb := edgeBBox_within edges
  have hrd := rowLoop_rd rule edges cfg (maskRect (sortEdges edges) clip).2.2.1
    (maskRect (sortEdges edges) clip).1 (maskRect (sortEdges edges) clip).2.2.2
    (maskRect (sortEdges edges) clip).2.1 {} (inv_init _ _)
  have hx0 : (maskRect (sortEdges edges) clip).1 =
      max clip.x0 (floorSub (edgeBBox (sortEdges edges)).1) := rfl
  have hy0 : (maskRect (sortEdges edges) clip).2.1 =
      max clip.y0 (floorSub (edgeBBox (sortEdges edges)).2.1) := rfl
  have hw : (maskRect (sortEdges edges) clip).2.2.1 =
      (min clip.x1 (ceilSub (edgeBBox (sortEdges edges)).2.2.1) -
        max clip.x0 (floorSub (edgeBBox (sortEdges edges)).1)).toNat := rfl
  have hh : (maskRect (sortEdges edges) clip).2.2.2 =
      (min clip.y1 (ceilSub (edgeBBox (sortEdges edges)).2.2.2) -
        max clip.y0 (floorSub (edgeBBox (sortEdges edges)).2.1)).toNat := rfl
  unfold fill fillCounted Mask.get Mask.bounds
  simp only [GRect.contains]
  generalize rowLoop rule (sortEdges edges) cfg.samples (maskRect (sortEdges edges) clip).2.2.1
    ((maskRect (sortEdges edges) clip).1 * subUnit) (maskRect (sortEdges edges) clip).2.2.2
    (maskRect (sortEdges edges) clip).2.1 {} = st at hrd ⊢
  have hsz : ({} : RState).out.size = 0 := rfl
  rw [hsz] at hrd
  by_cases hin : (maskRect (sortEdges edges) clip).1 ≤ x ∧ x < (maskRect (sortEdges edges) clip).1 + ((maskRect (sortEdges edges) clip).2.2.1 : Int) ∧ (maskRect (sortEdges edges) clip).2.1 ≤ y ∧ y < (maskRect (sortEdges edges) clip).2.1 + ((maskRect (sortEdges edges) clip).2.2.2 : Int)
  · rw [Buf.ite_pos hin]
    have := hrd.2 (y - (maskRect (sortEdges edges) clip).2.1).toNat (x - (maskRect (sortEdges edges) clip).1).toNat (by omega) (by omega)
    rw [Nat.zero_add] at this
    rw [this]
    have e1 : (maskRect (sortEdges edges) clip).1 + ((x - (maskRect (sortEdges edges) clip).1).toNat : Int) = x := by omega
    have e2 : (maskRect (sortEdges edges) clip).2.1 + ((y - (maskRect (sortEdges edges) clip).2.1).toNat : Int) = y := by omega
    rw [e1, e2]
    have hc : clip.contains ⟨x, y⟩ := by simp only [GRect.contains]; omega
    unfold spec; rw [Buf.ite_pos hc]
  · rw [Buf.ite_neg hin]
    unfold spec
    by_cases hc : clip.contains ⟨x, y⟩
    · rw [Buf.ite_pos hc]
      simp only [GRect.contains] at hc
      have hout : x < floorSub (edgeBBox (sortEdges edges)).1 ∨ ceilSub (edgeBBox (sortEdges edges)).2.2.1 ≤ x ∨ y < floorSub (edgeBBox (sortEdges edges)).2.1 ∨
          ceilSub (edgeBBox (sortEdges edges)).2.2.2 ≤ y := by omega
      rw [area_eq_zero rule edges cfg x y (fun j hj k hk =>
        insideAt_outside rule edges (edgeBBox (sortEdges edges)) hbb x y hout _ _
          (by have := sampleY_bounds cfg.samples y j hj; omega)
          (by unfold subUnit; omega))]
      exact (covByte_zero _ cfg.one_le_samples).symm
    · rw [Buf.ite_neg hc]


end Raster

end LeanGtk
