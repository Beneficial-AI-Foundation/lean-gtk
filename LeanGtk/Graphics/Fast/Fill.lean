import LeanGtk.Graphics.Fast.DenseRow

/-! # Sparse coverage changes and runs (Plan.md §4.3 R-7, §8.4 P-1)

Store only nonzero span endpoint differences. Once all sample lines of
a row have contributed, sort the changes and emit the constant coverage
between successive positions. Ties emit no bytes. The mask consumer
expands each run directly into the output without a dense row accumulator.
Masks of at most `denseWidth` columns use the dense rows of `Fast/DenseRow.lean`
instead, where the sort would cost more than the row itself.
-/

namespace LeanGtk.Raster.Sparse
open FillProof

/-- Each entry identifies a pixel column and a signed coverage change. -/
abbrev Changes := List (Nat × Int)

/-- Sparse prefix sum over columns strictly below k, independent of order. -/
def total (xs : Changes) (k : Nat) : Int :=
  (xs.map fun x => if x.1 < k then x.2 else 0).sum

/-- A sparse row represents every observable prefix of the dense accumulator. -/
def Matches (w : Nat) (xs : Changes) (acc : Array Int) : Prop :=
  acc.size = w+2 ∧ ∀ k, k ≤ w → total xs k = psum acc k

/-- A sparse row requires no width-dependent zero initialization. -/
theorem matches_empty (w : Nat) : Matches w [] (Array.replicate (w+2) 0) := by
  simp [Matches, total, psum_replicate]

@[inline] private def bump (xs : Changes) (i : Nat) (d : Int) : Changes :=
  if d = 0 then xs else (i,d) :: xs

/-- Add at most four changes for an arbitrary clipped subpixel interval. -/
def addSpan (xs : Changes) (w : Nat) (xa xb : Int) : Changes :=
  let lim := (w : Int) * subUnit
  let a := max 0 (min lim xa)
  let b := max 0 (min lim xb)
  if a < b then
    let ia := (a / subUnit).toNat
    let ib := (b / subUnit).toNat
    if ia = ib then
      bump (bump xs ia (b-a)) (ia+1) (-(b-a))
    else
      let fa := a % subUnit
      let fb := b % subUnit
      bump (bump (bump (bump xs ia (subUnit-fa)) (ia+1) fa) ib (fb-subUnit)) (ib+1) (-fb)
  else xs

private theorem bump_length (xs : Changes) (i : Nat) (d : Int) :
    (bump xs i d).length ≤ xs.length + 1 := by
  unfold bump
  split <;> simp

/-- The space added for a span is independent of its length. -/
theorem addSpan_length (xs : Changes) (w : Nat) (a b : Int) :
    (addSpan xs w a b).length ≤ xs.length + 4 := by
  unfold addSpan
  dsimp only
  split
  · split
    · apply Nat.le_trans (bump_length ..)
      apply Nat.le_trans (Nat.succ_le_succ (bump_length ..))
      omega
    · apply Nat.le_trans (bump_length ..)
      apply Nat.succ_le_succ
      apply Nat.le_trans (bump_length ..)
      apply Nat.succ_le_succ
      apply Nat.le_trans (bump_length ..)
      exact Nat.succ_le_succ (bump_length ..)
  · omega

private theorem matches_bump {w : Nat} {xs : Changes} {acc : Array Int}
    (i : Nat) (d : Int) (f : Int → Int) (hf : ∀ v, f v = v+d)
    (h : Matches w xs acc) (hi : i < w+2) :
    Matches w (bump xs i d) (acc.modify i f) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [psum_modify _ _ _ d hf (by rw [h.1]; exact hi), ← h.2 k hk]
  by_cases hd : d = 0
  · simp [bump, hd]
  · simp [bump, hd, total, Int.add_comm]

/-- Endpoint updates agree with Raster.addSpan including a shared endpoint,
empty spans, reversed bounds and changes at the right sentinel. -/
theorem matches_addSpan {w : Nat} {xs : Changes} {acc : Array Int}
    (h : Matches w xs acc) (xa xb : Int) :
    Matches w (addSpan xs w xa xb) (Raster.addSpan acc w xa xb) := by
  unfold addSpan Raster.addSpan subUnit
  dsimp only
  generalize ha : max 0 (min ((w : Int)*256) xa) = a
  generalize hb : max 0 (min ((w : Int)*256) xb) = b
  split
  · split
    · apply matches_bump _ _ _ (by intro v; omega) _ (by omega)
      exact matches_bump _ _ _ (fun _ => rfl) h (by omega)
    · apply matches_bump _ _ _ (by intro v; omega) _ (by omega)
      apply matches_bump _ _ _ (fun _ => rfl) _ (by omega)
      apply matches_bump _ _ _ (fun _ => rfl) _ (by omega)
      exact matches_bump _ _ _ (fun _ => rfl) h (by omega)
  · exact h

private def order (a b : Nat × Int) := decide (a.1 ≤ b.1)

private def emitGap {β : Type} (emit : β → Nat → UInt8 → β)
    (S i j : Nat) (cum : Int) (out : β) : β :=
  if i < j then emit out (j-i) (covByte S cum) else out

@[specialize] private def scan {β : Type} (emit : β → Nat → UInt8 → β) (S w : Nat) :
    Changes → Nat → Int → β → β
  | [], i, cum, out => emitGap emit S i w cum out
  | (pos,d) :: rest, i, cum, out =>
    let j := max i (min pos w)
    scan emit S w rest j (cum+d) (emitGap emit S i j cum out)

/-- Stream nonempty runs in column order. The consumer receives the
previous result, run length and coverage byte. Equal-position changes
are combined before the next emission. -/
@[inline] def foldRuns {β : Type} (xs : Changes) (S w : Nat) (init : β)
    (emit : β → Nat → UInt8 → β) : β :=
  scan emit S w (xs.mergeSort order) 0 0 init

private def repeatByte (out : ByteArray) (n : Nat) (v : UInt8) : ByteArray :=
  match n with
  | 0 => out
  | m+1 => repeatByte (out.push v) m v

private def covered : ByteArray := Dense.constant Dense.blockSize 255

/-- Shortest run that is copied from a constant block instead of pushed. -/
private def copyMin : Nat := 16

/-- Long uncovered and fully covered runs are copied, all others pushed. -/
private def putRun (out : ByteArray) (n : Nat) (v : UInt8) : ByteArray :=
  if n < copyMin then repeatByte out n v
  else if v == 0 then Dense.appendBlock Dense.clear n out
  else if v == 255 then Dense.appendBlock covered n out
  else repeatByte out n v

private theorem repeatByte_spec (out : ByteArray) (n : Nat) (v : UInt8) :
    (repeatByte out n v).size = out.size+n ∧ ∀ j, Buf.rd (repeatByte out n v) j =
      if j < out.size then Buf.rd out j else if j < out.size+n then v else 0 := by
  induction n generalizing out with
  | zero =>
    refine ⟨rfl,fun j => ?_⟩
    split
    · rfl
    · rename_i h
      rw [Buf.ite_neg (by omega), repeatByte, Buf.rd, dite_eq_right h]
  | succ n ih =>
    obtain ⟨s,r⟩ := ih (out.push v)
    rw [repeatByte]
    refine ⟨by rw [s, ByteArray.size_push]; omega, fun j => ?_⟩
    rw [r, ByteArray.size_push, Buf.rd_push]
    by_cases a : j < out.size
    · rw [Buf.ite_pos (by omega), Buf.ite_pos a, Buf.ite_pos a]
    · by_cases b : j = out.size
      · rw [Buf.ite_pos (by omega), Buf.ite_neg a, Buf.ite_pos b, Buf.ite_neg a,
          Buf.ite_pos (by omega)]
      · rw [Buf.ite_neg (by omega), Buf.ite_neg a]
        by_cases c : j < out.size+(n+1)
        · rw [Buf.ite_pos (by omega), Buf.ite_pos c]
        · rw [Buf.ite_neg (by omega), Buf.ite_neg c]

private theorem block_eq (out : ByteArray) (n : Nat) (v : UInt8) :
    Dense.appendBlock (Dense.constant Dense.blockSize v) n out = repeatByte out n v := by
  obtain ⟨size,read⟩ := Dense.constant_spec Dense.blockSize v
  obtain ⟨s,r⟩ := Dense.appendBlock_spec (Dense.constant Dense.blockSize v) v n out
    (by rw [size]; decide) (by rw [size]; exact read)
  obtain ⟨t,q⟩ := repeatByte_spec out n v
  exact Buf.ext_rd (s.trans t.symm) fun j _ => (r j).trans (q j).symm

private theorem putRun_eq : putRun = repeatByte := by
  funext out n v
  unfold putRun
  split
  · rfl
  split
  · rename_i z; rw [eq_of_beq z]; exact block_eq ..
  split
  · rename_i z; rw [eq_of_beq z]; exact block_eq ..
  · rfl

/-- Expand each constant run directly into the destination scanline. -/
def pushRow (xs : Changes) (S w : Nat) (out : ByteArray) : ByteArray :=
  foldRuns xs S w out repeatByte

/-- `pushRow` with long runs copied from constant blocks. -/
def copyRow (xs : Changes) (S w : Nat) (out : ByteArray) : ByteArray :=
  foldRuns xs S w out putRun

/-- Copied runs equal pushed runs. -/
theorem copyRow_eq : copyRow = pushRow := by
  funext xs S w out
  rw [copyRow, putRun_eq, pushRow]

private theorem gap (acc : Array Int) (S w n i : Nat) (c : Int) (out : ByteArray)
    (hi : i+n ≤ w) (same : ∀ k, i < k → k ≤ i+n → psum acc k = c) :
    Raster.pushRow acc S (w-i) i (psum acc i) out =
      Raster.pushRow acc S (w-(i+n)) (i+n) (psum acc (i+n))
        (repeatByte out n (covByte S c)) := by
  induction n generalizing i out with
  | zero => rfl
  | succ n ih =>
    rw [show w-i = (w-(i+1))+1 by omega, Raster.pushRow, repeatByte,
      show psum acc i + acc.getD i 0 = psum acc (i+1) by rfl,
      show covByte S (psum acc (i+1)) = covByte S c by rw [same _ (by omega) (by omega)],
      show i+(n+1) = i+1+n by omega]
    exact ih _ _ (by omega) fun k hk h => same k (by omega) (by omega)

private theorem push_gap (acc : Array Int) (S w i j : Nat) (c : Int) (out : ByteArray)
    (lo : i ≤ j) (hi : j ≤ w) (same : ∀ k, i < k → k ≤ j → psum acc k = c) :
    Raster.pushRow acc S (w-i) i (psum acc i) out =
      Raster.pushRow acc S (w-j) j (psum acc j) (emitGap repeatByte S i j c out) := by
  unfold emitGap
  split
  · have h := gap acc S w (j-i) i c out (by omega) (fun k l r => same k l (by omega))
    rwa [Nat.add_sub_of_le lo] at h
  · rw [show i = j by omega]

private theorem total_zero (xs : Changes) (k : Nat) (later : ∀ x ∈ xs, k ≤ x.1) :
    total xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := later x (by simp)
    have r := ih fun y hy => later y (List.mem_cons_of_mem _ hy)
    simp only [total, List.map_cons, List.sum_cons, Nat.not_lt.mpr h, ite_false, Int.zero_add]
    exact r

private theorem scan_eq (acc : Array Int) (S w : Nat) (xs : Changes)
    (sorted : xs.Pairwise (fun x y => x.1 ≤ y.1))
    (i : Nat) (c : Int) (out : ByteArray) (hi : i ≤ w)
    (inv : ∀ k, i < k → k ≤ w → psum acc k = c + total xs k) :
    scan repeatByte S w xs i c out = Raster.pushRow acc S (w-i) i (psum acc i) out := by
  induction xs generalizing i c out with
  | nil =>
    have h := push_gap acc S w i w c out hi (Nat.le_refl _) (by
      intro k hk hw; simpa [total] using inv k hk hw)
    rw [h, Nat.sub_self, Raster.pushRow, scan]
  | cons x xs ih =>
    obtain ⟨pos,d⟩ := x
    obtain ⟨later, sorted⟩ := List.pairwise_cons.mp sorted
    let j := max i (min pos w)
    have lo : i ≤ j := Nat.le_max_left ..
    have high : j ≤ w := by unfold j; omega
    rw [push_gap acc S w i j c out lo high (by
      intro k hk hw
      have kp : k ≤ pos := by unfold j at hw; omega
      rw [inv k hk (by omega), total_zero]
      · omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact kp
        · exact Nat.le_trans kp (later _ h))]
    rw [scan]
    apply ih sorted j (c+d) _ high
    intro k hk hw
    have kp : pos < k := by unfold j at hk; omega
    rw [inv k (by omega) hw]
    simp only [total, List.map_cons, List.sum_cons, kp, ite_true, Int.add_assoc]

/-- The emitted row and the entire preceding output match the dense prefix loop. -/
theorem pushRow_eq {w : Nat} {xs : Changes} {acc : Array Int} (h : Matches w xs acc)
    (S : Nat) (out : ByteArray) : pushRow xs S w out = Raster.pushRow acc S w 0 0 out := by
  have sorted := List.pairwise_mergeSort (le := order)
    (fun a b c ab bc => by simp [order] at *; omega)
    (fun a b => by simp [order]; omega) xs
  apply scan_eq acc S w (xs.mergeSort order) (sorted.imp fun eq => of_decide_eq_true eq)
    0 0 out (Nat.zero_le _)
  intro k _ hw
  rw [← h.2 k hw, Int.zero_add]
  exact perm_sum_int ((List.mergeSort_perm xs order).symm.map _)

private def step (rule : FillRule) (w : Nat) (bx : Int)
    (st : Int × Int × Changes) (c : Int × Int) : Int × Int × Changes :=
  let xs := if inside rule st.1 then addSpan st.2.2 w (st.2.1-bx) (c.1-bx) else st.2.2
  (st.1+c.2, c.1, xs)

private def sweep (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (xs : Changes) : Changes :=
  (cs.foldl (step rule w bx) (0,0,xs)).2.2

private theorem sweep_matches (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (xs : Changes) (acc : Array Int) (h : Matches w xs acc) :
    Matches w (sweep rule w bx cs xs) (Raster.sweep rule w bx cs acc) := by
  unfold sweep Raster.sweep
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List (Int × Int)) (wn prev : Int) (a : Changes) (b : Array Int),
      Matches w a b →
      Matches w (l.foldl (step rule w bx) (wn,prev,a)).2.2
        (l.foldl (sweepStep rule w bx) (wn,prev,b)).2.2 from this _ _ _ _ _ h
  intro l
  induction l with
  | nil => exact fun _ _ _ _ hs => hs
  | cons x l ih =>
    intro wn prev a b hs
    simp only [List.foldl_cons, step, sweepStep]
    apply ih
    split
    · exact matches_addSpan hs _ _
    · exact hs

/-- Use the crossings of the active edges and the original winding rule at every sample height. -/
def sampleLoop (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge) :
    Nat → Nat → Changes → Changes
  | 0, _, xs => xs
  | fuel+1, j, xs =>
    let ys := top + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int)
    sampleLoop rule S w bx top act fuel (j+1) (sweep rule w bx (SmallSort.crossings act ys) xs)

/-- Dense and sparse accumulation agree after any number of sample lines. -/
theorem sampleLoop_matches (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge)
    (fuel j : Nat) (xs : Changes) (acc : Array Int) (h : Matches w xs acc) :
    Matches w (sampleLoop rule S w bx top act fuel j xs)
      (Raster.sampleLoop rule S w bx top act fuel j acc) := by
  induction fuel generalizing j xs acc with
  | zero => exact h
  | succ fuel ih =>
    rw [sampleLoop, Raster.sampleLoop, SmallSort.crossings_eq]
    exact ih _ _ _ (sweep_matches _ _ _ _ _ _ h)

/-- One sparse scanline with the reference edge lifecycle and reference step counter.
Endpoint sorting costs are outside that reference model. -/
def rowStep (rule : FillRule) (es : Array Edge) (S w : Nat) (bx r : Int)
    (st : RState) : RState :=
  let top := r * subUnit
  let ev := activate es (top + subUnit) es.size st.idx st.active
  let act := ev.2.filter (fun e => top < e.y1)
  let changes := sampleLoop rule S w bx top act S 0 []
  {idx := ev.1, active := act, out := copyRow changes S w st.out,
   steps := st.steps + (S * act.size + w + 1)}

/-- Equality covers all fields, including activation state and previous bytes. -/
theorem rowStep_eq : rowStep = Raster.rowStep := by
  funext rule es S w bx r st
  simp only [rowStep, Raster.rowStep, copyRow_eq,
    pushRow_eq (sampleLoop_matches rule S w bx _ _ S 0 _ _ (matches_empty w))]

private def rows (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    Nat → Int → RState → RState
  | 0, _, st => st
  | fuel+1, r, st => rows rule es S w bx fuel (r+1) (rowStep rule es S w bx r st)

private theorem rows_eq : rows = Raster.rowLoop := by
  funext rule es S w bx fuel r st
  induction fuel generalizing r st with
  | zero => rfl
  | succ fuel ih => rw [rows, rowStep_eq, ih, Raster.rowLoop]

/-- Widest mask that uses a dense accumulator, in pixels. Chosen by measurement
(`docs/perf/experiments/fill-19.16.md`): up to here no measured shape is faster with sparse rows. The result does not depend on it. -/
def denseWidth : Nat := 192

/-- The coverage bytes of `h` sparse rows, appended to a buffer with room for all of them. -/
def sparseCoverage (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat)
    (y0 : Int) : ByteArray :=
  (rows rule es S w bx h y0 {out := ByteArray.emptyWithCapacity (w*h)}).out

/-- Sparse rows give the bytes of the reference, for every width. -/
theorem sparseCoverage_eq (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat)
    (y0 : Int) : sparseCoverage rule es S w bx h y0 = (rowLoop rule es S w bx h y0 {}).out := by
  rw [sparseCoverage, rows_eq]
  rfl

/-- The coverage bytes of `h` rows. Narrow masks use dense rows, wide ones sparse rows. -/
def coverage (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat) (y0 : Int) :
    ByteArray :=
  if w ≤ denseWidth then Dense.coverage rule es S w bx h y0 else sparseCoverage rule es S w bx h y0

/-- Both kinds of row give the bytes of the reference. -/
theorem coverage_eq (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat)
    (y0 : Int) : coverage rule es S w bx h y0 = (rowLoop rule es S w bx h y0 {}).out := by
  unfold coverage
  split
  · exact Dense.coverage_eq ..
  · exact sparseCoverage_eq ..

/-- The coverage mask of a polygon, by dense or sparse rows depending on its width. -/
def fill (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config := {}) : Mask :=
  let es := SmallSort.sortEdges edges
  let rc := maskRect es clip
  ⟨rc.1, rc.2.1, rc.2.2.1, rc.2.2.2,
    coverage rule es cfg.samples rc.2.2.1 (rc.1 * subUnit) rc.2.2.2 rc.2.1, by
    rw [coverage_eq]
    exact rowLoop_out_size ..⟩

/-- The complete sparse mask equals the reference mask for all input geometry. -/
theorem fill_eq : @fill = @Raster.fill := by
  funext edges rule clip
  apply funext; intro cfg
  simp only [fill, Raster.fill, Raster.fillCounted, coverage_eq, SmallSort.sortEdges_eq]

end LeanGtk.Raster.Sparse
