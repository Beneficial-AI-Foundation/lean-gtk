import LeanGtk.Graphics.Fast.SmallSort

/-! # Dense coverage rows with one reused accumulator (Plan.md §4.3 R-7, §8.4 P-1)

A glyph is a few pixels wide. A row of `w + 2` counters is then shorter than
the list of its coverage changes, and it needs no sort. One accumulator serves
all rows of a mask: the loop that reads a counter also resets it, so no row
allocates or clears one. Every definition equals its reference in
`Graphics/Fill.lean` for all inputs.
-/

namespace LeanGtk.Raster.Dense

/-- Add `d` to entry `i`. Nothing changes past the end. -/
@[inline] def bump (acc : Array Int) (i : Nat) (d : Int) : Array Int :=
  if h : i < acc.size then acc.set i (acc[i]+d) h else acc

/-- `bump` is `Array.modify`. -/
theorem bump_eq (acc : Array Int) (i : Nat) (d : Int) (f : Int → Int) (hf : ∀ v, f v = v+d) :
    bump acc i d = acc.modify i f := by
  unfold bump
  split
  · rename_i h
    apply Array.ext (by simp)
    intro j hj hk
    simp only [Array.getElem_set, Array.getElem_modify]
    split
    · rename_i e; subst e; exact (hf _).symm
    · rfl
  · rename_i h
    apply Array.ext (by simp)
    intro j hj hk
    rw [Array.getElem_modify, Buf.ite_neg (by omega)]

private theorem bump_neg (acc : Array Int) (i : Nat) (d : Int) :
    bump acc i (-d) = acc.modify i (· - d) := bump_eq _ _ _ _ fun _ => Int.sub_eq_add_neg

/-- `Raster.addSpan` with direct stores. -/
def addSpan (acc : Array Int) (w : Nat) (xa xb : Int) : Array Int :=
  let lim : Int := (w : Int) * subUnit
  let a := max 0 (min lim xa)
  let b := max 0 (min lim xb)
  if a < b then
    let ia := (a / subUnit).toNat
    let ib := (b / subUnit).toNat
    if ia = ib then
      let d := b - a
      bump (bump acc ia d) (ia+1) (-d)
    else
      let fa := a % subUnit
      let fb := b % subUnit
      bump (bump (bump (bump acc ia (subUnit-fa)) (ia+1) fa) ib (fb-subUnit)) (ib+1) (-fb)
  else acc

/-- Direct stores change the accumulator as the reference does. -/
theorem addSpan_eq : addSpan = Raster.addSpan := by
  funext acc w xa xb
  unfold addSpan Raster.addSpan
  dsimp only
  split
  · split
    · rw [bump_neg, bump_eq _ _ _ _ fun _ => rfl]
    · rw [bump_neg, bump_eq _ _ _ _ fun _ => rfl, bump_eq _ _ _ _ fun _ => rfl,
        bump_eq _ _ _ _ fun _ => rfl]
  · rfl

/-- `Raster.sweep` from crossing `i`, without a state tuple per crossing. -/
def sweepFrom (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (i : Nat) (wn prev : Int) (acc : Array Int) : Array Int :=
  if h : i < cs.size then
    let x := cs[i].1
    let next := wn + cs[i].2
    if inside rule wn then sweepFrom rule w bx cs (i+1) next x (addSpan acc w (prev-bx) (x-bx))
    else sweepFrom rule w bx cs (i+1) next x acc
  else acc
termination_by cs.size - i

/-- The loop is the reference fold over the crossings that are left. -/
theorem sweepFrom_eq (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (i : Nat) (wn prev : Int) (acc : Array Int) :
    sweepFrom rule w bx cs i wn prev acc =
      ((cs.toList.drop i).foldl (sweepStep rule w bx) (wn,prev,acc)).2.2 := by
  rw [sweepFrom]
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons (by simpa using h), List.foldl_cons]
    dsimp only
    split
    · rename_i hi
      rw [sweepFrom_eq, addSpan_eq]
      simp only [sweepStep, hi, ite_true, Array.getElem_toList]
    · rename_i hi
      rw [sweepFrom_eq]
      simp only [sweepStep, hi, Array.getElem_toList]
      rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    rfl
termination_by cs.size - i

/-- Accumulate the sample lines `j, j+1, …` of one pixel row. -/
def sampleLoop (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge) :
    (fuel j : Nat) → Array Int → Array Int
  | 0, _, acc => acc
  | fuel+1, j, acc =>
    let ys := top + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int)
    sampleLoop rule S w bx top act fuel (j+1)
      (sweepFrom rule w bx (SmallSort.crossings act ys) 0 0 0 acc)

/-- The sample lines add up as in the reference. -/
theorem sampleLoop_eq : sampleLoop = Raster.sampleLoop := by
  funext rule S w bx top act fuel j acc
  induction fuel generalizing j acc with
  | zero => rfl
  | succ fuel ih =>
    rw [sampleLoop, Raster.sampleLoop, ih, SmallSort.crossings_eq, sweepFrom_eq, Raster.sweep,
      List.drop_zero, Array.foldl_toList]

/-! ## Reading a row and resetting it -/

/-- Append the bytes of columns `i …` and reset their counters. The byte `v` belongs to the
running sum `cum`, so a column without a change costs no division. -/
def drain (S : Nat) : (fuel i : Nat) → Int → UInt8 → Array Int → ByteArray →
    ByteArray × Array Int
  | 0, _, _, _, acc, out => (out,acc)
  | fuel+1, i, cum, v, acc, out =>
    if h : i < acc.size then
      let d := acc[i]
      if d = 0 then drain S fuel (i+1) cum v acc (out.push v)
      else
        let c := cum+d
        let v := covByte S c
        drain S fuel (i+1) c v (acc.set i 0 h) (out.push v)
    else drain S fuel (i+1) cum v acc (out.push v)

private theorem pushRow_congr (a b : Array Int) (S fuel i : Nat) (cum : Int) (out : ByteArray)
    (h : ∀ j, i ≤ j → a.getD j 0 = b.getD j 0) :
    Raster.pushRow a S fuel i cum out = Raster.pushRow b S fuel i cum out := by
  induction fuel generalizing i cum out with
  | zero => rfl
  | succ fuel ih =>
    rw [Raster.pushRow, Raster.pushRow, h i (Nat.le_refl _)]
    exact ih _ _ _ fun j hj => h j (by omega)

private theorem getD_set (acc : Array Int) (i j : Nat) (h : i < acc.size) :
    (acc.set i 0 h).getD j 0 = if i = j then 0 else acc.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]
  split <;> simp

/-- The bytes are those of the reference, and exactly the counters read are reset. -/
theorem drain_spec (S fuel i : Nat) (cum : Int) (acc : Array Int) (out : ByteArray) :
    (drain S fuel i cum (covByte S cum) acc out).1 = Raster.pushRow acc S fuel i cum out ∧
    (drain S fuel i cum (covByte S cum) acc out).2.size = acc.size ∧
    ∀ j, (drain S fuel i cum (covByte S cum) acc out).2.getD j 0 =
      if i ≤ j ∧ j < i+fuel then 0 else acc.getD j 0 := by
  induction fuel generalizing i cum acc out with
  | zero => exact ⟨rfl,rfl,fun j => (Buf.ite_neg (by omega)).symm⟩
  | succ fuel ih =>
    have skip (z : acc.getD i 0 = 0) :
        (drain S fuel (i+1) cum (covByte S cum) acc (out.push (covByte S cum))).1 =
          Raster.pushRow acc S (fuel+1) i cum out ∧
        (drain S fuel (i+1) cum (covByte S cum) acc (out.push (covByte S cum))).2.size =
          acc.size ∧
        ∀ j, (drain S fuel (i+1) cum (covByte S cum) acc (out.push (covByte S cum))).2.getD j 0 =
          if i ≤ j ∧ j < i+(fuel+1) then 0 else acc.getD j 0 := by
      obtain ⟨a,b,c⟩ := ih (i+1) cum acc (out.push (covByte S cum))
      refine ⟨?_,b,fun j => ?_⟩
      · rw [a, Raster.pushRow, z, Int.add_zero]
      · rw [c]
        by_cases e : j = i
        · subst e; rw [z]; simp
        · by_cases r : i+1 ≤ j ∧ j < i+1+fuel
          · rw [Buf.ite_pos r, Buf.ite_pos (by omega)]
          · rw [Buf.ite_neg r, Buf.ite_neg (by omega)]
    rw [drain]
    split
    · rename_i lt
      have read : acc.getD i 0 = acc[i] := by simp [Array.getD_eq_getD_getElem?, lt]
      dsimp only
      split
      · rename_i z; exact skip (read.trans z)
      · obtain ⟨a,b,c⟩ := ih (i+1) (cum+acc[i]) (acc.set i 0 lt) (out.push (covByte S (cum+acc[i])))
        refine ⟨?_,b.trans (by simp),fun j => ?_⟩
        · rw [a, Raster.pushRow, read]
          apply pushRow_congr
          intro j hj
          rw [getD_set, Buf.ite_neg (by omega)]
        · rw [c, getD_set]
          by_cases e : i = j
          · subst e; simp
          · by_cases r : i+1 ≤ j ∧ j < i+1+fuel
            · rw [Buf.ite_pos r, Buf.ite_pos (by omega)]
            · rw [Buf.ite_neg r, Buf.ite_neg e, Buf.ite_neg (by omega)]
    · rename_i ge
      exact skip (by simp [Array.getD_eq_getD_getElem?, ge])

/-- Append a whole row and leave an accumulator of zeros. -/
def pushRow (S w : Nat) (acc : Array Int) (out : ByteArray) : ByteArray × Array Int :=
  let r := drain S w 0 0 0 acc out
  (r.1, if h : w+1 < r.2.size then (r.2.set w 0 (by omega)).set (w+1) 0 (by simpa using h) else r.2)

private theorem covByte_zero (S : Nat) : covByte S 0 = 0 := by
  have : (256*S/2) / (256*S) = 0 := by
    rcases Nat.eq_zero_or_pos S with rfl | h
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  simp [covByte, this]

/-- The row is the reference row, and the accumulator is ready for the next one. -/
theorem pushRow_eq (S w : Nat) (acc : Array Int) (out : ByteArray) (size : acc.size = w+2) :
    pushRow S w acc out = (Raster.pushRow acc S w 0 0 out, Array.replicate (w+2) 0) := by
  obtain ⟨a,b,c⟩ := drain_spec S w 0 0 acc out
  rw [covByte_zero] at a b c
  unfold pushRow
  dsimp only
  rw [a, dite_eq_left (show w+1 < _ by omega)]
  congr 1
  apply Array.ext (by simp [b,size])
  intro j hj hk
  simp only [Array.size_set] at hj
  have r := c j
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at r
  simp only [Array.getElem_set, Array.getElem_replicate]
  split
  · rfl
  split
  · rfl
  · rw [r, Buf.ite_pos (by omega)]

/-! ## Rows of a mask -/

private theorem size_bump (acc : Array Int) (i : Nat) (d : Int) :
    (bump acc i d).size = acc.size := by
  unfold bump
  split <;> simp

private theorem size_addSpan (acc : Array Int) (w : Nat) (a b : Int) :
    (addSpan acc w a b).size = acc.size := by
  unfold addSpan
  dsimp only
  split
  · split <;> simp only [size_bump]
  · rfl

private theorem size_sweepFrom (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (i : Nat) (wn prev : Int) (acc : Array Int) :
    (sweepFrom rule w bx cs i wn prev acc).size = acc.size := by
  fun_induction sweepFrom rule w bx cs i wn prev acc with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih.trans (size_addSpan ..)
  | case2 _ _ _ _ _ _ _ _ ih => exact ih
  | case3 => rfl

private theorem size_sampleLoop (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge)
    (fuel j : Nat) (acc : Array Int) :
    (sampleLoop rule S w bx top act fuel j acc).size = acc.size := by
  induction fuel generalizing j acc with
  | zero => rfl
  | succ fuel ih => rw [sampleLoop, ih, size_sweepFrom]

/-- The bytes of `fuel` pixel rows from row `r`. The accumulator enters and leaves every
row as zeros. -/
def rows (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    (fuel : Nat) → Int → Nat → Array Edge → ByteArray → Array Int → ByteArray
  | 0, _, _, _, out, _ => out
  | fuel+1, r, idx, active, out, acc =>
    let top := r * subUnit
    let ev := activate es (top + subUnit) es.size idx active
    let act := ev.2.filter (fun e => top < e.y1)
    let row := pushRow S w (sampleLoop rule S w bx top act S 0 acc) out
    rows rule es S w bx fuel (r+1) ev.1 act row.1 row.2

/-- Reusing one accumulator gives the bytes of the reference rows. -/
theorem rows_eq (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (fuel : Nat) (r : Int)
    (st : RState) :
    rows rule es S w bx fuel r st.idx st.active st.out (Array.replicate (w+2) 0) =
      (rowLoop rule es S w bx fuel r st).out := by
  induction fuel generalizing r st with
  | zero => rfl
  | succ fuel ih =>
    rw [rows, rowLoop, ← ih]
    rw [pushRow_eq _ _ _ _ (by rw [size_sampleLoop, Array.size_replicate]), sampleLoop_eq]
    rfl

end LeanGtk.Raster.Dense
