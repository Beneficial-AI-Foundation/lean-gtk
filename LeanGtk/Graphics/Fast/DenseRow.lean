import LeanGtk.Graphics.Fast.SmallSort

/-! # Dense coverage rows with one reused accumulator (Plan.md §4.3 R-7, §8.4 P-1)

A glyph is a few pixels wide. A row of `w + 2` counters is then shorter than
the list of its coverage changes, and it needs no sort. One accumulator serves
all rows of a mask: the loop that reads a counter also resets it, so no row
allocates or clears one. The bytes go into a cleared buffer of the final size,
where uncovered pixels need no store. Every definition equals its reference in
`Graphics/Fill.lean` for all inputs.
-/

namespace LeanGtk.Raster.Dense

/-- Add `d` to entry `i`. Nothing changes past the end. -/
@[inline] private def bump (acc : Array Int) (i : Nat) (d : Int) : Array Int :=
  if h : i < acc.size then acc.set i (acc[i]+d) h else acc

/-- `bump` is `Array.modify`. -/
private theorem bump_eq (acc : Array Int) (i : Nat) (d : Int) (f : Int → Int) (hf : ∀ v, f v = v+d) :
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
private def addSpan (acc : Array Int) (w : Nat) (xa xb : Int) : Array Int :=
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
private theorem addSpan_eq : addSpan = Raster.addSpan := by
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
private def sweepFrom (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
    (i : Nat) (wn prev : Int) (acc : Array Int) : Array Int :=
  if h : i < cs.size then
    let x := cs[i].1
    let next := wn + cs[i].2
    if inside rule wn then sweepFrom rule w bx cs (i+1) next x (addSpan acc w (prev-bx) (x-bx))
    else sweepFrom rule w bx cs (i+1) next x acc
  else acc
termination_by cs.size - i

/-- The loop is the reference fold over the crossings that are left. -/
private theorem sweepFrom_eq (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int))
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
private def sampleLoop (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge) :
    (fuel j : Nat) → Array Int → Array Int
  | 0, _, acc => acc
  | fuel+1, j, acc =>
    let ys := top + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int)
    sampleLoop rule S w bx top act fuel (j+1)
      (sweepFrom rule w bx (SmallSort.crossings act ys) 0 0 0 acc)

/-- The sample lines add up as in the reference. -/
private theorem sampleLoop_eq : sampleLoop = Raster.sampleLoop := by
  funext rule S w bx top act fuel j acc
  induction fuel generalizing j acc with
  | zero => rfl
  | succ fuel ih =>
    rw [sampleLoop, Raster.sampleLoop, ih, SmallSort.crossings_eq, sweepFrom_eq, Raster.sweep,
      List.drop_zero, Array.foldl_toList]

/-! ## Storing bytes into a cleared buffer -/

/-- Bytes copied at once when a buffer is cleared or a long run is written. -/
def blockSize : Nat := 1024

/-- `n` equal bytes. Only for the two constant blocks. -/
def constant (n : Nat) (v : UInt8) : ByteArray :=
  Fold.range 0 n (ByteArray.emptyWithCapacity n) fun b _ => b.push v

/-- A constant block has its size and its value everywhere. -/
theorem constant_spec (n : Nat) (v : UInt8) :
    (constant n v).size = n ∧ ∀ j, j < n → Buf.rd (constant n v) j = v := by
  apply Fold.range_induction (fun i b => b.size = i ∧ ∀ j, j < i → Buf.rd b j = v) (Nat.zero_le n)
  · exact ⟨rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro i b _ _ ⟨size,read⟩
    refine ⟨by rw [ByteArray.size_push, size], fun j hj => ?_⟩
    rw [Buf.rd_push, size]
    by_cases e : j < i
    · rw [Buf.ite_pos e, read j e]
    · rw [Buf.ite_neg e, Buf.ite_pos (by omega)]

/-- Append `n` bytes of a constant block, a block at a time. -/
def appendBlock (block : ByteArray) (n : Nat) (out : ByteArray) : ByteArray :=
  if n = 0 ∨ block.size = 0 then out else
  let k := min n block.size
  appendBlock block (n-k) (block.copySlice 0 out out.size k false)
termination_by n
decreasing_by omega

/-- The old bytes stay and `n` bytes `v` follow. -/
theorem appendBlock_spec (block : ByteArray) (v : UInt8) (n : Nat) (out : ByteArray)
    (some : 0 < block.size) (all : ∀ j, j < block.size → Buf.rd block j = v) :
    (appendBlock block n out).size = out.size+n ∧
    ∀ j, Buf.rd (appendBlock block n out) j =
      if j < out.size then Buf.rd out j else if j < out.size+n then v else 0 := by
  rw [appendBlock]
  split
  · have : n = 0 := by omega
    subst this
    refine ⟨rfl,fun j => ?_⟩
    split
    · rfl
    · rename_i h
      rw [Buf.ite_neg (by omega), Buf.rd, dite_eq_right h]
  · rename_i h
    dsimp only
    generalize hk : min n block.size = k
    have eq : block.copySlice 0 out out.size k false = out ++ block.extract 0 k := by
      rw [ByteArray.copySlice_eq_append]
      have : out.data.size = out.size := rfl
      simp [this]
    have size : (out ++ block.extract 0 k).size = out.size+k := by
      rw [ByteArray.size_append, ByteArray.size_extract]; omega
    have read (j : Nat) : Buf.rd (out ++ block.extract 0 k) j =
        if j < out.size then Buf.rd out j else if j < out.size+k then v else 0 := by
      unfold Buf.rd
      by_cases lo : j < out.size
      · rw [dite_eq_left (by omega), Buf.ite_pos lo, dite_eq_left lo,
          ByteArray.getElem_append_left lo]
      · rw [Buf.ite_neg lo]
        by_cases hi : j < out.size+k
        · rw [dite_eq_left (by omega), Buf.ite_pos hi, ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_extract]
          have := all (0+(j-out.size)) (by omega)
          rwa [Buf.rd, dite_eq_left (by omega)] at this
        · rw [dite_eq_right (by omega), Buf.ite_neg hi]
    obtain ⟨s,r⟩ := appendBlock_spec block v (n-k) (out ++ block.extract 0 k) some all
    rw [eq]
    refine ⟨by rw [s, size]; omega, fun j => ?_⟩
    rw [r, size, read]
    by_cases a : j < out.size
    · rw [Buf.ite_pos (by omega), Buf.ite_pos a, Buf.ite_pos a]
    · rw [Buf.ite_neg a]
      by_cases b : j < out.size+k
      · rw [Buf.ite_pos b, Buf.ite_neg a, Buf.ite_pos b, Buf.ite_pos (by omega)]
      · rw [Buf.ite_neg b, Buf.ite_neg a]
        by_cases c : j < out.size+n
        · rw [Buf.ite_pos (by omega), Buf.ite_pos c]
        · rw [Buf.ite_neg (by omega), Buf.ite_neg c]
termination_by n
decreasing_by omega

/-- One block of uncovered bytes. -/
def clear : ByteArray := constant blockSize 0

/-- A buffer of `n` uncovered bytes in one allocation. -/
private def zeros (n : Nat) : ByteArray := appendBlock clear n (ByteArray.emptyWithCapacity n)

/-- The buffer has its final size and holds only zeros. -/
private theorem zeros_spec (n : Nat) : (zeros n).size = n ∧ ∀ j, Buf.rd (zeros n) j = 0 := by
  obtain ⟨size,read⟩ := constant_spec blockSize 0
  obtain ⟨s,r⟩ := appendBlock_spec clear 0 n (ByteArray.emptyWithCapacity n)
    (by unfold clear; rw [size]; decide) (by unfold clear; rw [size]; exact read)
  refine ⟨by rw [zeros, s, Buf.size_emptyWithCapacity, Nat.zero_add], fun j => ?_⟩
  rw [zeros, r, Buf.size_emptyWithCapacity, Buf.ite_neg (Nat.not_lt_zero _)]
  split <;> rfl

/-- Buffer `buf` starts with `out`, and the rest is zero. Reading past the end gives zero, so
one equation says both. -/
private def Holds (buf out : ByteArray) : Prop := ∀ j, Buf.rd buf j = Buf.rd out j

/-- Store a coverage byte. The buffer is clear, so a zero needs no store. -/
@[inline] private def store (buf : ByteArray) (o : Nat) (v : UInt8) : ByteArray :=
  if v == 0 then buf else Buf.wr buf o v

private theorem size_store (buf : ByteArray) (o : Nat) (v : UInt8) :
    (store buf o v).size = buf.size := by
  unfold store
  split
  · rfl
  · exact Buf.size_wr ..

private theorem holds_store {buf out : ByteArray} (h : Holds buf out) (v : UInt8)
    (room : out.size < buf.size) : Holds (store buf out.size v) (out.push v) := by
  have past : Buf.rd out out.size = 0 := by simp [Buf.rd]
  intro j
  rw [Buf.rd_push]
  have old := h j
  unfold store
  split
  · rename_i z
    rw [old]
    by_cases a : j < out.size
    · rw [Buf.ite_pos a]
    · rw [Buf.ite_neg a]
      by_cases b : j = out.size
      · rw [Buf.ite_pos b, b, past, eq_of_beq z]
      · rw [Buf.ite_neg b, Buf.rd, dite_eq_right a]
  · rw [Buf.rd_wr, old]
    by_cases b : j = out.size
    · rw [Buf.ite_pos ⟨b.symm,room⟩, Buf.ite_neg (by omega), Buf.ite_pos b]
    · rw [Buf.ite_neg (fun c => b c.1.symm), Buf.ite_neg b]
      split
      · rfl
      · rename_i a; rw [Buf.rd, dite_eq_right a]

/-! ## Reading a row and resetting it -/

/-- Store the bytes of columns `i …` from offset `o` and reset their counters. The byte `v`
belongs to the running sum `cum`, so a column without a change costs no division. -/
private def drain (S : Nat) : (fuel i o : Nat) → Int → UInt8 → Array Int → ByteArray →
    ByteArray × Array Int
  | 0, _, _, _, _, acc, buf => (buf,acc)
  | fuel+1, i, o, cum, v, acc, buf =>
    if h : i < acc.size then
      let d := acc[i]
      if d = 0 then drain S fuel (i+1) (o+1) cum v acc (store buf o v)
      else
        let c := cum+d
        let v := covByte S c
        drain S fuel (i+1) (o+1) c v (acc.set i 0 h) (store buf o v)
    else drain S fuel (i+1) (o+1) cum v acc (store buf o v)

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
private theorem drain_spec (S fuel i : Nat) (cum : Int) (acc : Array Int) (buf out : ByteArray)
    (h : Holds buf out) (room : out.size+fuel ≤ buf.size) :
    let r := drain S fuel i out.size cum (covByte S cum) acc buf
    r.1.size = buf.size ∧ Holds r.1 (Raster.pushRow acc S fuel i cum out) ∧
    r.2.size = acc.size ∧
    ∀ j, r.2.getD j 0 = if i ≤ j ∧ j < i+fuel then 0 else acc.getD j 0 := by
  induction fuel generalizing i cum acc buf out with
  | zero => exact ⟨rfl,h,rfl,fun j => (Buf.ite_neg (by omega)).symm⟩
  | succ fuel ih =>
    have next (cum : Int) (acc : Array Int) := ih (i+1) cum acc _ _
      (holds_store h (covByte S cum) (by omega))
      (by rw [size_store, ByteArray.size_push]; omega)
    simp only [size_store, ByteArray.size_push] at next
    have skip (z : acc.getD i 0 = 0) :
        let r := drain S fuel (i+1) (out.size+1) cum (covByte S cum) acc
          (store buf out.size (covByte S cum))
        r.1.size = buf.size ∧ Holds r.1 (Raster.pushRow acc S (fuel+1) i cum out) ∧
        r.2.size = acc.size ∧
        ∀ j, r.2.getD j 0 = if i ≤ j ∧ j < i+(fuel+1) then 0 else acc.getD j 0 := by
      obtain ⟨s,a,b,c⟩ := next cum acc
      refine ⟨s,?_,b,fun j => ?_⟩
      · rwa [Raster.pushRow, z, Int.add_zero]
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
      · obtain ⟨s,a,b,c⟩ := next (cum+acc[i]) (acc.set i 0 lt)
        refine ⟨s,?_,b.trans (by simp),fun j => ?_⟩
        · rw [Raster.pushRow, read]
          rwa [pushRow_congr _ acc S fuel (i+1) _ _ fun j hj => by
            rw [getD_set, Buf.ite_neg (by omega)]] at a
        · rw [c, getD_set]
          by_cases e : i = j
          · subst e; simp
          · by_cases r : i+1 ≤ j ∧ j < i+1+fuel
            · rw [Buf.ite_pos r, Buf.ite_pos (by omega)]
            · rw [Buf.ite_neg r, Buf.ite_neg e, Buf.ite_neg (by omega)]
    · rename_i ge
      exact skip (by simp [Array.getD_eq_getD_getElem?, ge])

/-- Store a whole row from offset `o` and leave an accumulator of zeros. -/
private def pushRow (S w o : Nat) (acc : Array Int) (buf : ByteArray) : ByteArray × Array Int :=
  let r := drain S w 0 o 0 0 acc buf
  (r.1, if h : w+1 < r.2.size then (r.2.set w 0 (by omega)).set (w+1) 0 (by simpa using h) else r.2)

private theorem covByte_zero (S : Nat) : covByte S 0 = 0 := by
  have : (256*S/2) / (256*S) = 0 := by
    rcases Nat.eq_zero_or_pos S with rfl | h
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  simp [covByte, this]

/-- The row is the reference row, and the accumulator is ready for the next one. -/
private theorem pushRow_spec (S w : Nat) (acc : Array Int) (buf out : ByteArray) (size : acc.size = w+2)
    (h : Holds buf out) (room : out.size+w ≤ buf.size) :
    let r := pushRow S w out.size acc buf
    r.1.size = buf.size ∧ Holds r.1 (Raster.pushRow acc S w 0 0 out) ∧
      r.2 = Array.replicate (w+2) 0 := by
  have spec := drain_spec S w 0 0 acc buf out h room
  rw [covByte_zero] at spec
  obtain ⟨s,a,b,c⟩ := spec
  refine ⟨s,a,?_⟩
  unfold pushRow
  dsimp only
  rw [dite_eq_left (show w+1 < _ by omega)]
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

/-- Store `fuel` pixel rows from row `r` at offset `o`. The accumulator enters and leaves
every row as zeros. -/
private def rows (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    (fuel : Nat) → Int → Nat → Array Edge → Nat → ByteArray → Array Int → ByteArray
  | 0, _, _, _, _, buf, _ => buf
  | fuel+1, r, idx, active, o, buf, acc =>
    let top := r * subUnit
    let ev := activate es (top + subUnit) es.size idx active
    let act := ev.2.filter (fun e => top < e.y1)
    let row := pushRow S w o (sampleLoop rule S w bx top act S 0 acc) buf
    rows rule es S w bx fuel (r+1) ev.1 act (o+w) row.1 row.2

/-- Reusing one accumulator stores the bytes of the reference rows. -/
private theorem rows_spec (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (fuel : Nat) (r : Int)
    (st : RState) (buf : ByteArray) (h : Holds buf st.out)
    (room : st.out.size + fuel*w ≤ buf.size) :
    let b := rows rule es S w bx fuel r st.idx st.active st.out.size buf (Array.replicate (w+2) 0)
    b.size = buf.size ∧ Holds b (rowLoop rule es S w bx fuel r st).out := by
  induction fuel generalizing r st buf with
  | zero => exact ⟨rfl,h⟩
  | succ fuel ih =>
    rw [Nat.succ_mul] at room
    rw [rows, rowLoop]
    dsimp only
    let act := (activate es (r*subUnit+subUnit) es.size st.idx st.active).2.filter
      (fun e => r*subUnit < e.y1)
    obtain ⟨s,a,z⟩ := pushRow_spec S w
      (sampleLoop rule S w bx (r*subUnit) act S 0 (Array.replicate (w+2) 0)) buf st.out
      (by rw [size_sampleLoop, Array.size_replicate]) h (by omega)
    rw [z]
    rw [sampleLoop_eq] at s a ⊢
    have size : (rowStep rule es S w bx r st).out.size = st.out.size+w := Raster.pushRow_size ..
    have next := ih (r+1) (rowStep rule es S w bx r st) _ a (by
      rw [size, s]; omega)
    rw [size, s] at next
    exact next

/-- The coverage bytes of `h` rows, stored in a buffer of the final size. -/
def coverage (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat) (y0 : Int) :
    ByteArray :=
  rows rule es S w bx h y0 0 #[] 0 (zeros (w*h)) (Array.replicate (w+2) 0)

/-- Every byte equals the reference, for every width. -/
theorem coverage_eq (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (h : Nat)
    (y0 : Int) : coverage rule es S w bx h y0 = (rowLoop rule es S w bx h y0 {}).out := by
  obtain ⟨size,zero⟩ := zeros_spec (w*h)
  obtain ⟨s,a⟩ := rows_spec rule es S w bx h y0 {} (zeros (w*h))
    (fun j => by rw [zero]; simp [Buf.rd])
    (by rw [size, Nat.mul_comm]; exact Nat.le_of_eq (Nat.zero_add _))
  exact Buf.ext_rd (s.trans (size.trans (rowLoop_out_size ..).symm)) fun j _ => a j

end LeanGtk.Raster.Dense
