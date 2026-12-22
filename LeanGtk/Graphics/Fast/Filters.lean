import LeanGtk.Graphics.Png.Pixels

/-!
# Table-driven PNG scanlines (Plan.md §3.7, §4.12 P-1, §8.4)

Select the predictor once per row. Average uses a 511-byte table indexed
by the neighbour sum. Paeth uses a second 1021-byte table for distances
from the prediction, with zero at index 510. Distances above 255 can tie
neither of the first two candidates except at the saturated endpoint,
where PNG already prefers the earlier candidate.

The input contract and errors are those of `Png.Pixels.unfilter`. The
candidate stays separate from the decoder until a paired experiment.
-/

namespace LeanGtk.Png.FastFilters

private def averages : ByteArray :=
  Buf.build 511 fun n => (n / 2).toUInt8

private def distances : ByteArray :=
  Buf.build 1021 fun n => (min 255 (n - 510 + (510 - n))).toUInt8

@[inline] private def average (a b : UInt8) : UInt8 :=
  Buf.rd averages (a.toNat + b.toNat)

@[inline] private def paeth (a b c : UInt8) : UInt8 :=
  let da := Buf.rd distances (510 + b.toNat - c.toNat)
  let db := Buf.rd distances (510 + a.toNat - c.toNat)
  let dc := Buf.rd distances (510 + a.toNat + b.toNat - 2*c.toNat)
  if da ≤ db && da ≤ dc then a else if db ≤ dc then b else c

private theorem average_eq (a b : UInt8) : average a b = ((a.toNat+b.toNat)/2).toUInt8 :=
  (Buf.build_spec 511 _).2 _ (by have := a.toNat_lt; have := b.toNat_lt; omega)

private theorem distance_eq (n : Nat) (h : n ≤ 1020) :
    (Buf.rd distances n).toNat = min 255 (n - 510 + (510 - n)) := by
  unfold distances
  rw [(Buf.build_spec _ _).2 _ (by omega)]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

private def scalar (a b c : UInt8) : UInt8 :=
  let da : Int := b.toNat - (c.toNat : Int)
  let db : Int := a.toNat - (c.toNat : Int)
  let dc := (da + db).natAbs
  if da.natAbs ≤ db.natAbs && da.natAbs ≤ dc then a
  else if db.natAbs ≤ dc then b else c

private theorem paeth_eq (a b c : UInt8) : paeth a b c = scalar a b c := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  simp only [paeth, scalar, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  rw [distance_eq _ (by omega), distance_eq _ (by omega), distance_eq _ (by omega)]
  congr 1
  · apply propext; omega
  · congr 1; apply propext; omega

private abbrev Row := ByteArray → ByteArray → Nat → Nat → Nat → ByteArray

@[inline] private def reconstruct (predict : UInt8 → UInt8 → UInt8 → UInt8)
    (data prev : ByteArray) (offset len stride : Nat) : ByteArray :=
  Fold.range 0 len (ByteArray.emptyWithCapacity len) fun row i =>
    let left := if i < stride then 0 else Buf.rd row (i-stride)
    let above := Buf.rd prev i
    let upperLeft := if i < stride then 0 else Buf.rd prev (i-stride)
    row.push (Buf.rd data (offset+1+i) + predict left above upperLeft)

private def rows : Array Row := #[
  fun data _ offset len _ => data.extract (offset+1) (offset+1+len),
  fun d p o n s => reconstruct (fun a _ _ => a) d p o n s,
  fun d p o n s => reconstruct (fun _ b _ => b) d p o n s,
  fun d p o n s => reconstruct (fun a b _ => average a b) d p o n s,
  fun d p o n s => reconstruct paeth d p o n s]

private def select (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    Result ByteArray :=
  if h : mode.toNat < rows.size then
    .ok (rows[mode.toNat] data prev offset len stride)
  else .error (.malformed "png scanlines" offset "unknown filter")

/-- Decode a filtered row using one table dispatch and byte lookup predictors. -/
def unfilter (data prev : ByteArray) (offset len stride : Nat) : Result ByteArray :=
  select (Buf.rd data offset) data prev offset len stride

-- Parameterize the reference by its tag to compare a whole row at once.
-- Substituting the actual byte gives the production definition by reduction.
private def reference (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    Result ByteArray := do
  if mode > 4 then throw (.malformed "png scanlines" offset "unknown filter")
  if mode == 0 then return data.extract (offset+1) (offset+1+len)
  return reconstruct (fun left above upperLeft => match mode.toNat with
    | 1 => left
    | 2 => above
    | 3 => ((left.toNat + above.toNat) / 2).toUInt8
    | _ => scalar left above upperLeft) data prev offset len stride

private theorem select_eq (mode : UInt8) (data prev : ByteArray) (offset len stride : Nat) :
    select mode data prev offset len stride = reference mode data prev offset len stride := by
  by_cases high : mode > 4
  · have h : ¬ mode.toNat < rows.size := by
      have hm : 4 < mode.toNat := UInt8.lt_iff_toNat_lt.mp high
      change ¬ mode.toNat < 5
      omega
    rw [select, dite_eq_right h, reference, ite_eq_left high]
    rfl
  have low : ¬ 4 < mode.toNat := fun h => high (UInt8.lt_iff_toNat_lt.mpr h)
  have tags : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  rcases tags with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · have eq : average = fun a b => ((a.toNat + b.toNat) / 2).toUInt8 :=
      funext fun a => funext (average_eq a)
    change Except.ok (reconstruct (fun a b _ => average a b) data prev offset len stride) = _
    rw [eq]
    rfl
  · have eq : paeth = scalar := funext fun a => funext fun b => funext (paeth_eq a b)
    change Except.ok (reconstruct paeth data prev offset len stride) = _
    rw [eq]
    rfl

/-- All rows agree with the PNG decoder, including short buffers and unknown tags. -/
theorem unfilter_eq : unfilter = Pixels.unfilter := by
  funext data prev offset len stride
  rw [unfilter, select_eq]
  rfl

end LeanGtk.Png.FastFilters
