import LeanGtk.Graphics.Fast.RowReuse

/-! # Integer nearest-neighbour zoom (Plan.md §4.3 R-8, §8.4 P-1)

Read and clamp each source pixel once. Push its four channels k times into
one expanded row, then copy that row k times into the preallocated output.
The source can contain arbitrary raw RGBA bytes. Even at 1×, copying them
unchanged would bypass the reference's clamp to alpha.

The full-frame blit selects the checked 3× specialization locally (experiment 16.4h).
-/

namespace LeanGtk.Image.Fast

private def Appends (stride : Nat) (value : Nat → UInt8) (b next : ByteArray) : Prop :=
  next.size = b.size + stride ∧
  (∀ j, j < b.size → Buf.rd next j = Buf.rd b j) ∧
  (∀ c, c < stride → Buf.rd next (b.size+c) = value c)

private def Matches (stride : Nat) (value : Nat → Nat → UInt8) (n : Nat) (b : ByteArray) : Prop :=
  b.size = n * stride ∧ ∀ i c, i < n → c < stride → Buf.rd b (i*stride+c) = value i c

private theorem extend {stride n : Nat} {value : Nat → Nat → UInt8} {b next : ByteArray}
    (old : Matches stride value n b) (step : Appends stride (value n) b next) :
    Matches stride value (n+1) next := by
  obtain ⟨size,read⟩ := old
  obtain ⟨len,keep,put⟩ := step
  refine ⟨by rw [len,size,Nat.succ_mul], fun i c hi hc => ?_⟩
  by_cases h : i < n
  · have bound := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at bound
    rw [keep _ (by omega),read _ _ h hc]
  · have : i = n := by omega
    subst i
    rw [← size,put _ hc]

-- A block is a pixel in the inner loop and a whole scanline in the outer
-- loop. Only the current block is shared across the k writes.
@[inline] private def expand {α : Type} (n k stride : Nat) (get : Nat → α)
    (put : ByteArray → α → ByteArray) : ByteArray :=
  if k = 0 ∨ stride = 0 then .empty else
  Fold.range 0 n (ByteArray.emptyWithCapacity (k*n*stride)) fun out i =>
    let a := get i
    Nat.repeat (fun b => put b a) k out

private theorem expand_spec {α : Type} (n k stride : Nat) (get : Nat → α)
    (put : ByteArray → α → ByteArray) (value : Nat → Nat → UInt8)
    (step : ∀ i b, i < n → Appends stride (value i) b (put b (get i))) :
    Matches stride (fun r => value (r/k)) (k*n) (expand n k stride get put) := by
  unfold expand
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp [Matches]
  let P := Matches stride (fun r => value (r/k))
  apply Fold.range_induction (fun i b => P (k*i) b) (Nat.zero_le n)
  · simp [P,Matches,Buf.size_emptyWithCapacity]
  intro i b _ hi old
  rw [Nat.mul_succ]
  suffices ∀ j, j ≤ k → P (k*i+j) (Nat.repeat (fun acc => put acc (get i)) j b) from
    this k (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => exact old
  | succ j ih =>
    have div : (k*i+j)/k = i := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm i k]; omega
      · rw [Nat.succ_mul,Nat.mul_comm i k]; omega
    apply extend (ih (by omega))
    rw [div,Nat.repeat]
    exact step i _ hi

@[inline] private def pushPixel (b : ByteArray) (p : Rgba) : ByteArray :=
  (((b.push p.r).push p.g).push p.b).push p.a

private theorem push_spec (b : ByteArray) (p : Rgba) :
    Appends 4 p.chan b (pushPixel b p) := by
  refine ⟨by simp [pushPixel],fun j hj => ?_,fun c hc => ?_⟩
  · simp only [pushPixel,Buf.rd_push,ByteArray.size_push]
    rw [Buf.ite_pos (by omega),Buf.ite_pos (by omega),Buf.ite_pos (by omega),Buf.ite_pos hj]
  · have cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp [pushPixel,Buf.rd_push,Rgba.chan]
    rw [Buf.ite_pos (by omega), Buf.ite_pos (by omega)]

@[inline] private def appendRow (out row : ByteArray) : ByteArray :=
  row.copySlice 0 out out.size row.size

private theorem append_spec (out row : ByteArray) :
    Appends row.size (Buf.rd row) out (appendRow out row) := by
  have eq : appendRow out row = out ++ row := by
    rw [appendRow,ByteArray.copySlice_eq_append]
    have : out.data.size = out.size := rfl
    simp [this]
  rw [eq]
  refine ⟨ByteArray.size_append,fun j hj => ?_,fun j hj => ?_⟩
  · have h : j < (out ++ row).size := by rw [ByteArray.size_append]; omega
    simp only [Buf.rd,h,hj,dite_true]
    exact ByteArray.getElem_append_left hj
  · have h : out.size+j < (out ++ row).size := by rw [ByteArray.size_append]; omega
    simp only [Buf.rd,h,hj,dite_true]
    rw [ByteArray.getElem_append_right (by omega)]
    simp

-- The row loop supplies in-bounds coordinates. Compute the byte offset
-- once and load alpha once, retaining the reference clamp on every channel.
@[inline] private def pixel (img : Image) (x y : Nat) : Rgba :=
  let i := Surface.off img.w x y
  let a := Buf.rd img.bytes (i+3)
  let r := Buf.rd img.bytes i
  let g := Buf.rd img.bytes (i+1)
  let b := Buf.rd img.bytes (i+2)
  ⟨Surface.clampTo r a,Surface.clampTo g a,Surface.clampTo b a,a,
   Surface.clampTo_le _ _,Surface.clampTo_le _ _,Surface.clampTo_le _ _⟩

private theorem pixel_eq (img : Image) (x y : Nat) (hx : x < img.w) (hy : y < img.h) :
    pixel img x y = img.get x y := by
  have h : img.InB x y := by unfold Surface.InB; omega
  simp only [Surface.get,Surface.chanAt_of_inB h,Int.toNat_natCast,pixel,Nat.add_zero]

private def row (k : Nat) (img : Image) (y : Nat) : ByteArray :=
  expand img.w k 4 (fun x => pixel img x y) pushPixel

private def bytes (k : Nat) (img : Image) : ByteArray :=
  expand img.h k (4*(k*img.w)) (row k img) appendRow

private theorem row_spec (k : Nat) (img : Image) (y : Nat) (hy : y < img.h) :
    (row k img y).size = 4*(k*img.w) ∧
    ∀ c, c < 4*(k*img.w) → Buf.rd (row k img y) c = (img.get (c/4/k : Nat) y).chan (c%4) := by
  have h : Matches 4 (fun x => (img.get (x/k : Nat) y).chan) (k*img.w) (row k img y) :=
    expand_spec img.w k 4 (fun x => pixel img x y) pushPixel (fun x => (img.get x y).chan)
      (fun i b hx => by rw [pixel_eq img i y hx hy]; exact push_spec b _)
  refine ⟨h.1.trans (Nat.mul_comm _ _),fun c hc => ?_⟩
  have read := h.2 (c/4) (c%4) (by omega) (by omega)
  rw [Nat.mul_comm,Nat.div_add_mod] at read
  exact read

private theorem bytes_spec (k : Nat) (img : Image) :
    Matches (4*(k*img.w))
      (genByte (fun x y => img.get (x/k : Nat) (y/k : Nat))) (k*img.h) (bytes k img) := by
  apply expand_spec img.h k _ (row k img) appendRow
    (fun y c => (img.get (c/4/k : Nat) y).chan (c%4))
  intro i b hi
  have h := append_spec b (row k img i)
  obtain ⟨size,read⟩ := row_spec k img i hi
  rw [size] at h
  exact ⟨h.1,h.2.1,fun c hc => (h.2.2 c hc).trans (read c hc)⟩

private theorem matches_build {stride n : Nat} {value : Nat → Nat → UInt8} {b : ByteArray}
    (h : Matches stride value n b) : b = Buf.buildRows n stride value := by
  obtain ⟨size,read⟩ := Buf.buildRows_spec n stride value
  refine Buf.ext_rd (h.1.trans size.symm) (fun i hi => ?_)
  rw [h.1] at hi
  have pos : 0 < stride := by
    by_cases e : stride = 0
    · simp [e] at hi
    · omega
  have hr : i/stride < n := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have hc := Nat.mod_lt i pos
  have eq := (h.2 _ _ hr hc).trans (read _ _ hr hc).symm
  rw [Nat.mul_comm,Nat.div_add_mod] at eq
  exact eq

private def zoom (k : Nat) (img : Image) : Image :=
  ⟨k*img.w,k*img.h,bytes k img,(bytes_spec k img).1.trans (rows_size _ _)⟩

private theorem zoom_eq (k : Nat) (img : Image) :
    zoom k img = ofFn (k*img.w) (k*img.h) (fun x y => img.get (x/k : Nat) (y/k : Nat)) := by
  unfold zoom ofFn
  congr 1
  exact matches_build (bytes_spec k img)

@[inline] private def checkedScale (enlarge : Nat → Image → Image) (lim : Limits) (k : Nat) (img : Image) : Result Image :=
  if k*img.w ≤ lim.side then
    if k*img.h ≤ lim.side then .ok (enlarge k img)
    else .error (.limitExceeded .side (k*img.h) lim.side)
  else .error (.limitExceeded .side (k*img.w) lim.side)

/-- Integer nearest-neighbour enlargement by row replication. Refuse an
oversized width first, then height, before allocating either buffer. -/
def scaleNearest (lim : Limits) (k : Nat) (img : Image) : Result Image :=
  checkedScale zoom lim k img

/-- The complete result matches the reference, including all error values,
empty inputs, zero scale and arbitrary bytes on the source surface. -/
theorem scaleNearest_eq : scaleNearest = Image.scaleNearest := by
  funext lim k img
  simp only [scaleNearest,checkedScale,Image.scaleNearest,generate,zoom_eq]

private theorem range_congr {n : Nat} (f g : ByteArray → Nat → ByteArray)
    (eq : ∀ b i, i < n → f b i = g b i) (i : Nat) (b : ByteArray) :
    Fold.range i n b f = Fold.range i n b g := by
  by_cases h : i < n
  · rw [Fold.range_lt h,Fold.range_lt h b g,eq b i h,range_congr f g eq (i+1)]
  · rw [Fold.range_ge (by omega),Fold.range_ge (by omega)]
termination_by n-i

private theorem triple_row_eq (img : Image) (y : Nat) (hy : y < img.h) :
    Triple.row img y = row 3 img y := by
  rw [Triple.row_eq img y hy,row,expand,ite_eq_right (by decide)]
  apply range_congr
  intro b i hi
  rw [pixel_eq img i y hi hy]
  rfl

private def tripleBytes (img : Image) : ByteArray :=
  expand img.h 3 (4*(3*img.w)) (Triple.row img) appendRow

private theorem triple_bytes_eq (img : Image) : tripleBytes img = bytes 3 img := by
  unfold tripleBytes bytes expand
  split
  · rfl
  apply range_congr
  intro b y hy
  rw [triple_row_eq img y hy]

private def tripleZoom (k : Nat) (img : Image) : Image :=
  if k = 3 then
    ⟨3*img.w,3*img.h,tripleBytes img,by
      rw [triple_bytes_eq]
      exact (zoom 3 img).size_eq⟩
  else zoom k img

/-- Specialize horizontal expansion at 3× and use generic replication at
every other scale. Both share the same checks before allocation. -/
def scaleNearestTriple (lim : Limits) (k : Nat) (img : Image) : Result Image :=
  checkedScale tripleZoom lim k img

/-- Complete function equality for optional compiler substitution. -/
theorem scaleNearest_eq_triple : scaleNearest = scaleNearestTriple := by
  have eq : zoom = tripleZoom := by
    funext k img
    unfold tripleZoom
    split
    · subst k
      unfold zoom
      rw [Surface.mk.injEq]
      exact ⟨rfl,rfl,(triple_bytes_eq img).symm⟩
    · rfl
  unfold scaleNearest scaleNearestTriple
  rw [eq]

section Reuse

variable {lim : Limits} (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled)

private def reuseBytes (img : Image) : ByteArray :=
  expand img.h 3 (4*(3*img.w)) (reuseRow old scaled cert img) appendRow

private theorem reuse_bytes_eq (img : Image) :
    reuseBytes old scaled cert img = tripleBytes img := by
  have rows : reuseRow old scaled cert img = Triple.row img := funext (reuseRow_eq old scaled cert img)
  rw [reuseBytes,rows,tripleBytes]

private def reuseZoom (img : Image) : Image :=
  ⟨3*img.w,3*img.h,reuseBytes old scaled cert img,by
    rw [reuse_bytes_eq,triple_bytes_eq]
    exact (zoom 3 img).size_eq⟩

/-- Checked 3× expansion with one comparison per source row and three
copies of the recovered or freshly expanded row. The old scale certificate
is erased. No previous output bytes are read before both side checks. -/
def scaleNearestReuse (img : Image) : Result Image :=
  checkedScale (fun _ => reuseZoom old scaled cert) lim 3 img

/-- Complete equality including both side refusals, overlapping heights,
width changes, empty dimensions and arbitrary source alpha. -/
theorem scaleNearestReuse_eq (img : Image) :
    scaleNearestReuse old scaled cert img = Image.scaleNearest lim 3 img := by
  have eq : reuseZoom old scaled cert img = zoom 3 img := by
    unfold reuseZoom zoom
    rw [Surface.mk.injEq]
    exact ⟨rfl,rfl,(reuse_bytes_eq old scaled cert img).trans (triple_bytes_eq img)⟩
  rw [← scaleNearest_eq]
  simp only [scaleNearestReuse,scaleNearest,checkedScale,eq]

end Reuse

end LeanGtk.Image.Fast
