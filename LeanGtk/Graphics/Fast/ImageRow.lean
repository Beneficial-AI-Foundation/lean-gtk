import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Graphics.Fast.SolidRow

/-!
# Nearest image rows without closures (Plan.md §4.3 R-6, R-8, §4.12 P-1, §8.4)

`rows` draws an image through a prepared axis-aligned grid (`FastNearest.Grid`) into one
device rectangle. An untransformed image is the grid `identity`. The source row is found once
per device row. Along a row the exact numerator of the source column is a machine word that
advances by a constant, so a pixel costs one word division, four loads and a blend.

A device row that takes one source column for every device column (`step = divisor`), and whose
source run was tested to be opaque, is one copy of bytes (`hits`): source-over with an opaque
source stores the source, and the clamp to alpha changes nothing. The test is a pass over the
alpha bytes of the run, once per row (`docs/perf/experiments/rowcopy-26.md`).

A device row whose source row is that of the row above is a copy of the row above, if this call
drew that row and the source run was tested to be opaque. All rows of a call have the same columns.
Over an opaque run the row above depends on the source alone. Over a translucent one it also
depends on what lay there before, so such a row is drawn.

`GridDraw.interval` gives the columns that hit the image. The columns beside it, and rows
above or below it, only store the destination clamped to alpha, as the reference does.

Reflected or constant horizontal axes, and rows outside the machine range, take the reference
folds.
-/

namespace LeanGtk.ImageRow
open Surface FastNearest SolidRow

/-- The grid of an image drawn at scale one with its corner at the origin. -/
def identity : Grid := ⟨⟨1,0,1,by decide⟩,⟨1,0,1,by decide⟩⟩

/-- The identity grid reads the image at the device coordinate. -/
theorem identity_sample (p : Px) (img : Image) : identity.sample p img = img.get p.1 p.2 := by
  simp [identity, Grid.sample, Axis.index, Axis.numerator]

/-- One source pixel blended in place. `base` is the byte offset of the source row, `u / d`
the source column and `stop` bounds the offsets with four bytes left. -/
@[inline] private def step (src : ByteArray) (base d : UInt64) (stop : USize)
    (hs : stop.toNat + 3 ≤ src.size ∧ src.size < USize.size) (u : UInt64) (b : ByteArray)
    (o : USize) (h : Fits b o) : {t : ByteArray // t.size = b.size} :=
  let i := (base + 4*(u/d)).toUSize
  if hi : i < stop then
    put b o (read src i (by have : i.toNat < stop.toNat := hi; omega)) h
  else clear b o h

private theorem step_eq (src : ByteArray) (base d : UInt64) (stop : USize) (hs) (u : UInt64)
    (b : ByteArray) (o : USize) (h : Fits b o)
    (inside : base.toNat + 4*(u.toNat/d.toNat) < stop.toNat) :
    (step src base d stop hs u b o h).val = Buf.wr4 b o.toNat
      (over₈ (pixel src (base.toNat + 4*(u.toNat/d.toNat))) (pixel b o.toNat)) := by
  have cap := USize.size_le
  have four : (4 * (u/d)).toNat = 4*(u.toNat/d.toNat) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (show 4*(u.toNat/d.toNat) < 2^64 by omega)
  have e : (base + 4*(u/d)).toUSize.toNat = base.toNat + 4*(u.toNat/d.toNat) := by
    rw [UInt64.toNat_toUSize, UInt64.toNat_add, four,
      Nat.mod_eq_of_lt (show _ < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
  have lt : (base + 4*(u/d)).toUSize < stop := by
    change (base + 4*(u/d)).toUSize.toNat < stop.toNat
    rw [e]; exact inside
  unfold step
  dsimp only
  rw [dite_eq_left lt, put_eq, read_eq, e]

/-- A step for columns that miss the image. -/
@[inline] private def blank (_ : UInt64) (b : ByteArray) (o : USize) (h : Fits b o) :
    {t : ByteArray // t.size = b.size} := clear b o h

/-- Numerator of the source column, as a natural number. -/
private def start (a : Axis) (x : Nat) : Nat := (a.step*x + a.start).toNat

private theorem numerator_eq (a : Axis) (x : Int) : a.numerator x = a.step*x + a.start := by
  unfold Axis.numerator
  split <;> simp_all

/-- Along a hit the machine numerator is exact, and its quotient is the source column. -/
private theorem start_spec (a : Axis) (up : 0 < a.step) (lo j hi : Nat) (le : lo ≤ j ∧ j ≤ hi)
    (small : a.step*hi + a.start < 18446744073709551616) (first : 0 ≤ a.index lo) :
    (UInt64.ofNat (start a lo + (j-lo)*a.step.toNat)).toNat = start a j ∧
      start a j / a.divisor.toNat = (a.index j).toNat := by
  have pos := a.positive
  have base : 0 ≤ a.step*lo + a.start := by
    rw [← numerator_eq]
    have := Int.le_ediv_iff_mul_le (a := 0) (b := a.numerator lo) pos
    unfold Axis.index at first
    omega
  have grow : a.step*(j : Int) = a.step*lo + a.step*((j-lo : Nat) : Int) := by
    rw [← Int.mul_add]; congr 1; omega
  have top : a.step*(j : Int) ≤ a.step*hi := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have more : 0 ≤ a.step*((j-lo : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
  have cast : (((j-lo)*a.step.toNat : Nat) : Int) = a.step*((j-lo : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_comm]
  have e : start a lo + (j-lo)*a.step.toNat = start a j := by unfold start; omega
  refine ⟨?_,?_⟩
  · rw [e]
    exact UInt64.toNat_ofNat_of_lt' (by unfold start UInt64.size; omega)
  · unfold start
    rw [Axis.index, numerator_eq]
    have num : ((a.step*j + a.start).toNat : Int) = a.step*j + a.start :=
      Int.toNat_of_nonneg (by omega)
    have den : (a.divisor.toNat : Int) = a.divisor := Int.toNat_of_nonneg (by omega)
    rw [← num, ← den, ← Int.natCast_ediv]
    rfl

/-! ## Rows that are copies -/

private theorem offset_add {o : USize} {n : Nat} (fits : o.toNat + n < USize.size) :
    (o + n.toUSize).toNat = o.toNat + n := by
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < USize.size by omega), Nat.mod_eq_of_lt fits]

private theorem left_pred {n : USize} (some : n ≠ 0) : (n-1).toNat + 1 = n.toNat := by
  have pos : n.toNat ≠ 0 := fun h => some (USize.toNat_inj.mp h)
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
    rw [show (1 : USize).toNat = 1 from USize.toNat_one]; omega)), USize.toNat_one]
  omega

@[inline] private def load (b : ByteArray) (o : USize) (n : Nat)
    (h : o.toNat + n < b.size ∧ b.size < USize.size) : UInt8 :=
  b.uget (o + n.toUSize) (by rw [offset_add (by omega)]; exact h.1)

private theorem load_eq (b : ByteArray) (o : USize) (n : Nat) (h) :
    load b o n h = Buf.rd b (o.toNat+n) := by
  have e : (o + n.toUSize).toNat = o.toNat + n := offset_add (by omega)
  unfold load Buf.rd
  rw [dite_eq_left h.1]
  change b.data[(o + n.toUSize).toNat]'_ = b.data[o.toNat+n]'_
  simp only [e]

/-- Four bytes as one word, the last one on top. -/
@[inline] private def join (r g b a : UInt8) : UInt32 :=
  r.toUInt32 ||| g.toUInt32 <<< 8 ||| b.toUInt32 <<< 16 ||| a.toUInt32 <<< 24

/-- The top byte of a word. -/
@[inline] private def top (x : UInt32) : UInt8 := (x >>> 24).toUInt8

private theorem top_and (x y : UInt32) : top (x &&& y) = top x &&& top y := by
  simp only [top, UInt32.shiftRight_and, UInt32.toUInt8_and]

private theorem top_or (x y : UInt32) : top (x ||| y) = top x ||| top y := by
  simp only [top, UInt32.shiftRight_or, UInt32.toUInt8_or]

private theorem top_join (r g b a : UInt8) : top (join r g b a) = a := by
  have hr := r.toNat_lt; have hg := g.toNat_lt; have hb := b.toNat_lt; have ha := a.toNat_lt
  have e0 : top r.toUInt32 = 0 := by
    apply UInt8.toNat_inj.mp; simp [top, Nat.shiftRight_eq_div_pow]; omega
  have e1 : top (g.toUInt32 <<< 8) = 0 := by
    apply UInt8.toNat_inj.mp; simp [top, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have e2 : top (b.toUInt32 <<< 16) = 0 := by
    apply UInt8.toNat_inj.mp; simp [top, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have e3 : top (a.toUInt32 <<< 24) = a := by
    apply UInt8.toNat_inj.mp; simp [top, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  simp only [join, top_or, e0, e1, e2, e3, UInt8.zero_or]

/-- The bitwise AND of `acc` and of `left` pixels from byte `o` on, each as one word. Its top
byte is the AND of the alpha bytes. The loop has the form that the C compiler turns into a bulk
loop: it does not stop early, it counts pixels (with a test `o < stop` they are taken one by one),
and it reads whole pixels (alpha bytes alone are gathered one by one). -/
private def alphas (b : ByteArray) (left o : USize) (acc : UInt32)
    (h : o.toNat + 4*left.toNat ≤ b.size ∧ b.size < USize.size) : UInt32 :=
  if none : left = 0 then acc
  else
    have pred := left_pred none
    have advance := offset_add (o := o) (n := 4) (by omega)
    alphas b (left-1) (o + (4 : Nat).toUSize) (acc &&& join (load b o 0 (by omega))
      (load b o 1 (by omega)) (load b o 2 (by omega)) (load b o 3 (by omega))) (by omega)
termination_by left.toNat
decreasing_by omega

private theorem alphas_spec (b : ByteArray) (n : Nat) (left o : USize) (acc : UInt32) (h)
    (count : left.toNat = n) (full : top (alphas b left o acc h) = 255) :
    top acc = 255 ∧ ∀ q, q < n → Buf.rd b (o.toNat+4*q+3) = 255 := by
  induction n generalizing left o acc with
  | zero =>
    rw [alphas, dite_eq_left (USize.toNat_inj.mp count)] at full
    exact ⟨full,fun q hq => absurd hq (by omega)⟩
  | succ n ih =>
    have some : left ≠ 0 := fun e => by subst e; exact absurd count (by simp)
    have pred := left_pred some
    have adv := offset_add (o := o) (n := 4) (by omega)
    rw [alphas, dite_eq_right some] at full
    obtain ⟨both,tail⟩ := ih _ _ _ _ (by omega) full
    rw [top_and, top_join, load_eq] at both
    obtain ⟨old,new⟩ := UInt8.and_eq_neg_one_iff.mp both
    refine ⟨old,fun q hq => ?_⟩
    cases q with
    | zero => exact new
    | succ q =>
      have := tail q (by omega)
      rw [adv] at this
      rw [show o.toNat+4*(q+1)+3 = o.toNat+4+4*q+3 by omega]
      exact this

private theorem word {k n : Nat} (le : k ≤ n) (cap : n < USize.size) : k.toUSize.toNat = k := by
  rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]

/-- Whether the run of `n` pixels from byte `i` on lies in the buffer and is opaque. -/
private def solid (b : ByteArray) (i n : Nat) : Bool :=
  if ok : i+4*n ≤ b.size ∧ b.size < USize.size then
    top (alphas b n.toUSize i.toUSize 0xffffffff
      (by rw [word (k := n) (by omega) ok.2, word (k := i) (by omega) ok.2]; exact ok)) == 255
  else false

private theorem solid_spec {b : ByteArray} {i n : Nat} (yes : solid b i n = true) :
    i+4*n ≤ b.size ∧ ∀ q, q < n → Buf.rd b (i+4*q+3) = 255 := by
  unfold solid at yes
  split at yes
  · rename_i ok
    have := (alphas_spec _ n _ _ _ _ (word (by omega) ok.2) (eq_of_beq yes)).2
    rw [word (k := i) (by omega) ok.2] at this
    exact ⟨ok.1,this⟩
  · contradiction

/-- A sample whose stored alpha is 255 has the stored bytes. -/
private theorem sample_solid (g : Grid) (img : Image) (x y : Int) (i : Nat)
    (inside : img.InB (g.x.index x) (g.y.index y))
    (place : off img.w (g.x.index x).toNat (g.y.index y).toNat = i)
    (full : Buf.rd img.bytes (i+3) = 255) :
    (g.sample (x,y) img).a = 255 ∧
      ∀ k, k < 4 → (g.sample (x,y) img).chan k = Buf.rd img.bytes (i+k) := by
  have e : g.sample (x,y) img = pixel img.bytes i := by rw [← place, pixel_eq img _ _ inside]; rfl
  have low (c : UInt8) : clampTo c 255 = c := clampTo_of_le (Nat.le_of_lt_succ c.toNat_lt)
  rw [e]
  refine ⟨full,fun k hk => ?_⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp only [pixel, Rgba.chan, full, low]

/-- A buffer that holds opaque colours in a run of a row, and the old bytes elsewhere, is the
reference fold over that run. -/
private theorem stored_eq {w h y lo hi : Nat} {b t : ByteArray} (ok : InRow w h y lo hi b)
    (size : t.size = b.size) (S : Nat → Rgba) (full : ∀ x, lo ≤ x → x < hi → (S x).a = 255)
    (run : ∀ x k, lo ≤ x → x < hi → k < 4 → Buf.rd t (off w x y + k) = (S x).chan k)
    (rest : ∀ j, ¬ (off w lo y ≤ j ∧ j < off w hi y) → Buf.rd t j = Buf.rd b j) :
    (⟨w,h,t,size.trans ok.2.2.2.1⟩ : Surface) =
      Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) fun s x =>
        s.set x y (over₈ (S x) (s.get x y)) := by
  have key := Fold.range_induction (β := Surface)
    (fun i u => u.w = w ∧ u.h = h ∧
      (∀ x k, lo ≤ x → x < i → k < 4 → Buf.rd u.bytes (off w x y + k) = (S x).chan k) ∧
      ∀ j, ¬ (off w lo y ≤ j ∧ j < off w i y) → Buf.rd u.bytes j = Buf.rd b j)
    ok.1 (⟨w,h,b,ok.2.2.2.1⟩ : Surface)
    (fun s x => s.set x y (over₈ (S x) (s.get x y)))
    ⟨rfl,rfl,fun x k a b => absurd b (by omega),fun _ _ => rfl⟩ ?_
  · obtain ⟨uw,uh,urun,urest⟩ := key
    generalize Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) (fun s x =>
      s.set x y (over₈ (S x) (s.get x y))) = u at uw uh urun urest
    obtain ⟨w',h',b',s'⟩ := u
    dsimp only at uw uh urun urest
    subst uw uh
    have e : t = b' := by
      apply Buf.ext_rd (by rw [size, ok.2.2.2.1, s'])
      intro j _
      by_cases mem : off w' lo y ≤ j ∧ j < off w' hi y
      · have place : j = off w' (lo+(j-off w' lo y)/4) y + (j-off w' lo y)%4 := by
          unfold off at mem ⊢; omega
        have lt : lo+(j-off w' lo y)/4 < hi := by unfold off at mem ⊢; omega
        rw [place, run _ _ (by omega) lt (Nat.mod_lt _ (by decide)),
          urun _ _ (by omega) lt (Nat.mod_lt _ (by decide))]
      · rw [rest j mem, urest j mem]
    subst e
    rfl
  · intro i u li ih ⟨uw,uh,urun,urest⟩
    have inside : u.InB i y := by have := ok.2; unfold InB; omega
    have fits : off w i y + 4 ≤ u.bytes.size := by
      have := off_add_le (w := w) (h := h) (x := i) (y := y) (n := 1)
        (by have := ok.2.1; omega) ok.2.2.1
      rw [u.size_eq, uw, uh]; exact this
    refine ⟨by rw [set_w]; exact uw,by rw [set_h]; exact uh,?_,?_⟩
    · intro x k lx xi hk
      rw [set_bytes, Buf.ite_pos inside, uw]
      simp only [Int.toNat_natCast]
      rw [Buf.rd_wr4 _ _ _ _ fits, over₈_opaque _ _ (full i li ih)]
      by_cases e : x = i
      · subst e; rw [Buf.ite_pos (by omega), Nat.add_sub_cancel_left]
      · rw [Buf.ite_neg (by unfold off; omega), urun x k lx (by omega) hk]
    · intro j out
      rw [set_bytes, Buf.ite_pos inside, uw]
      simp only [Int.toNat_natCast]
      rw [Buf.rd_wr4 _ _ _ _ fits, Buf.ite_neg (by unfold off at out ⊢; omega)]
      exact urest j (by unfold off at out ⊢; omega)

/-- With one source column for every device column the source column advances with the device
column. -/
private theorem index_unit_step (a : Axis) (unit : a.step = a.divisor) (x : Int) (i : Nat) :
    a.index (x+i) = a.index x + i := by
  have pos := a.positive
  rw [Axis.index, Axis.index, numerator_eq, numerator_eq, unit, Int.mul_add,
    show a.divisor*x + a.divisor*i + a.start = a.divisor*x + a.start + a.divisor*i by omega,
    Int.add_mul_ediv_left _ _ (by omega)]

/-- The columns `lo … hi` of a device row, with the part `a … b` that hits the image. -/
private structure Cut (lo hi : Nat) where
  a : Nat
  b : Nat
  order : lo ≤ a ∧ a ≤ b ∧ b ≤ hi

/-- Clip an interval of columns to `lo … hi`. -/
private def cut (lo hi : Nat) (le : lo ≤ hi) (v : Int × Int) : Cut lo hi :=
  let a := max lo (min hi v.1.toNat)
  ⟨a,max a (min hi v.2.toNat),by omega⟩

/-- Everything a fast row needs, tested once per row. -/
private abbrev Ready (r : IRect) (g : Grid) (img : Image) (lo hi : Nat) (s : Surface) (y : Nat) :
    Prop :=
  (lo ≤ hi ∧ hi ≤ s.w ∧ y < s.h ∧ s.bytes.size < USize.size) ∧
    (r.x0 ≤ lo ∧ hi ≤ r.x1 ∧ r.y0 ≤ y ∧ y < r.y1) ∧
    0 < g.x.step ∧ g.x.step*hi + g.x.start < 18446744073709551616 ∧
    g.x.divisor < 18446744073709551616 ∧ img.bytes.size < USize.size

private def src (g : Grid) (img : Image) (p : Px) (d : Rgba) : Rgba := over₈ (g.sample p img) d

/-- The image holds a pixel, and its byte offsets are machine words. -/
private abbrev Room (img : Image) : Prop :=
  (img.bytes.size-3).toUSize.toNat + 3 ≤ img.bytes.size ∧ img.bytes.size < USize.size

/-- Copy the columns `lo … hi` of row `y-1` to row `y`. The run is taken out first: a buffer that
is source and destination of one `copySlice` has two references, and would be copied whole. -/
@[inline] private def above (w y lo hi : Nat) (b : ByteArray) : ByteArray :=
  (b.extract (off w lo (y-1)) (off w lo (y-1) + 4*(hi-lo))).copySlice 0 b (off w lo y) (4*(hi-lo))

private theorem size_above {w h y lo hi : Nat} {b : ByteArray} (ok : InRow w h y lo hi b) :
    (above w y lo hi b).size = b.size := by
  have := off_add_le (w := w) (h := h) (x := lo) (y := y) (n := hi-lo)
    (by have := ok.2.1; have := ok.1; omega) ok.2.2.1
  exact Buf.size_copySlice _ _ _ _ _ (by rw [ok.2.2.2.1]; exact this)

private theorem rd_above {w h y lo hi : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (j : Nat) : Buf.rd (above w y lo hi b) j =
      if off w lo y ≤ j ∧ j < off w lo y + 4*(hi-lo) then
        Buf.rd b (off w lo (y-1) + (j-off w lo y)) else Buf.rd b j := by
  have cols : lo+(hi-lo) ≤ w := by have := ok.2.1; have := ok.1; omega
  have here := off_add_le (w := w) (h := h) (x := lo) (y := y) (n := hi-lo) cols ok.2.2.1
  have up := off_add_le (w := w) (h := h) (x := lo) (y := y-1) (n := hi-lo) cols
    (by have := ok.2.2.1; omega)
  rw [← ok.2.2.2.1] at here up
  have size : (b.extract (off w lo (y-1)) (off w lo (y-1) + 4*(hi-lo))).size = 4*(hi-lo) := by
    rw [ByteArray.size_extract]; omega
  rw [above, Buf.rd_copySlice _ _ _ _ _ (by omega) here]
  split
  · have l : 0+(j-off w lo y) < (b.extract (off w lo (y-1))
        (off w lo (y-1) + 4*(hi-lo))).size := by omega
    have r : off w lo (y-1) + (j-off w lo y) < b.size := by omega
    unfold Buf.rd
    rw [dite_eq_left l, dite_eq_left r, ByteArray.getElem_extract]
    congr 1; omega
  · rfl

/-- The columns `lo … hi` of row `y`, all inside the image, from source row `j`. With `again` the
row above was drawn from the same source row. An opaque run is copied: from the image if there is
one source column for every device column, else from the row above if there is `again`. -/
@[inline] private def hits (g : Grid) (img : Image) (room : Room img) (again : Bool)
    (j w h y lo hi : Nat) (b : ByteArray) (ok : InRow w h y lo hi b) :
    {t : ByteArray // t.size = b.size} :=
  let first := (g.x.index lo).toNat
  let i := off img.w first j
  let unit : Bool := decide (g.x.step = g.x.divisor)
  if (unit || again) = true ∧ lo < hi ∧
      solid img.bytes i ((g.x.index (hi-1 : Nat)).toNat+1-first) = true then
    if unit = true then
      ⟨img.bytes.copySlice i b (off w lo y) (4*(hi-lo)),by
        have := off_add_le (w := w) (h := h) (x := lo) (y := y) (n := hi-lo)
          (by have := ok.2.1; have := ok.1; omega) ok.2.2.1
        exact Buf.size_copySlice _ _ _ _ _ (by rw [ok.2.2.2.1]; exact this)⟩
    else ⟨above w y lo hi b,size_above ok⟩
  else
    ⟨span (step img.bytes (UInt64.ofNat (off img.w 0 j)) (UInt64.ofNat g.x.divisor.toNat)
      (img.bytes.size-3).toUSize room) (UInt64.ofNat (start g.x lo))
      (UInt64.ofNat g.x.step.toNat) w h y lo hi b ok,size_span ..⟩

/-- Draw row `y`, columns `lo … hi`; `v` is the interval of columns that hit the image, and
`top` the first row of the call. -/
private def row (r : IRect) (g : Grid) (img : Image) (v : Int × Int) (top lo hi : Nat)
    (s : Surface) (y : Nat) : Surface :=
  if ok : Ready r g img lo hi s y then
    let j := g.y.index y
    if hit : 0 ≤ j ∧ j < img.h ∧ 0 < img.w then
      let c := cut lo hi ok.1.1 v
      have size := s.size_eq
      have room : (img.bytes.size-3).toUSize.toNat + 3 ≤ img.bytes.size ∧
          img.bytes.size < USize.size := by
        have := off_add_le (w := img.w) (h := img.h) (x := 0) (y := j.toNat) (n := 1)
          (by omega) (by omega)
        have := img.size_eq
        rw [Nat.toUSize, USize.toNat_ofNat',
          Nat.mod_eq_of_lt (show _ < USize.size by have := ok.2.2.2.2.2; omega)]
        exact ⟨by omega,ok.2.2.2.2.2⟩
      let b1 := span blank 0 0 s.w s.h y lo c.a s.bytes
        ⟨c.order.1,by have := c.order; have := ok.1; omega,ok.1.2.2.1,size,ok.1.2.2.2⟩
      have s1 : b1.size = s.bytes.size := size_span ..
      let again := decide (top < y ∧ r.y0 < y ∧ g.y.index (y-1 : Nat) = j)
      let b2 := hits g img room again j.toNat s.w s.h y c.a c.b b1
        ⟨c.order.2.1,by have := c.order; have := ok.1; omega,ok.1.2.2.1,s1.trans size,
          by rw [s1]; exact ok.1.2.2.2⟩
      have s2 : b2.val.size = s.bytes.size := b2.property.trans s1
      ⟨s.w,s.h,span blank 0 0 s.w s.h y c.b hi b2.val
        ⟨c.order.2.2,ok.1.2.1,ok.1.2.2.1,s2.trans size,by rw [s2]; exact ok.1.2.2.2⟩,
        (size_span ..).trans (s2.trans size)⟩
    else
      ⟨s.w,s.h,span blank 0 0 s.w s.h y lo hi s.bytes
        ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,s.size_eq,ok.1.2.2.2⟩,(size_span ..).trans s.size_eq⟩
  else Fold.range lo hi s fun t x => mapPixel (.ofRect r) (src g img) x y t

private theorem cut_hit {lo hi : Nat} (le : lo ≤ hi) (v : Int × Int) (j : Nat)
    (h : (cut lo hi le v).a ≤ j ∧ j < (cut lo hi le v).b) : v.1 ≤ j ∧ (j : Int) < v.2 := by
  simp only [cut] at h
  omega

private theorem cut_miss {lo hi : Nat} (le : lo ≤ hi) (v : Int × Int) (j : Nat)
    (h : (lo ≤ j ∧ j < (cut lo hi le v).a) ∨ ((cut lo hi le v).b ≤ j ∧ j < hi)) :
    ¬ (v.1 ≤ j ∧ (j : Int) < v.2) := by
  simp only [cut] at h
  omega

private theorem sample_miss (g : Grid) (img : Image) (x y : Int)
    (h : ¬ ((0 ≤ g.x.index x ∧ g.x.index x < img.w) ∧ 0 ≤ g.y.index y ∧ g.y.index y < img.h)) :
    g.sample (x,y) img = .transparent :=
  Surface.get_of_not_inB (by unfold InB; dsimp only; omega)

/-- Blank columns are the reference where every sample is clear. -/
private theorem blank_eq {w h y lo hi : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (g : Grid) (img : Image) (miss : ∀ x : Nat, lo ≤ x → x < hi →
      g.sample (x,y) img = .transparent) :
    (⟨w,h,span blank 0 0 w h y lo hi b ok,(size_span ..).trans ok.2.2.2.1⟩ : Surface) =
      Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) fun s x =>
        s.set x y (over₈ (g.sample (x,y) img) (s.get x y)) := by
  refine span_eq ok (fun x => g.sample (x,y) img) (fun _ => 0) (fun _ _ => rfl) ?_
  intro j lj jh b o hf
  rw [miss j lj jh]
  exact clear_eq ..

private theorem image_eq {w h y lo hi top : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (g : Grid) (img : Image) (up : 0 < g.x.step) (le : hi ≤ top)
    (small : g.x.step*top + g.x.start < 18446744073709551616)
    (dsmall : g.x.divisor < 18446744073709551616)
    (room : (img.bytes.size-3).toUSize.toNat + 3 ≤ img.bytes.size ∧
      img.bytes.size < USize.size)
    (row : 0 ≤ g.y.index y ∧ g.y.index y < img.h)
    (hit : ∀ x : Nat, lo ≤ x → x < hi → 0 ≤ g.x.index x ∧ g.x.index x < img.w) :
    (⟨w,h,span (step img.bytes (UInt64.ofNat (off img.w 0 (g.y.index y).toNat))
        (UInt64.ofNat g.x.divisor.toNat) (img.bytes.size-3).toUSize room)
        (UInt64.ofNat (start g.x lo)) (UInt64.ofNat g.x.step.toNat) w h y lo hi b ok,
        (size_span ..).trans ok.2.2.2.1⟩ : Surface) =
      Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) fun s x =>
        s.set x y (over₈ (g.sample (x,y) img) (s.get x y)) := by
  have key := span_eq (step := step img.bytes (UInt64.ofNat (off img.w 0 (g.y.index y).toNat))
      (UInt64.ofNat g.x.divisor.toNat) (img.bytes.size-3).toUSize room)
    (du := UInt64.ofNat g.x.step.toNat) ok (fun x => g.sample (x,y) img)
    (fun x => UInt64.ofNat (start g.x lo + (x-lo)*g.x.step.toNat)) ?_ ?_
  · simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using key
  · intro j lj
    have e : start g.x lo + (j+1-lo)*g.x.step.toNat =
        start g.x lo + (j-lo)*g.x.step.toNat + g.x.step.toNat := by
      rw [show j+1-lo = (j-lo)+1 by omega, Nat.succ_mul, Nat.add_assoc]
    simp only [e, UInt64.ofNat_add]
  · intro j lj jh b o hf
    obtain ⟨u,q⟩ := start_spec g.x up lo j top ⟨lj,by omega⟩ small (hit lo (by omega) (by omega)).1
    have hx := hit j lj jh
    have inside : img.InB (g.x.index j) (g.y.index y) := by unfold InB; omega
    have bound := off_add_le (w := img.w) (h := img.h) (x := (g.x.index j).toNat)
      (y := (g.y.index y).toNat) (n := 1) (by omega) (by omega)
    have size := img.size_eq
    have cap := USize.size_le
    have at' : off img.w 0 (g.y.index y).toNat + 4*(g.x.index j).toNat =
        off img.w (g.x.index j).toNat (g.y.index y).toNat := by unfold off; omega
    have eb : (UInt64.ofNat (off img.w 0 (g.y.index y).toNat)).toNat =
        off img.w 0 (g.y.index y).toNat :=
      UInt64.toNat_ofNat_of_lt' (show _ < 2^64 by omega)
    have ed : (UInt64.ofNat g.x.divisor.toNat).toNat = g.x.divisor.toNat :=
      UInt64.toNat_ofNat_of_lt' (show _ < 2^64 by omega)
    have es : (img.bytes.size-3).toUSize.toNat = img.bytes.size-3 := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    rw [step_eq _ _ _ _ _ _ _ _ _ (by rw [u,ed,q,eb,at',es]; omega), u, ed, q, eb, at',
      pixel_eq img _ _ inside]
    rfl

private theorem index_mono (a : Axis) (up : 0 < a.step) {x y : Int} (le : x ≤ y) :
    a.index x ≤ a.index y := by
  rw [Axis.index, Axis.index, numerator_eq, numerator_eq]
  have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt up)
  exact Int.ediv_le_ediv a.positive (by omega)

private theorem hits_eq {w h y lo hi top : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (g : Grid) (img : Image) (up : 0 < g.x.step) (le : hi ≤ top)
    (small : g.x.step*top + g.x.start < 18446744073709551616)
    (dsmall : g.x.divisor < 18446744073709551616) (room : Room img) (again : Bool)
    (row : 0 ≤ g.y.index y ∧ g.y.index y < img.h)
    (hit : ∀ x : Nat, lo ≤ x → x < hi → 0 ≤ g.x.index x ∧ g.x.index x < img.w)
    (old : again = true → ∀ x k : Nat, lo ≤ x → x < hi → k < 4 → (g.sample (x,y) img).a = 255 →
      Buf.rd b (off w x (y-1) + k) = (g.sample (x,y) img).chan k) :
    (⟨w,h,(hits g img room again (g.y.index y).toNat w h y lo hi b ok).val,
        (hits g img room again (g.y.index y).toNat w h y lo hi b ok).property.trans ok.2.2.2.1⟩ :
        Surface) =
      Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) fun s x =>
        s.set x y (over₈ (g.sample (x,y) img) (s.get x y)) := by
  unfold hits
  dsimp only
  split
  · rename_i copied
    obtain ⟨way,some,yes⟩ := copied
    obtain ⟨inside,full⟩ := solid_spec yes
    have source (x : Nat) (lx : lo ≤ x) (xh : x < hi) :=
      have hx := hit x lx xh
      have first := hit lo (Nat.le_refl _) some
      have a := index_mono g.x up (x := lo) (y := x) (by omega)
      have b := index_mono g.x up (x := x) (y := (hi-1 : Nat)) (by omega)
      sample_solid g img x y (off img.w (g.x.index lo).toNat (g.y.index y).toNat +
          4*((g.x.index x).toNat-(g.x.index lo).toNat))
        (by unfold InB; omega) (by unfold off; omega) (full _ (by omega))
    split
    · rename_i unit
      have unit := of_decide_eq_true unit
      have column (x : Nat) (lx : lo ≤ x) : g.x.index x = g.x.index lo + ((x-lo : Nat) : Int) := by
        rw [← index_unit_step _ unit]; congr 1; omega
      have target := off_add_le (w := w) (h := h) (x := lo) (y := y) (n := hi-lo)
        (by have := ok.2.1; omega) ok.2.2.1
      rw [← ok.2.2.2.1] at target
      have first := hit lo (Nat.le_refl _) some
      have last := column (hi-1) (by omega)
      have inside : off img.w (g.x.index lo).toNat (g.y.index y).toNat + 4*(hi-lo) ≤
          img.bytes.size := by omega
      refine stored_eq ok (Buf.size_copySlice _ _ _ _ _ target) (fun x => g.sample (x,y) img)
        (fun x lx xh => (source x lx xh).1) ?_ ?_
      · intro x k lx xh hk
        have e := column x lx
        rw [(source x lx xh).2 k hk, Buf.rd_copySlice _ _ _ _ _ inside target,
          Buf.ite_pos (by unfold off; omega)]
        congr 1
        unfold off; omega
      · intro j out
        rw [Buf.rd_copySlice _ _ _ _ _ inside target, Buf.ite_neg]
        unfold off at out ⊢; omega
    · rename_i unit
      have again : again = true := by simpa [unit] using way
      refine stored_eq ok (size_above ok) (fun x => g.sample (x,y) img)
        (fun x lx xh => (source x lx xh).1) ?_ ?_
      · intro x k lx xh hk
        rw [rd_above ok, Buf.ite_pos (by unfold off; omega),
          ← old again x k lx xh hk (source x lx xh).1]
        congr 1
        unfold off; omega
      · intro j out
        rw [rd_above ok, Buf.ite_neg]
        unfold off at out ⊢; omega
  · exact image_eq ok g img up le small dsmall room row hit

/-- Row `y` holds the opaque samples of its columns `lo … hi` inside the rectangle. -/
private def Drawn (r : IRect) (g : Grid) (img : Image) (lo hi : Nat) (s : Surface) (y : Nat) :
    Prop :=
  ∀ x k : Nat, lo ≤ x → x < hi → k < 4 → r.contains ⟨x,y⟩ → s.InB x y →
    (g.sample (x,y) img).a = 255 → s.chanAt x y k = (g.sample (x,y) img).chan k

/-- The reference fold of one row leaves its opaque samples behind. -/
private theorem drawn (r : IRect) (g : Grid) (img : Image) (lo hi : Nat) (s : Surface) (y : Nat) :
    Drawn r g img lo hi
      (Fold.range lo hi s fun t x => mapPixel (.ofRect r) (src g img) x y t) y := by
  by_cases le : lo ≤ hi
  · refine Fold.range_induction (fun i t => Drawn r g img lo i t y) le s _
      (fun x k a b => absurd b (by omega)) ?_
    intro i t li ih prior x k lx xi hk inside inB full
    by_cases e : x = i
    · subst e
      rw [mapPixel_inside t inside] at inB ⊢
      have inB : t.InB x y := by unfold InB at inB ⊢; rwa [set_w, set_h] at inB
      rw [chanAt_set _ _ _ _ _ _ hk, Buf.ite_pos ⟨rfl,rfl,inB⟩, src, over₈_opaque _ _ full]
    · unfold mapPixel at inB ⊢
      split at inB
      · rename_i c
        rw [Buf.ite_pos c, chanAt_set _ _ _ _ _ _ hk, Buf.ite_neg (by omega)]
        exact prior x k lx (by omega) hk inside
          (by unfold InB at inB ⊢; rwa [set_w, set_h] at inB) full
      · rename_i c
        rw [Buf.ite_neg c]
        exact prior x k lx (by omega) hk inside inB full
  · intro x k a b; omega

/-- Writes to one row leave the bytes of another. -/
private theorem other_row (c : Surface → Nat → Rgba) (lo hi : Nat) (s : Surface) {y z : Nat}
    (ne : z ≠ y) (x k : Nat) (hk : k < 4) :
    (Fold.range lo hi s fun t i => t.set i y (c t i)).chanAt x z k = s.chanAt x z k := by
  by_cases le : lo ≤ hi
  · refine Fold.range_induction (fun _ t => Surface.chanAt t x z k = s.chanAt x z k) le s _ rfl ?_
    intro i t _ _ same
    rw [chanAt_set _ _ _ _ _ _ hk, Buf.ite_neg (by omega)]
    exact same
  · rw [Fold.range_ge (by omega)]

private theorem row_eq (r : IRect) (g : Grid) (img : Image) (top lo hi : Nat) (s : Surface)
    (y : Nat) (prior : top < y → Drawn r g img lo hi s (y-1)) :
    row r g img (GridDraw.interval g.x img.w) top lo hi s y =
      Fold.range lo hi s fun t x => mapPixel (.ofRect r) (src g img) x y t := by
  unfold row
  split
  · rename_i ok
    obtain ⟨⟨le,hw,hh,cap⟩,⟨rx0,rx1,ry0,ry1⟩,up,small,dsmall,icap⟩ := ok
    have plain : (Fold.range lo hi s fun t x => mapPixel (.ofRect r) (src g img) x y t) =
        Fold.range lo hi s fun t x =>
          t.set x y (over₈ (g.sample (x,y) img) (t.get x y)) := by
      apply range_congr
      intro t x lx xh
      have inside : r.contains ⟨x,y⟩ := by simp only [GRect.contains]; omega
      rw [mapPixel_inside t inside, src]
    have hits (x : Nat) := GridDraw.interval_iff g.x img.w x (by omega)
    rw [plain]
    dsimp only
    split
    · rename_i hit
      let c := cut lo hi le (GridDraw.interval g.x img.w)
      have order := c.order
      have first := blank_eq (w := s.w) (h := s.h) (b := s.bytes) (lo := lo) (hi := c.a)
        ⟨order.1,by omega,hh,s.size_eq,cap⟩ g img (fun x a b => sample_miss _ _ _ _ (fun h =>
          cut_miss le _ x (.inl ⟨a,b⟩) ((hits x).mpr h.1)))
      rw [blank_eq (lo := c.b) _ g img (fun x a b => sample_miss _ _ _ _ (fun h =>
          cut_miss le _ x (.inr ⟨a,b⟩) ((hits x).mpr h.1))),
        hits_eq (lo := c.a) (hi := c.b) (top := hi) _ g img up order.2.2 small dsmall _ _
          ⟨hit.1,hit.2.1⟩ (fun x a b => (hits x).mp (cut_hit le _ x ⟨a,b⟩)) ?_,
        first,
        range_append order.1 order.2.1,
        range_append (Nat.le_trans order.1 order.2.1) order.2.2]
      intro again x k a b hk full
      obtain ⟨ty,ry,same⟩ := of_decide_eq_true again
      have e : g.sample (x,(y-1 : Nat)) img = g.sample (x,y) img := by
        simp only [Grid.sample, same]
      have inB : s.InB x (y-1 : Nat) := by unfold InB; omega
      have was := prior ty x k (by omega) (by omega) hk
        (by simp only [GRect.contains]; omega) inB (by rw [e]; exact full)
      rw [e, ← other_row (fun t x => over₈ (g.sample (x,y) img) (t.get x y)) lo c.a s
        (y := y) (show y-1 ≠ y by omega) x k hk, ← first,
        chanAt_of_inB (by exact inB)] at was
      simpa only [Int.toNat_natCast] using was
    · rename_i no
      exact blank_eq _ g img fun x _ _ => sample_miss _ _ _ _ (by omega)
  · rfl

/-- Draw `img` through the grid `g` into the rectangle `r`, in place when `s` is unshared. -/
def rows (s : Surface) (r : IRect) (g : Grid) (img : Image) : Surface :=
  let b := (GRegion.ofRect r).bounds
  let v := GridDraw.interval g.x img.w
  let top := clipLo b.y0 s.h
  Fold.range top (clipHi b.y0 b.y1 s.h) s
    (row r g img v top (clipLo b.x0 s.w) (clipHi b.x0 b.x1 s.w))

/-- Row by row the fold is the reference: every row finds the one above as the reference left it. -/
private theorem fold_eq (r : IRect) (g : Grid) (img : Image) (top bot lo hi : Nat) (s : Surface) :
    Fold.range top bot s (row r g img (GridDraw.interval g.x img.w) top lo hi) =
      Fold.range top bot s fun acc y =>
        Fold.range lo hi acc fun t x => mapPixel (.ofRect r) (src g img) x y t := by
  by_cases le : top ≤ bot
  · refine (Fold.range_induction (fun k t => (t = Fold.range top k s fun acc y =>
        Fold.range lo hi acc fun t x => mapPixel (.ofRect r) (src g img) x y t) ∧
        (top < k → Drawn r g img lo hi t (k-1))) le s _
      ⟨(Fold.range_ge (Nat.le_refl _) _ _).symm,fun h => absurd h (Nat.lt_irrefl _)⟩ ?_).1
    intro k t tk _ ⟨same,prior⟩
    rw [row_eq r g img top lo hi t k prior]
    refine ⟨?_,fun _ => drawn r g img lo hi t k⟩
    rw [← range_append tk (Nat.le_succ k), ← same, Fold.range_lt (Nat.lt_succ_self k),
      Fold.range_ge (Nat.le_refl _)]
  · rw [Fold.range_ge (by omega), Fold.range_ge (by omega)]

/-- P-1, R-6, R-8. The image rows are the reference, for every image, grid, rectangle and
destination, also when image or destination bytes are not premultiplied. -/
theorem rows_eq (s : Surface) (r : IRect) (g : Grid) (img : Image) :
    rows s r g img = s.mapRegion (.ofRect r) fun p d => over₈ (g.sample p img) d := by
  unfold rows Surface.mapRegion
  exact fold_eq ..

/-- The untransformed image, row by row. -/
theorem plain_eq (s : Surface) (r : IRect) (img : Image) :
    rows s r identity img = s.mapRegion (.ofRect r) fun p d => over₈ (img.get p.1 p.2) d := by
  rw [rows_eq]
  simp only [identity_sample]

end LeanGtk.ImageRow
