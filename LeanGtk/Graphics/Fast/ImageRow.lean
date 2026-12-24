import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Graphics.Fast.SolidRow

/-!
# Nearest image rows without closures (Plan.md §4.3 R-6, R-8, §4.12 P-1, §8.4)

`rows` draws an image through a prepared axis-aligned grid (`FastNearest.Grid`) into one
device rectangle. An untransformed image is the grid `identity`. The source row is found once
per device row. Along a row the exact numerator of the source column is a machine word that
advances by a constant, so a pixel costs one word division, four loads and a blend.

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

/-- Draw row `y`, columns `lo … hi`; `v` is the interval of columns that hit the image. -/
private def row (r : IRect) (g : Grid) (img : Image) (v : Int × Int) (lo hi : Nat)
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
      let b2 := span (step img.bytes (UInt64.ofNat (off img.w 0 j.toNat))
          (UInt64.ofNat g.x.divisor.toNat) (img.bytes.size-3).toUSize room)
        (UInt64.ofNat (start g.x c.a)) (UInt64.ofNat g.x.step.toNat) s.w s.h y c.a c.b b1
        ⟨c.order.2.1,by have := c.order; have := ok.1; omega,ok.1.2.2.1,s1.trans size,
          by rw [s1]; exact ok.1.2.2.2⟩
      have s2 : b2.size = s.bytes.size := (size_span ..).trans s1
      ⟨s.w,s.h,span blank 0 0 s.w s.h y c.b hi b2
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

private theorem row_eq (r : IRect) (g : Grid) (img : Image) (lo hi : Nat) (s : Surface) (y : Nat) :
    row r g img (GridDraw.interval g.x img.w) lo hi s y =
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
      rw [blank_eq (lo := c.b) _ g img (fun x a b => sample_miss _ _ _ _ (fun h =>
          cut_miss le _ x (.inr ⟨a,b⟩) ((hits x).mpr h.1))),
        image_eq (lo := c.a) (hi := c.b) (top := hi) _ g img up order.2.2 small dsmall _
          ⟨hit.1,hit.2.1⟩ (fun x a b => (hits x).mp (cut_hit le _ x ⟨a,b⟩)),
        blank_eq (lo := lo) (hi := c.a) _ g img (fun x a b => sample_miss _ _ _ _ (fun h =>
          cut_miss le _ x (.inl ⟨a,b⟩) ((hits x).mpr h.1))),
        range_append order.1 order.2.1,
        range_append (Nat.le_trans order.1 order.2.1) order.2.2]
    · rename_i no
      exact blank_eq _ g img fun x _ _ => sample_miss _ _ _ _ (by omega)
  · rfl

/-- Draw `img` through the grid `g` into the rectangle `r`, in place when `s` is unshared. -/
def rows (s : Surface) (r : IRect) (g : Grid) (img : Image) : Surface :=
  let b := (GRegion.ofRect r).bounds
  let v := GridDraw.interval g.x img.w
  Fold.range (clipLo b.y0 s.h) (clipHi b.y0 b.y1 s.h) s
    (row r g img v (clipLo b.x0 s.w) (clipHi b.x0 b.x1 s.w))

/-- P-1, R-6, R-8. The image rows are the reference, for every image, grid, rectangle and
destination, also when image or destination bytes are not premultiplied. -/
theorem rows_eq (s : Surface) (r : IRect) (g : Grid) (img : Image) :
    rows s r g img = s.mapRegion (.ofRect r) fun p d => over₈ (g.sample p img) d := by
  unfold rows Surface.mapRegion
  dsimp only
  congr 1
  funext t y
  exact row_eq ..

/-- The untransformed image, row by row. -/
theorem plain_eq (s : Surface) (r : IRect) (img : Image) :
    rows s r identity img = s.mapRegion (.ofRect r) fun p d => over₈ (img.get p.1 p.2) d := by
  rw [rows_eq]
  simp only [identity_sample]

end LeanGtk.ImageRow
