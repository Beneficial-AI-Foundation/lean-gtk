import LeanGtk.Graphics.Fast.Blend
import LeanGtk.Graphics.Render

/-!
# Solid paint through a coverage mask, without closures (Plan.md §4.3 R-6, R-7, §4.12 P-1, §8.4)

`rows` blends one colour through a mask into one device rectangle. The pixel loop `loop`
keeps two machine integers: the byte offset in the destination, and a source position that
advances by a constant. It is specialised to its pixel step, so nothing is called through a
closure and the destination is written in place. `Graphics/Fast/ImageRow.lean` reuses it.

The reference writes every pixel of the region, also one with a clear source: such a pixel is
stored with its channels clamped to alpha. This matters only for destinations that are not
premultiplied, and `clear` does exactly that.

A row outside the machine address range, the surface, the rectangle or the mask takes the
reference folds.

`rowsIn` takes its coverage from a window of any byte buffer (`Cover`), with an offset and a
stride. The buffer can be larger than the window and hold anything outside it. `rows` is the
case of a whole mask.
-/

namespace LeanGtk.SolidRow
open Surface

/-- Four bytes at `o` lie in `b`, and every offset in `b` is a machine word. -/
abbrev Fits (b : ByteArray) (o : USize) : Prop := o.toNat + 4 ≤ b.size ∧ b.size < USize.size

/-- The colour stored at byte `i`, clamped to its alpha as `Surface.get` does. -/
def pixel (b : ByteArray) (i : Nat) : Rgba :=
  let a := Buf.rd b (i+3)
  ⟨clampTo (Buf.rd b (i+0)) a, clampTo (Buf.rd b (i+1)) a, clampTo (Buf.rd b (i+2)) a, a,
    clampTo_le _ _, clampTo_le _ _, clampTo_le _ _⟩

/-- Inside the surface `pixel` is `Surface.get`. -/
theorem pixel_eq (s : Surface) (x y : Int) (inside : s.InB x y) :
    pixel s.bytes (off s.w x.toNat y.toNat) = s.get x y := by
  simp only [pixel, Surface.get, chanAt_of_inB inside]

private theorem offset_add {o : USize} {n : Nat} (fits : o.toNat + n < USize.size) :
    (o + n.toUSize).toNat = o.toNat + n := by
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < USize.size by omega), Nat.mod_eq_of_lt fits]

@[inline] private def load (b : ByteArray) (o : USize) (n : Nat)
    (h : o.toNat + n < b.size ∧ b.size < USize.size) : UInt8 :=
  b.uget (o + n.toUSize) (by rw [offset_add (by omega)]; exact h.1)

@[inline] private def store (b : ByteArray) (o : USize) (n : Nat) (v : UInt8)
    (h : o.toNat + n < b.size ∧ b.size < USize.size) : ByteArray :=
  b.uset (o + n.toUSize) v (by rw [offset_add (by omega)]; exact h.1)

private theorem uget_eq (b : ByteArray) (i : USize) (h : i.toNat < b.size) :
    b.uget i h = Buf.rd b i.toNat := by
  unfold Buf.rd
  rw [dite_eq_left h]
  cases b; rfl

private theorem load_eq (b : ByteArray) (o : USize) (n : Nat) (h) :
    load b o n h = Buf.rd b (o.toNat+n) := by
  rw [load, uget_eq, offset_add (by omega)]

private theorem store_eq (b : ByteArray) (o : USize) (n : Nat) (v : UInt8) (h) :
    store b o n v h = Buf.wr b (o.toNat+n) v := by
  unfold store Buf.wr
  rw [dite_eq_left h.1]
  have eq : ∀ (i : USize) (h : i.toNat < b.size), b.uset i v h = b.set i.toNat v h := by
    intros; cases b; rfl
  simp only [eq, offset_add (show o.toNat+n < USize.size by omega)]

private theorem size_store (b : ByteArray) (o : USize) (n : Nat) (v : UInt8) (h) :
    (store b o n v h).size = b.size := by rw [store_eq, Buf.size_wr]

/-- `Surface.clampTo` without a branch, for the pixel loops. The test becomes the number 0 or 1.
An inlined `if` here would split the construction of the colour in `read`, and the compiler would
then allocate a colour for every pixel (`docs/perf/experiments/clamp-26.md`). -/
@[inline] def clamp (c a : UInt8) : UInt8 := a - (a - c) * (decide (c ≤ a)).toUInt8

/-- The clamp without a branch is the reference clamp. -/
theorem clamp_eq (c a : UInt8) : clamp c a = clampTo c a := by
  by_cases h : c ≤ a
  · rw [clampTo_of_le (UInt8.le_iff_toNat_le.mp h)]
    rw [clamp, decide_eq_true h, show true.toUInt8 = 1 from rfl, UInt8.mul_one]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.sub_le h), UInt8.toNat_sub_of_le _ _ h]
    have := UInt8.le_iff_toNat_le.mp h
    omega
  · have h' : ¬ c.toNat ≤ a.toNat := fun k => h (UInt8.le_iff_toNat_le.mpr k)
    rw [clamp, decide_eq_false h, show false.toUInt8 = 0 from rfl, UInt8.mul_zero, UInt8.sub_zero,
      clampTo, Buf.ite_neg h']

/-- A clamped channel is at most the bound. -/
theorem clamp_le (c a : UInt8) : (clamp c a).toNat ≤ a.toNat := by
  rw [clamp_eq]; exact clampTo_le c a

private theorem byte_le (c a : UInt8) (full : (a == 255) = true) : c.toNat ≤ a.toNat := by
  rw [eq_of_beq full]; exact Nat.le_of_lt_succ c.toNat_lt

/-- Read a clamped pixel with machine offsets. An opaque pixel is not clamped: no byte is above
its alpha. -/
@[inline] def read (b : ByteArray) (o : USize) (h : Fits b o) : Rgba :=
  let a := load b o 3 (by omega)
  let r := load b o 0 (by omega)
  let g := load b o 1 (by omega)
  let l := load b o 2 (by omega)
  if e : a == 255 then ⟨r, g, l, a, byte_le _ _ e, byte_le _ _ e, byte_le _ _ e⟩
  else ⟨clamp r a, clamp g a, clamp l a, a, clamp_le _ _, clamp_le _ _, clamp_le _ _⟩

/-- The machine read is the reference read. -/
theorem read_eq (b : ByteArray) (o : USize) (h : Fits b o) : read b o h = pixel b o.toNat := by
  unfold read
  dsimp only
  split
  · rename_i e
    simp only [load_eq] at e
    simp only [load_eq, pixel, clampTo_of_le (byte_le _ _ e)]
  · simp only [load_eq, pixel, clamp_eq]

/-- Store the four channels of a pixel. The size of the buffer does not change. -/
@[inline] def write (b : ByteArray) (o : USize) (c : Rgba) (h : Fits b o) :
    {t : ByteArray // t.size = b.size} :=
  let b1 := store b o 0 c.r (by omega)
  let b2 := store b1 o 1 c.g (by simp only [b1, size_store]; omega)
  let b3 := store b2 o 2 c.b (by simp only [b2, b1, size_store]; omega)
  ⟨store b3 o 3 c.a (by simp only [b3, b2, b1, size_store]; omega),
    by simp only [b3, b2, b1, size_store]⟩

/-- Four machine stores are the reference pixel write. -/
theorem write_eq (b : ByteArray) (o : USize) (c : Rgba) (h : Fits b o) :
    (write b o c h).val = Buf.wr4 b o.toNat c := by
  simp only [write, store_eq, Nat.add_zero, Buf.wr4]

/-- Blend a clear source: clamp the stored channels to alpha. -/
@[inline] def clear (b : ByteArray) (o : USize) (h : Fits b o) :
    {t : ByteArray // t.size = b.size} := write b o (read b o h) h

/-- `clear` is source-over with a transparent source. -/
theorem clear_eq (b : ByteArray) (o : USize) (h : Fits b o) :
    (clear b o h).val = Buf.wr4 b o.toNat (over₈ .transparent (pixel b o.toNat)) := by
  rw [clear, write_eq, read_eq, over₈_transparent _ _ rfl]

/-- Source-over of one pixel in place. An opaque source is stored without reading. -/
@[inline] def put (b : ByteArray) (o : USize) (c : Rgba) (h : Fits b o) :
    {t : ByteArray // t.size = b.size} :=
  if c.a == 255 then write b o c h
  else if c.a == 0 then clear b o h
  else write b o (Blend.packed c (read b o h)) h

/-- `put` is reference source-over for every colour and every destination bytes. -/
theorem put_eq (b : ByteArray) (o : USize) (c : Rgba) (h : Fits b o) :
    (put b o c h).val = Buf.wr4 b o.toNat (over₈ c (pixel b o.toNat)) := by
  unfold put
  split
  · rename_i a; rw [write_eq, over₈_opaque _ _ (eq_of_beq a)]
  split
  · rename_i a
    rw [clear_eq, over₈_transparent _ _ rfl, over₈_transparent _ _ (eq_of_beq a)]
  · rw [write_eq, read_eq, Blend.packed_eq]

/-- Apply `step` to every pixel from byte `o` up to `stop`. The source position `u` starts
anywhere and advances by `du`. -/
@[specialize] def loop
    (step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size})
    (du : UInt64) (stop o : USize) (u : UInt64) (b : ByteArray)
    (h : stop.toNat ≤ b.size ∧ b.size < USize.size)
    (aligned : (stop.toNat-o.toNat) % 4 = 0) : ByteArray :=
  if lt : o < stop then
    have lt' : o.toNat < stop.toNat := lt
    have advance := offset_add (o := o) (n := 4) (by omega)
    let t := step u b o (by omega)
    loop step du stop (o + (4 : Nat).toUSize) (u+du) t.val
      (by rw [t.property]; exact h) (by omega)
  else b
termination_by stop.toNat-o.toNat
decreasing_by omega

/-- The loop keeps the size of the buffer, whatever the step stores. -/
theorem size_loop
    (step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size})
    (du : UInt64) (stop o : USize) (u : UInt64) (b : ByteArray) (h) (aligned) :
    (loop step du stop o u b h aligned).size = b.size := by
  rw [loop]
  split
  · rename_i lt
    have lt' : o.toNat < stop.toNat := lt
    have advance := offset_add (o := o) (n := 4) (by omega)
    exact (size_loop ..).trans (step u b o (by omega)).property
  · rfl
termination_by stop.toNat-o.toNat
decreasing_by omega

/-- The loop is the fold of source-over writes along a row, when every step blends the
colour `src j` at column `j`. -/
theorem loop_eq
    {step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size}}
    {du : UInt64} {stop : USize} {w h y : Nat} (hy : y < h) (src : Nat → Rgba) (U : Nat → UInt64)
    (n x : Nat) (span : x+n ≤ w) (advance : ∀ j, x ≤ j → U (j+1) = U j + du)
    (correct : ∀ j, x ≤ j → j < x+n → ∀ b o hf, (step (U j) b o hf).val =
      Buf.wr4 b o.toNat (over₈ (src j) (pixel b o.toNat)))
    (o : USize) (pos : o.toNat = off w x y) (last : stop.toNat = o.toNat+4*n)
    (b : ByteArray) (sz : b.size = 4*w*h) (fits) (aligned) :
    (⟨w,h,loop step du stop o (U x) b fits aligned,(size_loop ..).trans sz⟩ : Surface) =
      Fold.range x (x+n) (⟨w,h,b,sz⟩ : Surface) fun s j =>
        s.set j y (over₈ (src j) (s.get j y)) := by
  induction n generalizing x o b with
  | zero =>
    have stopped : ¬ o < stop := by change ¬ o.toNat < stop.toNat; omega
    have e : loop step du stop o (U x) b fits aligned = b := by
      rw [loop, dite_eq_right stopped]
    simp only [e]
    rw [Fold.range_ge (by omega)]
  | succ n ih =>
    have adv := offset_add (o := o) (n := 4) (by omega)
    have go : o < stop := by change o.toNat < stop.toNat; omega
    have hf : Fits b o := by omega
    have size := (step (U x) b o hf).property
    have e : loop step du stop o (U x) b fits aligned =
        loop step du stop (o + (4 : Nat).toUSize) (U (x+1)) (step (U x) b o hf).val
          (by rw [size]; exact fits) (by omega) := by
      rw [loop, dite_eq_left go]
      simp only [advance x (Nat.le_refl x)]
    have eq := ih (x+1) (by omega) (fun j hj => advance j (by omega))
      (fun j lo hi => correct j (by omega) (by omega)) (o + (4 : Nat).toUSize)
      (by rw [adv, pos]; unfold off; omega) (by omega) (step (U x) b o hf).val
      (size.trans sz) (by rw [size]; exact fits) (by omega)
    simp only [e]
    rw [eq, Fold.range_lt (show x < x+(n+1) by omega), show x+1+n = x+(n+1) by omega]
    congr 1
    have inside : (⟨w,h,b,sz⟩ : Surface).InB x y := by simp only [InB]; omega
    have rd := pixel_eq ⟨w,h,b,sz⟩ x y inside
    simp only [Int.toNat_natCast] at rd
    unfold Surface.set
    rw [Buf.ite_pos inside]
    simp only [Int.toNat_natCast, correct x (Nat.le_refl x) (by omega), pos, rd]

/-- The span `lo … hi` lies in row `y` of a `w × h` buffer that the machine can address. -/
abbrev InRow (w h y lo hi : Nat) (b : ByteArray) : Prop :=
  lo ≤ hi ∧ hi ≤ w ∧ y < h ∧ b.size = 4*w*h ∧ b.size < USize.size

private theorem offset_word {w h y lo hi x : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (hx : x ≤ hi) : (off w x y).toUSize.toNat = off w x y ∧ off w x y ≤ b.size := by
  have bound := off_add_le (w := w) (x := x) (n := 0) (by have := ok.2.1; omega) ok.2.2.1
  have := ok.2.2.2
  exact ⟨by rw [Nat.toUSize, USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show _ < USize.size by omega)], by omega⟩

/-- Run a pixel step over columns `lo … hi` of row `y`. -/
@[inline] def span
    (step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size})
    (u du : UInt64) (w h y lo hi : Nat) (b : ByteArray) (ok : InRow w h y lo hi b) : ByteArray :=
  loop step du (off w hi y).toUSize (off w lo y).toUSize u b
    (by rw [(offset_word ok (Nat.le_refl _)).1]
        exact ⟨(offset_word ok (Nat.le_refl _)).2,ok.2.2.2.2⟩)
    (by rw [(offset_word ok (Nat.le_refl _)).1, (offset_word ok ok.1).1]; unfold off; omega)

/-- `span` keeps the size of the buffer. -/
theorem size_span
    (step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size})
    (u du : UInt64) (w h y lo hi : Nat) (b : ByteArray) (ok : InRow w h y lo hi b) :
    (span step u du w h y lo hi b ok).size = b.size := size_loop ..

/-- A correct step makes `span` the reference fold over its columns. -/
theorem span_eq
    {step : UInt64 → (b : ByteArray) → (o : USize) → Fits b o →
      {t : ByteArray // t.size = b.size}}
    {du : UInt64} {w h y lo hi : Nat} {b : ByteArray} (ok : InRow w h y lo hi b)
    (src : Nat → Rgba) (U : Nat → UInt64) (advance : ∀ j, lo ≤ j → U (j+1) = U j + du)
    (correct : ∀ j, lo ≤ j → j < hi → ∀ b o hf, (step (U j) b o hf).val =
      Buf.wr4 b o.toNat (over₈ (src j) (pixel b o.toNat))) :
    (⟨w,h,span step (U lo) du w h y lo hi b ok,(size_span ..).trans ok.2.2.2.1⟩ : Surface) =
      Fold.range lo hi (⟨w,h,b,ok.2.2.2.1⟩ : Surface) fun s j =>
        s.set j y (over₈ (src j) (s.get j y)) := by
  have le := ok.1
  have e : lo+(hi-lo) = hi := by omega
  have r := loop_eq (stop := (off w hi y).toUSize) ok.2.2.1 src U (hi-lo) lo (by have := ok.2.1; omega) advance
    (by rw [e]; exact correct) (off w lo y).toUSize (offset_word ok le).1
    (by rw [(offset_word ok (Nat.le_refl _)).1, (offset_word ok le).1]; unfold off; omega)
    b ok.2.2.2.1 ⟨by rw [(offset_word ok (Nat.le_refl _)).1]
                     exact (offset_word ok (Nat.le_refl _)).2,ok.2.2.2.2⟩
    (by rw [(offset_word ok (Nat.le_refl _)).1, (offset_word ok le).1]; unfold off; omega)
  rw [e] at r
  exact r

/-- Folds with equal steps on the visited indices are equal. -/
theorem range_congr {β : Type} {lo hi : Nat} {f g : β → Nat → β}
    (same : ∀ b i, lo ≤ i → i < hi → f b i = g b i) (init : β) :
    Fold.range lo hi init f = Fold.range lo hi init g := by
  by_cases lt : lo < hi
  · rw [Fold.range_lt lt, Fold.range_lt lt, same _ _ (Nat.le_refl _) lt]
    exact range_congr (fun b i h => same b i (by omega)) _
  · rw [Fold.range_ge (by omega), Fold.range_ge (by omega)]
termination_by hi-lo

/-- Two adjacent folds are one fold. -/
theorem range_append {β : Type} {lo mid hi : Nat} (a : lo ≤ mid) (b : mid ≤ hi)
    (f : β → Nat → β) (init : β) :
    Fold.range mid hi (Fold.range lo mid init f) f = Fold.range lo hi init f := by
  by_cases lt : lo < mid
  · rw [Fold.range_lt lt, Fold.range_lt (show lo < hi by omega)]
    exact range_append (by omega) b f _
  · rw [Fold.range_ge (hi := mid) (by omega), show lo = mid by omega]
termination_by mid-lo

/-- Inside a rectangle the clipped reference step is a plain pixel write. -/
theorem mapPixel_inside {r : IRect} {f : Px → Rgba → Rgba} {x y : Int} (s : Surface)
    (inside : r.contains ⟨x,y⟩) :
    mapPixel (.ofRect r) f x y s = s.set x y (f (x,y) (s.get x y)) := by
  unfold mapPixel
  rw [Buf.ite_pos ((GRegion.contains_ofRect ..).mpr inside)]

/-! ## The mask -/

/-- One coverage byte at a machine index, `0` past the end. -/
@[inline] private def cover (m : ByteArray) (u : UInt64) : UInt8 :=
  if h : u.toUSize < m.usize then
    m.uget u.toUSize (Nat.lt_of_lt_of_le (show u.toUSize.toNat < m.usize.toNat from h)
      (by simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_le ..))
  else 0

private theorem cover_eq (m : ByteArray) (u : UInt64) (hu : u.toNat < m.size)
    (cap : m.size < USize.size) : cover m u = Buf.rd m u.toNat := by
  have e : u.toUSize.toNat = u.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by unfold USize.size at cap; omega)
  have lt : u.toUSize < m.usize := by
    change u.toUSize.toNat < m.usize.toNat
    rw [e, ByteArray.usize, Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt cap]
    exact hu
  rw [cover, dite_eq_left lt, uget_eq, e]

/-- One channel times coverage, rounded once, on machine words. -/
@[inline] private def scaleChan (c k : UInt8) : UInt8 :=
  (div255Fast (c.toUInt32 * k.toUInt32)).toUInt8

private theorem scaleChan_eq (c k : UInt8) : scaleChan c k = Rgba.premulChan c k := by
  have hm : c.toNat * k.toNat ≤ 65025 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ c.toNat_lt) (Nat.le_of_lt_succ k.toNat_lt)
  have hx : (c.toUInt32 * k.toUInt32).toNat = c.toNat * k.toNat := by
    simp only [UInt32.toNat_mul, UInt8.toNat_toUInt32]; omega
  apply UInt8.toNat_inj.mp
  rw [scaleChan, UInt32.toNat_toUInt8, div255Fast_eq _ (by omega), hx, ← Rgba.premulChan_toNat]
  exact Nat.mod_eq_of_lt (Rgba.premulChan c k).toNat_lt

/-- `Rgba.modulate` on machine words. -/
@[inline] def scale (c : Rgba) (k : UInt8) : Rgba :=
  ⟨scaleChan c.r k, scaleChan c.g k, scaleChan c.b k, scaleChan c.a k,
    by simp only [scaleChan_eq]; exact (c.modulate k).r_le,
    by simp only [scaleChan_eq]; exact (c.modulate k).g_le,
    by simp only [scaleChan_eq]; exact (c.modulate k).b_le⟩

/-- The machine product is the reference product. -/
theorem scale_eq (c : Rgba) (k : UInt8) : scale c k = c.modulate k := by
  simp only [scale, scaleChan_eq, Rgba.modulate]

@[inline] private def step (m : ByteArray) (c : Rgba) (u : UInt64) (b : ByteArray) (o : USize)
    (h : Fits b o) : {t : ByteArray // t.size = b.size} :=
  let k := cover m u
  if k == 0 then clear b o h else if k == 255 then put b o c h else put b o (scale c k) h

private theorem step_eq (m : ByteArray) (c : Rgba) (u : UInt64) (hu : u.toNat < m.size)
    (cap : m.size < USize.size) (b : ByteArray) (o : USize) (h : Fits b o) :
    (step m c u b o h).val =
      Buf.wr4 b o.toNat (over₈ (c.modulate (Buf.rd m u.toNat)) (pixel b o.toNat)) := by
  unfold step
  rw [cover_eq m u hu cap]
  dsimp only
  split
  · rename_i k; rw [eq_of_beq k, Rgba.modulate_zero, clear_eq]
  split
  · rename_i k; rw [eq_of_beq k, Rgba.modulate_full, put_eq]
  · rw [put_eq, scale_eq]

/-- Coverage of a `w × h` window at `(x0, y0)`, stored in a buffer that can be larger than the
window. Row `j` of the window starts at byte `offset + j*stride`. -/
structure Cover where
  /-- Left column of the window. -/
  x0 : Int
  /-- Top row of the window. -/
  y0 : Int
  /-- Columns of the window. -/
  w : Nat
  /-- Rows of the window. -/
  h : Nat
  /-- The storage. Bytes outside the window have no meaning. -/
  data : ByteArray
  /-- Index of the first byte of the window. -/
  offset : Nat
  /-- Distance between the starts of two rows. -/
  stride : Nat

namespace Cover

/-- Index of column `x` in row `y`. -/
def index (k : Cover) (y x : Nat) : Nat :=
  k.offset + (y-k.y0).toNat*k.stride + (x-k.x0).toNat

/-- Coverage at a pixel: `0` outside the window and past the end of the storage. -/
def get (k : Cover) (x y : Int) : UInt8 :=
  if (⟨k.x0,k.y0,k.x0+k.w,k.y0+k.h⟩ : IRect).contains ⟨x,y⟩ then
    Buf.rd k.data (k.offset + (y-k.y0).toNat*k.stride + (x-k.x0).toNat)
  else 0

/-- A mask whose rows are moved up by `up`, without copying. -/
def ofMask (m : Mask) (up : Nat := 0) : Cover := ⟨m.x0,m.y0-up,m.w,m.h,m.data,0,m.w⟩

/-- A moved mask reads the mask `up` rows further down. -/
theorem get_ofMask (m : Mask) (up : Nat) (x y : Int) :
    (ofMask m up).get x y = m.get x (y+up) := by
  have e : y-(m.y0-up) = y+up-m.y0 := by omega
  have same : (⟨m.x0,m.y0-up,m.x0+m.w,m.y0-up+m.h⟩ : IRect).contains ⟨x,y⟩ ↔
      m.bounds.contains ⟨x,y+up⟩ := by
    simp only [Mask.bounds, GRect.contains]; omega
  simp only [get, ofMask, Mask.get, Nat.zero_add, e, same]

/-- The unmoved mask. -/
theorem get_ofMask_zero (m : Mask) (x y : Int) : (ofMask m).get x y = m.get x y := by
  rw [get_ofMask]; simp

end Cover

/-- The reference fold of one row. A separate function, so that a fast row builds none of
its closures. -/
@[noinline] private def slowRow (r : IRect) (m : Cover) (c : Rgba) (lo hi : Nat) (s : Surface)
    (y : Nat) : Surface :=
  Fold.range lo hi s fun t x =>
    mapPixel (.ofRect r) (fun p d => over₈ (c.modulate (m.get p.1 p.2)) d) x y t

/-- Blend row `y`, columns `lo … hi`. The tests on the rectangle, the window, the storage and
the address range run once per row. -/
private def row (r : IRect) (m : Cover) (c : Rgba) (lo hi : Nat) (s : Surface) (y : Nat) :
    Surface :=
  if ok : (lo ≤ hi ∧ hi ≤ s.w ∧ y < s.h ∧ s.bytes.size < USize.size) ∧
      (r.x0 ≤ lo ∧ hi ≤ r.x1 ∧ r.y0 ≤ y ∧ y < r.y1) ∧
      (m.x0 ≤ lo ∧ hi ≤ m.x0+m.w ∧ m.y0 ≤ y ∧ y < m.y0+m.h) ∧
      m.index y lo + (hi-lo) ≤ m.data.size ∧ m.data.size < USize.size then
    have fits : InRow s.w s.h y lo hi s.bytes :=
      ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,s.size_eq,ok.1.2.2.2⟩
    ⟨s.w,s.h,span (step m.data c) (UInt64.ofNat (m.index y lo)) 1 s.w s.h y lo hi s.bytes fits,
      (size_span ..).trans s.size_eq⟩
  else slowRow r m c lo hi s y

private theorem row_eq (r : IRect) (m : Cover) (c : Rgba) (lo hi : Nat) (s : Surface) (y : Nat) :
    row r m c lo hi s y = Fold.range lo hi s fun t x =>
      mapPixel (.ofRect r) (fun p d => over₈ (c.modulate (m.get p.1 p.2)) d) x y t := by
  unfold row
  split
  · rename_i ok
    obtain ⟨⟨le,hw,hh,cap⟩,⟨rx0,rx1,ry0,ry1⟩,⟨mx0,mx1,my0,my1⟩,room,mcap⟩ := ok
    refine (span_eq ⟨le,hw,hh,s.size_eq,cap⟩ (fun x => c.modulate (m.get x y))
      (fun x => UInt64.ofNat (m.index y x)) ?_ ?_).trans ?_
    rotate_left 2
    · apply range_congr
      intro t x lx xh
      have inside : r.contains ⟨x,y⟩ := by simp only [GRect.contains]; omega
      rw [mapPixel_inside t inside]
    · intro j lj
      have e : m.index y (j+1) = m.index y j + 1 := by unfold Cover.index; omega
      simp only [e, UInt64.ofNat_add, UInt64.ofNat_one]
    · intro j lj jh b o hf
      have inside : (⟨m.x0,m.y0,m.x0+m.w,m.y0+m.h⟩ : IRect).contains ⟨j,y⟩ := by
        simp only [GRect.contains]; omega
      have lt : m.index y j < m.data.size := by unfold Cover.index at room ⊢; omega
      have e : (UInt64.ofNat (m.index y j)).toNat = m.index y j :=
        UInt64.toNat_ofNat_of_lt' (by have := USize.size_le; unfold UInt64.size; omega)
      rw [step_eq m.data c _ (by rw [e]; exact lt) mcap, e, Cover.get, Buf.ite_pos inside,
        Cover.index]
  · rfl

/-- Blend the colour `c` through the coverage `m` into the rectangle `r`, in place when `s` is
unshared. -/
def rowsIn (s : Surface) (r : IRect) (m : Cover) (c : Rgba) : Surface :=
  let b := (GRegion.ofRect r).bounds
  Fold.range (clipLo b.y0 s.h) (clipHi b.y0 b.y1 s.h) s
    (row r m c (clipLo b.x0 s.w) (clipHi b.x0 b.x1 s.w))

/-- P-1, R-6. The rows are the reference, for every window, storage, offset, stride, colour,
rectangle and destination, also one that is not premultiplied. -/
theorem rowsIn_eq (s : Surface) (r : IRect) (m : Cover) (c : Rgba) :
    rowsIn s r m c =
      s.mapRegion (.ofRect r) fun p d => over₈ (c.modulate (m.get p.1 p.2)) d := by
  unfold rowsIn Surface.mapRegion
  dsimp only
  congr 1
  funext t y
  exact row_eq ..

/-- Blend the colour `c` through the mask `m` into the rectangle `r`, in place when `s` is
unshared. -/
def rows (s : Surface) (r : IRect) (m : Mask) (c : Rgba) : Surface :=
  rowsIn s r (.ofMask m) c

/-- P-1, R-6. The masked rows are the reference, for every mask, colour, rectangle and
destination, also one that is not premultiplied. -/
theorem rows_eq (s : Surface) (r : IRect) (m : Mask) (c : Rgba) :
    rows s r m c =
      s.mapRegion (.ofRect r) fun p d => over₈ (c.modulate (m.get p.1 p.2)) d := by
  rw [rows, rowsIn_eq]
  simp only [Cover.get_ofMask_zero]

end LeanGtk.SolidRow
