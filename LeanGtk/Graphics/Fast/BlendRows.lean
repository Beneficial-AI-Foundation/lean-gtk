import LeanGtk.Graphics.Fast.Blend
import LeanGtk.Graphics.Render

/-!
# In-place source-over rows (Plan.md §4.3 R-6, §4.12 P-1, §8.4)

Visit the reference clip's bounding box and test membership once per pixel.
The inner loop consumes its destination and advances one USize byte offset
by four. Each row checks addressability once. All four channels use proven
bounds. A destination that does not fit uses the ordinary Surface operations.
Even transparent sources must canonicalize non-premultiplied input bytes.
-/

namespace LeanGtk.Blend
open Surface

private theorem offset_add {o : USize} {n : Nat} (fits : o.toNat + n < USize.size) :
    (o + n.toUSize).toNat = o.toNat + n := by
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < USize.size by omega), Nat.mod_eq_of_lt fits]

@[inline] private def load (b : ByteArray) (o : USize) (n : Nat)
    (valid : o.toNat + n < b.size) (cap : b.size < USize.size) : UInt8 :=
  b.uget (o + n.toUSize) (by rw [offset_add (by omega)]; exact valid)

private theorem load_eq (b : ByteArray) (o : USize) (n : Nat) (valid cap) :
    load b o n valid cap = Buf.rd b (o.toNat+n) := by
  unfold load Buf.rd
  rw [dite_eq_left valid]
  have eq : ∀ (i : USize) (h : i.toNat < b.size), b.uget i h = b[i.toNat] :=
    by intros; cases b; rfl
  simp only [eq, offset_add (show o.toNat+n < USize.size by omega)]

@[inline] private def store (b : ByteArray) (o : USize) (n : Nat) (v : UInt8)
    (valid : o.toNat + n < b.size) (cap : b.size < USize.size) : ByteArray :=
  b.uset (o + n.toUSize) v (by rw [offset_add (by omega)]; exact valid)

private theorem store_eq (b : ByteArray) (o : USize) (n : Nat) (v : UInt8) (valid cap) :
    store b o n v valid cap = Buf.wr b (o.toNat+n) v := by
  unfold store Buf.wr
  rw [dite_eq_left valid]
  have eq : ∀ (i : USize) (h : i.toNat < b.size), b.uset i v h = b.set i.toNat v h :=
    by intros; cases b; rfl
  simp only [eq, offset_add (show o.toNat+n < USize.size by omega)]

@[inline] private def read (b : ByteArray) (o : USize) (valid : o.toNat+4 ≤ b.size)
    (cap : b.size < USize.size) : Rgba :=
  let a := load b o 3 (by omega) cap
  ⟨clampTo (load b o 0 (by omega) cap) a, clampTo (load b o 1 (by omega) cap) a,
    clampTo (load b o 2 (by omega) cap) a, a, clampTo_le _ _, clampTo_le _ _, clampTo_le _ _⟩

@[inline] private def write (b : ByteArray) (o : USize) (c : Rgba)
    (valid : o.toNat+4 ≤ b.size) (cap : b.size < USize.size) : ByteArray :=
  let r := store b o 0 c.r (by omega) cap
  have hr : r.size = b.size := by simp [r, store_eq]
  let g := store r o 1 c.g (by omega) (by omega)
  have hg : g.size = b.size := by simp [g, store_eq, hr]
  let t := store g o 2 c.b (by omega) (by omega)
  have ht : t.size = b.size := by simp [t, store_eq, hg]
  store t o 3 c.a (by omega) (by omega)

private theorem write_eq (b : ByteArray) (o : USize) (c : Rgba) (valid cap) :
    write b o c valid cap = Buf.wr4 b o.toNat c := by
  simp only [write, store_eq, Nat.add_zero, Buf.wr4]

private theorem read_eq (s : Surface) (x y : Nat) (inside : s.InB x y)
    (o : USize) (pos : o.toNat = off s.w x y) (valid cap) :
    read s.bytes o valid cap = s.get x y := by
  simp only [read, load_eq, pos, Surface.get, chanAt_of_inB inside, Int.toNat_natCast]

@[inline] private def step (clip : IRegion) (src : Px → Rgba) (x y : Nat)
    (b : ByteArray) (o : USize) (valid : o.toNat+4 ≤ b.size) (cap : b.size < USize.size) :
    ByteArray :=
  if clip.contains ⟨x,y⟩ then
    let c := src (x,y)
    let out := if c.a == 255 then c else over c (read b o valid cap)
    write b o out valid cap
  else b

private theorem step_size (clip : IRegion) (src : Px → Rgba) (x y : Nat)
    (b : ByteArray) (o : USize) (valid cap) :
    (step clip src x y b o valid cap).size = b.size := by
  unfold step
  split <;> simp [write_eq]

private theorem step_eq (clip : IRegion) (src : Px → Rgba) (x y w h : Nat)
    (b : ByteArray) (sz : b.size = 4*w*h) (hx : x < w) (hy : y < h)
    (o : USize) (pos : o.toNat = off w x y) (valid cap) :
    (⟨w,h,step clip src x y b o valid cap, (step_size ..).trans sz⟩ : Surface) =
      mapPixel clip (fun p d => over₈ (src p) d) x y ⟨w,h,b,sz⟩ := by
  let s : Surface := ⟨w,h,b,sz⟩
  have inside : s.InB x y := by simp [InB, s, hx, hy]
  have rd : read b o valid cap = s.get x y := read_eq s x y inside o pos _ _
  have blend (c : Rgba) :
      (if c.a == 255 then c else over c (read b o valid cap)) = over₈ c (s.get x y) := by
    rw [rd, over_eq]
    split
    · rename_i ha; exact (over₈_opaque c _ (eq_of_beq ha)).symm
    · rfl
  unfold step mapPixel
  split
  · simp only [write_eq, blend, pos]
    unfold Surface.set
    rw [Buf.ite_pos inside]
    simp only [Int.toNat_natCast]
    rfl
  · rfl

private def loop (clip : IRegion) (src : Px → Rgba) (w h y : Nat)
    (hy : y < h) (cap : 4*w*h < USize.size)
    (n x : Nat) (span : x+n ≤ w) (o : USize) (pos : o.toNat = off w x y)
    (b : ByteArray) (sz : b.size = 4*w*h) : Surface :=
  match n with
  | 0 => ⟨w,h,b,sz⟩
  | n+1 =>
    have valid : o.toNat+4 ≤ b.size := by
      rw [sz, pos]; exact off_add_le (n := 1) (by omega) hy
    have next : (o + (4 : Nat).toUSize).toNat = off w (x+1) y := by
      rw [offset_add (by omega), pos]; unfold off; omega
    loop clip src w h y hy cap n (x+1) (by omega) _ next
      (step clip src x y b o valid (by omega)) ((step_size ..).trans sz)

private theorem loop_eq (clip : IRegion) (src : Px → Rgba) (w h y : Nat)
    (hy : y < h) (cap : 4*w*h < USize.size)
    (n x : Nat) (span : x+n ≤ w) (o : USize) (pos : o.toNat = off w x y)
    (b : ByteArray) (sz : b.size = 4*w*h) :
    loop clip src w h y hy cap n x span o pos b sz =
      Fold.range x (x+n) (⟨w,h,b,sz⟩ : Surface) fun s j =>
        mapPixel clip (fun p d => over₈ (src p) d) j y s := by
  induction n generalizing x o b with
  | zero => rw [loop, Fold.range_ge (by omega)]
  | succ n ih =>
    rw [loop, ih, step_eq clip src x y w h b sz (by omega) hy o pos,
      Fold.range_lt (show x < x + n.succ by omega), show x+1+n = x+n.succ by omega]

private def row (clip : IRegion) (src : Px → Rgba) (lo hi : Nat) (s : Surface) (y : Nat) :
    Surface :=
  if ok : lo ≤ hi ∧ hi ≤ s.w ∧ y < s.h ∧ s.bytes.size < USize.size then
    have atStart : off s.w lo y < USize.size := by
      have bound := off_add_le (x := lo) (n := 0) (by omega : lo+0 ≤ s.w) ok.2.2.1
      have := s.size_eq
      omega
    loop clip src s.w s.h y ok.2.2.1 (by rw [← s.size_eq]; exact ok.2.2.2)
      (hi-lo) lo (by omega) (off s.w lo y).toUSize
      (by rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt atStart]) s.bytes s.size_eq
  else
    Fold.range lo hi s fun t x => mapPixel clip (fun p d => over₈ (src p) d) x y t

private theorem row_eq (clip : IRegion) (src : Px → Rgba) (lo hi : Nat) (s : Surface) (y : Nat) :
    row clip src lo hi s y =
      Fold.range lo hi s fun t x => mapPixel clip (fun p d => over₈ (src p) d) x y t := by
  unfold row
  split
  · rw [loop_eq, show lo+(hi-lo) = hi by omega]
  · rfl

/-- Blend a device-coordinate source through any clip using the existing surface semantics. -/
def rowsRef (s : Surface) (clip : IRegion) (src : Px → Rgba) : Surface :=
  s.mapRegion clip fun p d => over₈ (src p) d

/-- Blend clipped source-over rows, threading the destination through the inner loop. -/
def rows (s : Surface) (clip : IRegion) (src : Px → Rgba) : Surface :=
  let r := clip.bounds
  Fold.range (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) s
    (row clip src (clipLo r.x0 s.w) (clipHi r.x0 r.x1 s.w))

/-- The entire output surface agrees with the reference, including raw bytes outside the clip. -/
theorem rows_eq (s : Surface) (clip : IRegion) (src : Px → Rgba) :
    rows s clip src = rowsRef s clip src := by
  unfold rows rowsRef Surface.mapRegion
  dsimp only
  congr 1
  funext t y
  exact row_eq ..

end LeanGtk.Blend
