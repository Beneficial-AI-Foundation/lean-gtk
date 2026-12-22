import LeanGtk.Graphics.Render

/-! # Bulk constant RGBA fills (Plan.md §4.3 R-1, §8.4 P-1)

Double a one-pixel seed to the required row width, taking only the
remaining prefix on the final step. Share that row as the source of one
bulk copy per output row. All writes replace raw RGBA bytes, so these
operations apply equally to opaque and translucent backgrounds.
-/

namespace LeanGtk.FastSolid
open Surface

private def Solid (c : Rgba) (n : Nat) (b : ByteArray) : Prop :=
  b.size = 4*n ∧ ∀ j (hj : j < b.size), b[j] = c.chan (j%4)

@[inline] private def append (dst src : ByteArray) (n : Nat) :=
  src.copySlice 0 dst dst.size (4*n)

private theorem append_solid {c : Rgba} {a b : ByteArray} {m n k : Nat}
    (ha : Solid c m a) (hb : Solid c n b) (hk : k ≤ n) :
    Solid c (m+k) (append a b k) := by
  have eq : append a b k = a ++ b.extract 0 (4*k) := by
    rw [append, ByteArray.copySlice_eq_append]
    have : a.data.size = a.size := rfl
    simp [this]
  rw [eq]
  obtain ⟨sa, ra⟩ := ha
  obtain ⟨sb, rb⟩ := hb
  have sz : (a ++ b.extract 0 (4*k)).size = 4*(m+k) := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  refine ⟨sz, fun j hj => ?_⟩
  by_cases h : j < a.size
  · rw [ByteArray.getElem_append_left h, ra]
  · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract, rb]
    congr 1; omega

private def seed (c : Rgba) : ByteArray :=
  ((((ByteArray.emptyWithCapacity 4).push c.r).push c.g).push c.b).push c.a

private theorem seed_solid (c : Rgba) : Solid c 1 (seed c) := by
  have hs : (seed c).size = 4 := rfl
  refine ⟨hs, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private def grow (rest n : Nat) (b : ByteArray) : ByteArray :=
  if rest = 0 ∨ n = 0 then b else
  let count := min rest n
  grow (rest-count) (n+count) (append b b count)
termination_by rest
decreasing_by omega

private theorem grow_solid {n : Nat} {b : ByteArray} {c : Rgba}
    (rest : Nat) (hn : 0 < n) (hb : Solid c n b) :
    Solid c (n+rest) (grow rest n b) := by
  rw [grow]
  split
  · rw [show rest = 0 by omega, Nat.add_zero]; exact hb
  · have next := grow_solid (rest - min rest n) (by omega : 0 < n+min rest n)
      (append_solid hb hb (Nat.min_le_right ..))
    rwa [show n+min rest n + (rest-min rest n) = n+rest by omega] at next
termination_by rest
decreasing_by omega

/-- A packed row for a span of any length. -/
def row (w : Nat) (c : Rgba) : ByteArray :=
  if w = 0 then .empty else grow (w-1) 1 (seed c)

private theorem row_solid (w : Nat) (c : Rgba) : Solid c w (row w c) := by
  unfold row
  split
  · subst w; simp [Solid]
  · have h := grow_solid (w-1) (by decide) (seed_solid c)
    rwa [show 1+(w-1) = w by omega] at h

private theorem Solid.read {c : Rgba} {n : Nat} {b : ByteArray}
    (h : Solid c n b) (j : Nat) (hj : j < 4*n) :
    Buf.rd b j = c.chan (j%4) := by
  have lt : j < b.size := h.1.symm ▸ hj
  simp only [Buf.rd, lt, dite_true, h.2]

/-- The row has exactly four bytes per pixel and stores the colour in RGBA order. -/
theorem row_spec (w : Nat) (c : Rgba) :
    (row w c).size = 4*w ∧ ∀ j, j < 4*w → Buf.rd (row w c) j = c.chan (j%4) :=
  ⟨(row_solid w c).1, (row_solid w c).read⟩

private def bytes (w h : Nat) (c : Rgba) : ByteArray :=
  if w = 0 ∨ h = 0 then .empty else
  let src := row w c
  Fold.range 0 h (ByteArray.emptyWithCapacity (4*w*h)) fun b _ => append b src w

private theorem bytes_solid (w h : Nat) (c : Rgba) : Solid c (h*w) (bytes w h c) := by
  unfold bytes
  split
  · rename_i empty
    rcases empty with rfl | rfl <;> simp [Solid]
  · apply Fold.range_induction (fun i b => Solid c (i*w) b) (Nat.zero_le h)
    · change Solid c (0*w) ByteArray.empty; simp [Solid]
    · intro i b _ _ hb
      rw [Nat.succ_mul]
      exact append_solid hb (row_solid w c) (Nat.le_refl _)

/-- Construct a fresh constant surface in a single preallocated destination. -/
def image (w h : Nat) (c : Rgba) : Image :=
  ⟨w,h,bytes w h c,by rw [(bytes_solid w h c).1, Nat.mul_comm h, ← Nat.mul_assoc]⟩

/-- The full buffer agrees with the constant image generator byte for byte. -/
theorem image_eq (w h : Nat) (c : Rgba) :
    image w h c = Image.ofFn w h (fun _ _ => c) := by
  refine Surface.ext_chanAt (by rfl) (by rfl) ?_
  intro x y k hk
  by_cases hb : (image w h c).InB x y
  · have ⟨hx0,hx,hy0,hy⟩ : 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h := hb
    change x < (w : Int) at hx
    change y < (h : Int) at hy
    rw [chanAt_of_inB hb]
    have lt := off_add_le (w := w) (h := h) (x := x.toNat) (y := y.toNat)
      (n := 1) (by omega) (by omega)
    rw [Nat.mul_assoc, Nat.mul_comm w h] at lt
    change Buf.rd (bytes w h c) (off w x.toNat y.toNat + k) = _
    rw [(bytes_solid w h c).read _ (by omega), show (off w x.toNat y.toNat + k)%4 = k by
      unfold off; omega]
    symm
    rw [← Int.toNat_of_nonneg hx0, ← Int.toNat_of_nonneg hy0]
    exact Image.chanAt_ofFn _ (by omega) (by omega) hk
  · rw [chanAt_of_not_inB hb, chanAt_of_not_inB (s := Image.ofFn w h (fun _ _ => c)) hb]

private def paint (w x0 x1 y0 y1 : Nat) (c : Rgba) (b : ByteArray) : ByteArray :=
  if x0 < x1 ∧ y0 < y1 then
    let src := row (x1-x0) c
    Fold.range y0 y1 b fun dst y =>
      src.copySlice 0 dst (off w x0 y) (4*(x1-x0))
  else b

private theorem paint_spec {w h x0 x1 y0 y1 : Nat} (c : Rgba) {b : ByteArray}
    (hs : b.size = 4*w*h) (hx1 : x1 ≤ w) (hy1 : y1 ≤ h) :
    (paint w x0 x1 y0 y1 c b).size = 4*w*h ∧
    ∀ x y k, x < w → y < h → k < 4 →
      Buf.rd (paint w x0 x1 y0 y1 c b) (off w x y+k) =
        if x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1 then c.chan k else Buf.rd b (off w x y+k) := by
  unfold paint
  split
  · rename_i nonempty
    obtain ⟨size,read⟩ := row_spec (x1-x0) c
    apply Fold.range_induction (fun i dst => dst.size = 4*w*h ∧
      ∀ x y k, x < w → y < h → k < 4 →
        Buf.rd dst (off w x y+k) =
          if x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < i then c.chan k else Buf.rd b (off w x y+k))
      (Nat.le_of_lt nonempty.2)
    · exact ⟨hs,fun _ _ _ _ _ _ => (Buf.ite_neg (by omega)).symm⟩
    · intro i dst lo hi inv
      have fits : off w x0 i + 4*(x1-x0) ≤ dst.size := by
        rw [inv.1]
        exact off_add_le (by omega) (by omega)
      refine ⟨(Buf.size_copySlice _ _ _ _ _ fits).trans inv.1, fun x y k hx hy hk => ?_⟩
      rw [Buf.rd_copySlice _ _ _ _ _ (by omega) fits, inv.2 _ _ _ hx hy hk]
      have window := off_window (x0 := x0) (y := i) (yN := y) hx1 hx hk
      by_cases inside : y = i ∧ x0 ≤ x ∧ x < x1
      · rw [Buf.ite_pos (window.mpr inside), Buf.ite_pos (by omega)]
        have := window.mpr inside
        rw [read _ (by omega)]
        congr 1
        unfold off at *
        omega
      · rw [Buf.ite_neg (fun overlap => inside (window.mp overlap))]
        by_cases prior : x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < i
        · rw [Buf.ite_pos prior, Buf.ite_pos (by omega)]
        · rw [Buf.ite_neg prior, Buf.ite_neg (by omega)]
  · exact ⟨hs,fun _ _ _ _ _ _ => (Buf.ite_neg (by omega)).symm⟩

/-- Replace a clipped rectangle from one shared row. Empty or inverted
rectangles leave the original storage untouched. -/
def fillRect (s : Surface) (r : IRect) (c : Rgba) : Surface :=
  match s with
  | ⟨w,h,b,hs⟩ =>
    ⟨w,h,paint w (clipLo r.x0 w) (clipHi r.x0 r.x1 w)
      (clipLo r.y0 h) (clipHi r.y0 r.y1 h) c b,
      (paint_spec c hs (by unfold clipHi clipLo; omega) (by unfold clipHi clipLo; omega)).1⟩

/-- Exact equality includes every unmodified byte, even on noncanonical inputs. -/
theorem fillRect_eq : fillRect = Surface.fillRect := by
  funext s r c
  obtain ⟨w,h,b,hs⟩ := s
  refine Surface.ext_chanAt (by rfl) (by rfl) ?_
  intro x y k hk
  let s : Surface := ⟨w,h,b,hs⟩
  by_cases inside : 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h
  · rw [chanAt_of_inB (s := fillRect s r c) (x := x) (y := y) inside,
      chanAt_of_inB (s := s.fillRect r c) (x := x) (y := y) inside]
    let x0 := clipLo r.x0 w
    let x1 := clipHi r.x0 r.x1 w
    let y0 := clipLo r.y0 h
    let y1 := clipHi r.y0 r.y1 h
    have xb : x1 ≤ w := by unfold x1 clipHi clipLo; omega
    have yb : y1 ≤ h := by unfold y1 clipHi clipLo; omega
    have hx : x.toNat < w := by omega
    have hy : y.toNat < h := by omega
    exact ((paint_spec (x0 := x0) (y0 := y0) c hs xb yb).2 _ _ _ hx hy hk).trans
      ((fillLoop_spec c hs (by unfold x0 x1 clipHi; omega) xb
        (by unfold y0 y1 clipHi; omega) yb).2 _ _ _ hx hy hk).symm
  · rw [chanAt_of_not_inB (s := fillRect s r c) (x := x) (y := y) inside,
      chanAt_of_not_inB (s := s.fillRect r c) (x := x) (y := y) inside]

end LeanGtk.FastSolid
