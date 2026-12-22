import LeanGtk.Graphics.Surface

/-!
# Coverage masks (Plan.md §3.5, §4.3 R-7; task 2.2)

A `Mask` is a `w × h` grid of coverage bytes (`0 … 255`) for the device pixels
`[x0, x0 + w) × [y0, y0 + h)`, row-major, with the proof `data.size = w·h` carried in the
structure (as `Surface` carries its size). Pixels outside the rectangle have coverage `0`.
It is the output of the scanline filler (task 2.3) and the input of compositing and box
shadows (R-11).

**Ported** from safe-pdf `SafePdf/Core/Raster/Fill.lean` §5 (`Mask`, `Mask.get`,
`Mask.total`) at commit `c5e694d63eff613103037b9c273ecb072ad8a8ba` (MIT, same organisation),
adapted: the size is a field of the structure instead of the separate theorem
`fillEdges_size`, reads go through `Buf.rd`, and there is an index read `getIdx` with bounds
proofs and a builder `ofFn` (used by the coverage specification, `Coverage.specMask`).
-/

namespace LeanGtk

/-- A coverage mask: `w × h` bytes (row-major, `0 … 255`) for the device pixels
`[x0, x0 + w) × [y0, y0 + h)`. Pixels outside the rectangle have coverage 0. -/
structure Mask where
  /-- Left pixel column. -/
  x0 : Int
  /-- Top pixel row. -/
  y0 : Int
  /-- Width in pixels. -/
  w : Nat
  /-- Height in pixels. -/
  h : Nat
  /-- Coverage bytes, row-major: byte `j · w + i` is pixel `(x0 + i, y0 + j)`. -/
  data : ByteArray
  /-- The buffer holds exactly the pixels. -/
  size_eq : data.size = w * h

namespace Mask

/-- The empty mask (no pixels, coverage 0 everywhere). -/
def empty : Mask := ⟨0, 0, 0, 0, ByteArray.empty, rfl⟩

instance : Inhabited Mask := ⟨empty⟩

/-- The pixels of the mask as a device rectangle `[x0, x0 + w) × [y0, y0 + h)`. -/
def bounds (m : Mask) : IRect := ⟨m.x0, m.y0, m.x0 + m.w, m.y0 + m.h⟩

/-- An in-bounds index is inside the buffer. -/
theorem idx_lt (m : Mask) {i j : Nat} (hi : i < m.w) (hj : j < m.h) :
    j * m.w + i < m.data.size := by
  rw [m.size_eq]
  have hm := Nat.mul_le_mul_right m.w (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  rw [Nat.mul_comm m.w m.h]
  omega

/-- Coverage of the pixel in column `i`, row `j` of the mask (pixel `(x0 + i, y0 + j)`),
with bounds proofs. -/
def getIdx (m : Mask) (i j : Nat) (hi : i < m.w) (hj : j < m.h) : UInt8 :=
  m.data[j * m.w + i]'(m.idx_lt hi hj)

/-- Coverage of device pixel `(x, y)` (0 outside the mask). -/
def get (m : Mask) (x y : Int) : UInt8 :=
  if m.bounds.contains ⟨x, y⟩ then Buf.rd m.data ((y - m.y0).toNat * m.w + (x - m.x0).toNat)
  else 0

/-- Outside the mask the coverage is 0. -/
theorem get_of_not_contains {m : Mask} {x y : Int} (h : ¬ m.bounds.contains ⟨x, y⟩) :
    m.get x y = 0 := by
  unfold get; simp [h]

/-- `get` inside the mask is the indexed read. -/
theorem get_eq_getIdx (m : Mask) (i j : Nat) (hi : i < m.w) (hj : j < m.h) :
    m.get (m.x0 + i) (m.y0 + j) = m.getIdx i j hi hj := by
  have hc : m.bounds.contains ⟨m.x0 + i, m.y0 + j⟩ := by
    simp only [bounds, GRect.contains]; omega
  unfold get getIdx
  rw [Buf.ite_pos hc]
  have e1 : (m.y0 + (j : Int) - m.y0).toNat = j := by omega
  have e2 : (m.x0 + (i : Int) - m.x0).toNat = i := by omega
  rw [e1, e2]
  unfold Buf.rd
  simp [m.idx_lt hi hj]

/-- Sum of all coverage bytes (`255` per fully covered pixel). -/
def total (m : Mask) : Nat := m.data.foldl (fun s b => s + b.toNat) 0

/-- The `w × h` mask at `(x0, y0)` whose pixel `(x, y)` has coverage `g x y`. -/
def ofFn (x0 y0 : Int) (w h : Nat) (g : Int → Int → UInt8) : Mask :=
  ⟨x0, y0, w, h, Buf.buildRows h w (fun r c => g (x0 + c) (y0 + r)),
    by rw [(Buf.buildRows_spec h w _).1, Nat.mul_comm]⟩

/-- Reading `ofFn`: `g` inside the rectangle, 0 outside. -/
theorem get_ofFn (x0 y0 : Int) (w h : Nat) (g : Int → Int → UInt8) (x y : Int) :
    (ofFn x0 y0 w h g).get x y =
      if x0 ≤ x ∧ x < x0 + w ∧ y0 ≤ y ∧ y < y0 + h then g x y else 0 := by
  by_cases hc : x0 ≤ x ∧ x < x0 + w ∧ y0 ≤ y ∧ y < y0 + h
  · rw [Buf.ite_pos hc]
    have hb : (ofFn x0 y0 w h g).bounds.contains ⟨x, y⟩ := by
      simp only [bounds, ofFn, GRect.contains]; omega
    unfold get
    rw [Buf.ite_pos hb]
    have hs := (Buf.buildRows_spec h w (fun r c => g (x0 + c) (y0 + r))).2
      (y - y0).toNat (x - x0).toNat (by omega) (by omega)
    simp only [ofFn] at hs ⊢
    rw [hs]
    congr 1 <;> omega
  · rw [Buf.ite_neg hc]
    apply get_of_not_contains
    simp only [bounds, ofFn, GRect.contains]; omega

end Mask

end LeanGtk
