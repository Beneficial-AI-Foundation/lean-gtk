import LeanGtk.Graphics.Image

/-! # Unrolled 3× scanline expansion (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8)

Keep a byte cursor and a proven row bound. The loop reads four bytes per
pixel, clamps in UInt8 and writes three copies without a repetition counter.
The equation below relates the loop to the generic per-pixel fold.
-/

namespace LeanGtk.Image.Fast.Triple

@[inline] private def push (out : ByteArray) (r g b a : UInt8) : ByteArray :=
  (((out.push r).push g).push b).push a

@[inline] private def clamp (c a : UInt8) : UInt8 :=
  if c ≤ a then c else a

@[inline] private def step (src : ByteArray) (i : Nat) (h : i+4 ≤ src.size)
    (out : ByteArray) : ByteArray :=
  let a := src[i+3]'(by omega)
  let r := clamp (src[i]'(by omega)) a
  let g := clamp (src[i+1]'(by omega)) a
  let b := clamp (src[i+2]'(by omega)) a
  push (push (push out r g b a) r g b a) r g b a

private def loop (src : ByteArray) (stop : Nat) (bound : stop ≤ src.size)
    (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i+4 ≤ stop then
    loop src stop bound (i+4) (step src i (Nat.le_trans h bound) out)
  else out
termination_by stop-i

private theorem step_eq (img : Image) (x y : Nat) (hx : x < img.w) (hy : y < img.h)
    (h : Surface.off img.w x y + 4 ≤ img.bytes.size) (out : ByteArray) :
    step img.bytes (Surface.off img.w x y) h out =
    Nat.repeat (fun b => let p := img.get x y; push b p.r p.g p.b p.a) 3 out := by
  have hin : img.InB x y := by unfold Surface.InB; omega
  simp only [Surface.get,Surface.chanAt_of_inB hin,Int.toNat_natCast,Nat.add_zero,
    step,clamp,UInt8.le_iff_toNat_le,Surface.clampTo,Buf.rd,
    show Surface.off img.w x y < img.bytes.size by omega,
    show Surface.off img.w x y + 1 < img.bytes.size by omega,
    show Surface.off img.w x y + 2 < img.bytes.size by omega,
    show Surface.off img.w x y + 3 < img.bytes.size by omega,dite_true]
  rfl

private theorem loop_eq (img : Image) (y : Nat) (hy : y < img.h)
    (bound : Surface.off img.w img.w y ≤ img.bytes.size) (x : Nat) (out : ByteArray) :
    loop img.bytes (Surface.off img.w img.w y) bound (Surface.off img.w x y) out =
    Fold.range x img.w out (fun b i =>
      let p := img.get i y
      Nat.repeat (fun acc => push acc p.r p.g p.b p.a) 3 b) := by
  rw [loop]
  by_cases hx : x < img.w
  · have le : Surface.off img.w x y + 4 ≤ Surface.off img.w img.w y := by
      unfold Surface.off; omega
    have next : Surface.off img.w x y + 4 = Surface.off img.w (x+1) y := by
      unfold Surface.off; omega
    rw [dite_eq_left le,Fold.range_lt hx,step_eq img x y hx hy,next,loop_eq img y hy bound (x+1)]
  · have gt : ¬ Surface.off img.w x y + 4 ≤ Surface.off img.w img.w y := by
      unfold Surface.off; omega
    rw [dite_eq_right gt,Fold.range_ge (by omega)]
termination_by img.w-x

/-- A row of three consecutive copies of each source pixel. -/
def row (img : Image) (y : Nat) : ByteArray :=
  if hy : y < img.h then
    let bound : Surface.off img.w img.w y ≤ img.bytes.size := by
      rw [img.size_eq]
      exact Surface.off_add_le (n := 0) (by omega) hy
    loop img.bytes (Surface.off img.w img.w y) bound (Surface.off img.w 0 y)
      (ByteArray.emptyWithCapacity (3*img.w*4))
  else .empty

/-- The entire expanded row agrees with three pushes per clamped pixel. -/
theorem row_eq (img : Image) (y : Nat) (hy : y < img.h) :
    row img y = Fold.range 0 img.w (ByteArray.emptyWithCapacity (3*img.w*4)) (fun b i =>
      let p := img.get i y
      Nat.repeat (fun acc => (((acc.push p.r).push p.g).push p.b).push p.a) 3 b) := by
  rw [row,dite_eq_left hy]
  exact loop_eq img y hy _ _ _

end LeanGtk.Image.Fast.Triple
