import LeanGtk.Graphics.PixelFormat

/-!
# Packed server uploads (Plan.md §4.3 R-10, §4.12 P-1, §8.4)

Each clipped row advances a machine byte cursor through raw RGBA channels.
Push one complete server pixel at a time into the preallocated output.
The reference loop covers rows outside the machine address range.
-/

namespace LeanGtk.Transfer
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

@[inline] private def pixel (fmt : PixelFormat) (b : ByteArray) (o : USize)
    (valid : o.toNat + 4 ≤ b.size) (cap : b.size < USize.size) (dst : ByteArray) : ByteArray :=
  let r := load b o 0 (by omega) cap
  let g := load b o 1 (by omega) cap
  let blue := load b o 2 (by omega) cap
  match fmt with
  | .bgrx => (((dst.push blue).push g).push r).push 255
  | .bgra => (((dst.push blue).push g).push r).push (load b o 3 valid cap)
  | .rgba => (((dst.push r).push g).push blue).push (load b o 3 valid cap)
  | .argb => (((dst.push (load b o 3 valid cap)).push r).push g).push blue
  | .xrgb => (((dst.push 255).push r).push g).push blue

private def loop (fmt : PixelFormat) (b : ByteArray) (cap : b.size < USize.size)
    (stop : USize) (bound : stop.toNat ≤ b.size)
    (o : USize) (aligned : (stop.toNat-o.toNat) % 4 = 0) (dst : ByteArray) : ByteArray :=
  if h : o < stop then
    have lt : o.toNat < stop.toNat := h
    have step : o.toNat+4 ≤ stop.toNat := by omega
    have advance := offset_add (o := o) (n := 4) (by omega)
    loop fmt b cap stop bound (o + (4 : Nat).toUSize) (by omega)
      (pixel fmt b o (by omega) cap dst)
  else dst
termination_by stop.toNat-o.toNat
decreasing_by omega

private def emit (fmt : PixelFormat) (b : ByteArray) (base : Nat) (dst : ByteArray)
    (i : Nat) : ByteArray :=
  dst.push (fmt.encode (fun c => Buf.rd b (base + 4*(i/4) + c)) (i%4))

private theorem loop_eq (fmt : PixelFormat) (b : ByteArray) (cap : b.size < USize.size)
    (stop : USize) (bound : stop.toNat ≤ b.size) (base n i : Nat)
    (o : USize) (aligned : (stop.toNat-o.toNat) % 4 = 0) (dst : ByteArray)
    (pos : o.toNat = base + 4*i) (last : stop.toNat = o.toNat + 4*n) :
    loop fmt b cap stop bound o aligned dst =
      Fold.range (4*i) (4*(i+n)) dst (emit fmt b base) := by
  induction n generalizing i o dst with
  | zero =>
    rw [loop, dite_eq_right (show ¬ o < stop by change ¬ o.toNat < stop.toNat; omega), Fold.range_ge (by omega)]
  | succ n ih =>
    have adv := offset_add (o := o) (n := 4) (by omega)
    rw [loop, dite_eq_left (show o < stop by change o.toNat < stop.toNat; omega), ih (i+1) _ _ _ (by omega) (by omega),
      show 4*(i+1+n) = 4*(i+n.succ) by omega]
    conv =>
      rhs
      rw [Fold.range_lt (by omega), Fold.range_lt (by omega), Fold.range_lt (by omega),
        Fold.range_lt (by omega)]
    rw [show 4*(i+1) = 4*i+1+1+1+1 by omega]
    congr 1
    have div : ∀ k, k < 4 → (4*i+k)/4 = i := by intros; omega
    have rem : ∀ k, k < 4 → (4*i+k)%4 = k := by intros; omega
    cases fmt <;> simp only [pixel, load_eq, pos, emit, Nat.add_assoc (4*i),
      div 1 (by decide), div 2 (by decide), div 3 (by decide),
      rem 1 (by decide), rem 2 (by decide), rem 3 (by decide),
      show 4*i/4 = i by omega, show 4*i%4 = 0 by omega] <;> rfl

private def row (fmt : PixelFormat) (b : ByteArray) (base n : Nat) (dst : ByteArray) :
    ByteArray :=
  let endPos := base + 4*n
  if ok : endPos ≤ b.size ∧ b.size < USize.size then
    have startEq : base.toUSize.toNat = base := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    have endEq : endPos.toUSize.toNat = endPos := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    loop fmt b ok.2 endPos.toUSize (by omega) base.toUSize (by omega) dst
  else
    Fold.range 0 (4*n) dst (emit fmt b base)

private theorem row_eq (fmt : PixelFormat) (b : ByteArray) (base n : Nat) (dst : ByteArray) :
    row fmt b base n dst = Fold.range 0 (4*n) dst (fun a i => emit fmt b base a i) := by
  unfold row
  dsimp only
  split
  · rename_i ok
    have startEq : base.toUSize.toNat = base := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    have endEq : (base + 4*n).toUSize.toNat = base + 4*n := by
      rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show _ < USize.size by omega)]
    rw [loop_eq fmt b _ _ _ base n 0 _ _ _ (by omega) (by omega), Nat.zero_add]
  · rfl

/-- Clip exactly once, then append whole pixels in server byte order row by row. -/
def rectBytes (fmt : PixelFormat) (s : Surface) (r : IRect) : ByteArray :=
  let x0 := clipLo r.x0 s.w
  let y0 := clipLo r.y0 s.h
  let bw := clipHi r.x0 r.x1 s.w - x0
  let bh := clipHi r.y0 r.y1 s.h - y0
  Fold.range 0 bh (ByteArray.emptyWithCapacity (bh * (4*bw))) fun dst j =>
    row fmt s.bytes (off s.w x0 (y0+j)) bw dst

/-- P-1 and R-10. Local compiler selector for packed uploads of arbitrary surfaces. -/
theorem rectBytes_eq_fast : Surface.rectBytes = rectBytes := by
  funext fmt s r
  simp only [rectBytes, Surface.rectBytes, Buf.buildRows, row_eq, emit,
    off, ← Nat.add_assoc, Nat.mul_add]

end LeanGtk.Transfer
