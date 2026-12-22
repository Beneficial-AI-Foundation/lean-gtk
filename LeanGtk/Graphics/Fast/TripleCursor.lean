import LeanGtk.Graphics.Fast.Triple

/-! # Machine-word 3× row expansion (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8)

Check the exclusive row end once. A cursor advances by four bytes and
stays aligned with that end, so each step has four addressable channels.
Opaque pixels need no channel clamping. Preserve the generic row path
when the source range does not fit in a machine word.
-/

namespace LeanGtk.Image.Fast.TripleCursor

private theorem offset (i : USize) (n : Nat) (fits : i.toNat+n < USize.size) :
    (i+n.toUSize).toNat = i.toNat+n := by
  rw [USize.toNat_add,Nat.toUSize,USize.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < USize.size by omega),Nat.mod_eq_of_lt fits]

@[inline] private def load (src : ByteArray) (i : USize) (n : Nat)
    (valid : i.toNat+n < src.size) (fits : i.toNat+n < USize.size) : UInt8 :=
  src.uget (i+n.toUSize) (by rw [offset i n fits]; exact valid)

private theorem load_eq (src : ByteArray) (i : USize) (n : Nat) (valid fits) :
    load src i n valid fits = Buf.rd src (i.toNat+n) := by
  unfold load Buf.rd
  rw [dite_eq_left valid]
  have read : ∀ (o : USize) (h : o.toNat < src.size), src.uget o h = src[o.toNat] :=
    by intros; cases src; rfl
  simp only [read,offset i n fits]

@[inline] private def push (out : ByteArray) (r g b a : UInt8) : ByteArray :=
  (((out.push r).push g).push b).push a

@[inline] private def triple (out : ByteArray) (r g b a : UInt8) : ByteArray :=
  push (push (push out r g b a) r g b a) r g b a

@[inline] private def clamp (c a : UInt8) : UInt8 :=
  if c ≤ a then c else a

@[inline] private def emit (out : ByteArray) (r g b a : UInt8) : ByteArray :=
  if a == 255 then triple out r g b a
  else triple out (clamp r a) (clamp g a) (clamp b a) a

private theorem emit_eq (out : ByteArray) (r g b a : UInt8) :
    emit out r g b a =
      triple out (Surface.clampTo r a) (Surface.clampTo g a) (Surface.clampTo b a) a := by
  unfold emit
  split
  · rename_i h
    have full (c : UInt8) : Surface.clampTo c a = c := by
      rw [eq_of_beq h]
      exact Surface.clampTo_of_le (Nat.le_of_lt_succ (UInt8.toNat_lt c))
    rw [full,full,full]
  · simp only [clamp,UInt8.le_iff_toNat_le,Surface.clampTo]

@[inline] private def step (src : ByteArray) (i : USize) (out : ByteArray)
    (valid : i.toNat+4 ≤ src.size) (fits : i.toNat+4 < USize.size) : ByteArray :=
  emit out (load src i 0 (by omega) (by omega)) (load src i 1 (by omega) (by omega))
    (load src i 2 (by omega) (by omega)) (load src i 3 (by omega) (by omega))

private theorem step_eq (img : Image) (x y : Nat) (hx : x < img.w) (hy : y < img.h)
    (i : USize) (pos : i.toNat = Surface.off img.w x y) (out : ByteArray) (valid fits) :
    step img.bytes i out valid fits =
    Nat.repeat (fun b => let p := img.get x y; push b p.r p.g p.b p.a) 3 out := by
  have hin : img.InB x y := by unfold Surface.InB; omega
  simp only [step,load_eq,emit_eq,pos,Surface.get,Surface.chanAt_of_inB hin,Int.toNat_natCast]
  rfl

private theorem room {i stop : USize} (more : i < stop)
    (aligned : i.toNat%4 = stop.toNat%4) :
    i.toNat+4 ≤ stop.toNat := by
  rw [USize.lt_iff_toNat_lt] at more
  omega

private def loop (src : ByteArray) (stop : USize) (bound : stop.toNat ≤ src.size)
    (i : USize) (aligned : i.toNat%4 = stop.toNat%4) (out : ByteArray) : ByteArray :=
  if more : i < stop then
    have space := room more aligned
    have cap : i.toNat+4 < USize.size := Nat.lt_of_le_of_lt space stop.toNat_lt_size
    loop src stop bound (i+(4 : Nat).toUSize) (by rw [offset i 4 cap]; omega)
      (step src i out (Nat.le_trans space bound) cap)
  else out
termination_by stop.toNat-i.toNat
decreasing_by rw [offset i 4 cap]; omega

private theorem loop_eq (img : Image) (y : Nat) (hy : y < img.h)
    (stop : USize) (last : stop.toNat = Surface.off img.w img.w y) (bound)
    (x : Nat) (i : USize) (pos : i.toNat = Surface.off img.w x y) (aligned) (out : ByteArray) :
    loop img.bytes stop bound i aligned out =
    Fold.range x img.w out (fun b j =>
      let p := img.get j y
      Nat.repeat (fun acc => push acc p.r p.g p.b p.a) 3 b) := by
  have go : i < stop ↔ x < img.w := by
    rw [USize.lt_iff_toNat_lt,pos,last]
    unfold Surface.off
    omega
  rw [loop]
  by_cases hx : x < img.w
  · have space := room (go.mpr hx) aligned
    have cap : i.toNat+4 < USize.size := Nat.lt_of_le_of_lt space stop.toNat_lt_size
    have next : (i+(4 : Nat).toUSize).toNat = Surface.off img.w (x+1) y := by
      rw [offset i 4 cap,pos]
      unfold Surface.off
      omega
    rw [dite_eq_left (go.mpr hx),Fold.range_lt hx]
    dsimp only
    rw [step_eq img x y hx hy i pos,
      loop_eq img y hy stop last bound (x+1) _ next]
  · rw [dite_eq_right (mt go.mp hx),Fold.range_ge (by omega)]
termination_by img.w-x

private theorem end_bound (img : Image) (y : Nat) (hy : y < img.h) :
    Surface.off img.w img.w y ≤ img.bytes.size := by
  rw [img.size_eq]
  exact Surface.off_add_le (n := 0) (by omega) hy

private theorem cast (n : Nat) (h : n < USize.size) : n.toUSize.toNat = n := by
  rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt h]

/-- Expand a row with four proven reads and three copies per source pixel.
Invalid rows are empty. Oversized offsets keep the Nat implementation. -/
def row (img : Image) (y : Nat) : ByteArray :=
  if hy : y < img.h then
    let start := Surface.off img.w 0 y
    let stop := Surface.off img.w img.w y
    if fits : stop < USize.size then
      have first : start < USize.size := by unfold start stop Surface.off at *; omega
      loop img.bytes stop.toUSize (by rw [cast stop fits]; exact end_bound img y hy)
        start.toUSize (by
          rw [cast start first,cast stop fits]
          unfold start stop Surface.off
          omega)
        (ByteArray.emptyWithCapacity (3*img.w*4))
    else Triple.row img y
  else .empty

/-- Exact equality for optional compiler substitution in the image scaler. -/
theorem row_eq : Triple.row = row := by
  funext img y
  unfold row
  split
  · rename_i hy
    dsimp only
    split
    · rename_i fits
      have first : Surface.off img.w 0 y < USize.size := by
        unfold Surface.off at *
        omega
      rw [Triple.row_eq img y hy]
      exact (loop_eq img y hy _ (cast _ fits) _ 0 _ (cast _ first) _ _).symm
    · rfl
  · rename_i hy
    rw [Triple.row,dite_eq_right hy]

end LeanGtk.Image.Fast.TripleCursor
