import LeanGtk.Graphics.Fast.Triple

/-! # Certified 3× row reuse (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8)

Compare the entire raw source row before reusing a row from a previously
scaled frame. The certificate relates the stored bytes to the original
source including its alpha clamping. Only equal widths and valid row
indices are needed, so a height change can preserve the common rows.
-/

namespace LeanGtk.Image.Fast

variable {lim : Limits}

private def PrefixOf (target : ByteArray) (n : Nat) (out : ByteArray) : Prop :=
  out.size = n ∧ ∀ j, j < n → Buf.rd out j = Buf.rd target j

private theorem extendByte {target out : ByteArray} {n : Nat} {v : UInt8}
    (old : PrefixOf target n out) (next : Buf.rd target n = v) :
    PrefixOf target (n+1) (out.push v) := by
  obtain ⟨size,read⟩ := old
  refine ⟨by rw [ByteArray.size_push,size],fun j hj => ?_⟩
  rw [Buf.rd_push,size]
  by_cases lt : j < n
  · rw [Buf.ite_pos lt,read j lt]
  · have eq : j = n := by omega
    simp [eq,next]

private def push (out : ByteArray) (p : Rgba) : ByteArray :=
  (((out.push p.r).push p.g).push p.b).push p.a

private theorem extendPixel {target out : ByteArray} {i : Nat} {p : Rgba}
    (old : PrefixOf target (4*i) out)
    (next : ∀ k, k < 4 → Buf.rd target (4*i+k) = p.chan k) :
    PrefixOf target (4*(i+1)) (push out p) := by
  rw [Nat.mul_succ]
  exact extendByte (extendByte (extendByte (extendByte old
    (next 0 (by decide))) (next 1 (by decide))) (next 2 (by decide))) (next 3 (by decide))

private theorem same_pixel {old img : Image} {y : Nat}
    (w : old.w = img.w) (yo : y < old.h) (yi : y < img.h)
    (same : old.row y = img.row y) (x : Nat) (hx : x < img.w) :
    old.get x y = img.get x y := by
  apply Surface.get_congr
  intro k hk
  rw [← (old.row_spec yo).2 x k (by omega) hk,← (img.row_spec yi).2 x k hx hk,same]

private theorem reused {old scaled img : Image} {y : Nat}
    (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (w : old.w = img.w) (yo : y < old.h) (yi : y < img.h)
    (same : old.row y = img.row y) :
    scaled.row (3*y) = Triple.row img y := by
  obtain ⟨width,height,premul,read⟩ := Image.scaleNearest_spec (by decide) cert
  obtain ⟨size,bytes⟩ := scaled.row_spec (show 3*y < scaled.h by omega)
  rw [Triple.row_eq img y yi]
  symm
  suffices PrefixOf (scaled.row (3*y)) (4*(3*img.w))
      (Fold.range 0 img.w (ByteArray.emptyWithCapacity (3*img.w*4)) (fun b i =>
        Nat.repeat (fun acc => push acc (img.get i y)) 3 b)) by
    exact Buf.ext_rd (this.1.trans (by omega)) (fun j hj => this.2 j (Nat.lt_of_lt_of_eq hj this.1))
  apply Fold.range_induction (fun x => PrefixOf (scaled.row (3*y)) (4*(3*x))) (Nat.zero_le img.w)
  · simp [PrefixOf,Buf.size_emptyWithCapacity]
  intro x b _ hx prior
  rw [Nat.mul_succ 3 x]
  suffices ∀ j, j ≤ 3 → PrefixOf (scaled.row (3*y)) (4*(3*x+j))
      (Nat.repeat (fun acc => push acc (img.get x y)) j b) from this 3 (by decide)
  intro j hj
  induction j with
  | zero => exact prior
  | succ j ih =>
    rw [Nat.repeat,← Nat.add_assoc]
    apply extendPixel (ih (by omega))
    intro k hk
    rw [bytes _ k (by omega) hk,← Surface.get_chan_of_premul premul _ _ hk,read]
    have xx : ((3*x+j : Nat) : Int) / (3 : Nat) = x := by omega
    have yy : ((3*y : Nat) : Int) / (3 : Nat) = y := by omega
    rw [xx,yy,same_pixel w yo yi same x hx]

/-- Extract one expanded row from a certified 3× image on an exact source
match. For invalid or changed rows use the ordinary triple expander. -/
def reuseRow (old scaled : Image) (_cert : Image.scaleNearest lim 3 old = .ok scaled)
    (img : Image) (y : Nat) : ByteArray :=
  if old.w == img.w && y < old.h && y < img.h && old.row y == img.row y then
    scaled.row (3*y)
  else Triple.row img y

/-- Every row is byte-identical to a fresh 3× expansion, including mismatched
dimensions, invalid row indices and raw source bytes above alpha. -/
theorem reuseRow_eq (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (img : Image) (y : Nat) : reuseRow old scaled cert img y = Triple.row img y := by
  unfold reuseRow
  split
  · rename_i valid
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    exact reused cert valid.1.1.1 valid.1.1.2 valid.1.2 valid.2
  · rfl

end LeanGtk.Image.Fast
