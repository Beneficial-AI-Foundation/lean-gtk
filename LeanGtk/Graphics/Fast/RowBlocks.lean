import LeanGtk.Graphics.Fast.Image
import LeanGtk.Graphics.Render

/-! # Patch changed 3× row blocks (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8)

Start with the certified previous output. Matching source rows leave their
three expanded rows intact. Each changed row is expanded once and copied
directly into the three destination slots. Sharing the old front requires
at most one copy on first write. Correctness is independent of sharing.
-/

namespace LeanGtk.Image.Fast
open Surface

variable {lim : Limits}

@[inline] private def write (w y : Nat) (row b : ByteArray) :=
  row.copySlice 0 b (off w 0 y) (4*w)

@[inline] private def update (old img : Image) (w : Nat) (b : ByteArray) (i : Nat) :=
  if old.row i == img.row i then b else
    let row := Triple.row img i
    let y := 3*i
    write w (y+2) row (write w (y+1) row (write w y row b))

private def blocks (old scaled img : Image) : ByteArray :=
  Fold.range 0 img.h scaled.bytes (update old img scaled.w)

private def Matches (scaled target : Image) (n : Nat) (b : ByteArray) :=
  b.size = 4*scaled.w*scaled.h ∧
    ∀ x y k : Nat, x < scaled.w → y < scaled.h → k < 4 →
      Buf.rd b (off scaled.w x y + k) =
        if y < n then target.chanAt x y k else scaled.chanAt x y k

private theorem advance {scaled target : Image} {n : Nat} {b row : ByteArray}
    (prev : Matches scaled target n b) (hn : n < scaled.h)
    (size : row.size = 4*scaled.w)
    (read : ∀ x k : Nat, x < scaled.w → k < 4 → Buf.rd row (4*x+k) = target.chanAt x n k) :
    Matches scaled target (n+1) (write scaled.w n row b) := by
  have fits : off scaled.w 0 n + 4*scaled.w ≤ b.size := by
    rw [prev.1]
    exact off_add_le (by omega) hn
  unfold write
  refine ⟨(Buf.size_copySlice _ _ _ _ _ fits).trans prev.1, ?_⟩
  intro x y k hx hy hk
  rw [Buf.rd_copySlice _ _ _ _ _ (by omega) fits]
  have win := off_window (x0 := 0) (y := n) (yN := y) (Nat.le_refl scaled.w) hx hk
  rw [Nat.sub_zero] at win
  by_cases atRow : y = n
  · subst y
    rw [Buf.ite_pos (win.mpr ⟨rfl,Nat.zero_le _,hx⟩),Buf.ite_pos (by omega)]
    rw [← read x k hx hk]
    congr 1
    unfold off
    omega
  · rw [Buf.ite_neg (fun h => atRow (win.mp h).1),prev.2 x y k hx hy hk]
    split <;> split <;> first | rfl | omega

private theorem channel {img target : Image} (cert : Image.scaleNearest lim 3 img = .ok target)
    (x y k : Nat) (hk : k < 4) :
    target.chanAt x y k = (img.get (x/3 : Nat) (y/3 : Nat)).chan k := by
  obtain ⟨_,_,premul,pixel⟩ := Image.scaleNearest_spec (by decide) cert
  rw [← get_chan_of_premul premul _ _ hk,pixel,Int.natCast_ediv,Int.natCast_ediv]

private theorem expanded {img target : Image} (cert : Image.scaleNearest lim 3 img = .ok target)
    (i : Nat) (hi : i < img.h) :
    (Triple.row img i).size = 4*target.w ∧
      ∀ x k : Nat, x < target.w → k < 4 →
        Buf.rd (Triple.row img i) (4*x+k) = (img.get (x/3 : Nat) i).chan k := by
  have eq := reuseRow_eq img target cert img i
  simp [reuseRow,hi] at eq
  have h := (Image.scaleNearest_spec (by decide) cert).2.1
  obtain ⟨size,read⟩ := target.row_spec (show 3*i < target.h by omega)
  rw [← eq]
  refine ⟨size, fun x k hx hk => ?_⟩
  rw [read x k hx hk, channel cert _ _ _ hk,show 3*i/3 = i by omega]

private theorem blocks_ok {old scaled img target : Image}
    (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (fresh : Image.scaleNearest lim 3 img = .ok target)
    (w : old.w = img.w) (h : old.h = img.h) :
    Matches scaled target (3*img.h) (blocks old scaled img) := by
  obtain ⟨sw,sh,_⟩ := Image.scaleNearest_spec (by decide) cert
  have tw := (Image.scaleNearest_spec (by decide) fresh).1
  apply Fold.range_induction (fun i => Matches scaled target (3*i)) (Nat.zero_le img.h)
  · refine ⟨scaled.size_eq, fun x y k hx hy hk => ?_⟩
    have inside : scaled.InB x y := by unfold InB; omega
    simp [chanAt_of_inB inside]
  intro i b _ hi prev
  unfold update
  split
  · rename_i same
    refine ⟨prev.1, fun x y k hx hy hk => ?_⟩
    rw [prev.2 x y k hx hy hk]
    by_cases changed : 3*i ≤ y ∧ y < 3*(i+1)
    · rw [Buf.ite_neg (by omega),Buf.ite_pos changed.2, channel cert _ _ _ hk,
        channel fresh _ _ _ hk,show y/3 = i by omega]
      have agree : old.get (x/3 : Nat) i = img.get (x/3 : Nat) i := by
        apply Surface.get_congr
        intro c hc
        rw [← (old.row_spec (show i < old.h by omega)).2 _ c (by omega) hc,
          ← (img.row_spec hi).2 _ c (by omega) hc,eq_of_beq same]
      rw [agree]
    · split <;> split <;> first | rfl | omega
  · obtain ⟨size,read⟩ := expanded fresh i hi
    have step (n : Nat) (lo : 3*i ≤ n) (up : n < 3*(i+1)) (acc : ByteArray)
        (prior : Matches scaled target n acc) :
        Matches scaled target (n+1) (write scaled.w n (Triple.row img i) acc) := by
      apply advance prior (by omega) (by omega)
      intro x k hx hk
      rw [channel fresh _ _ _ hk, show n/3 = i by omega]
      exact read x k (by omega) hk
    rw [Nat.mul_succ]
    exact step (3*i+2) (by omega) (by omega) _
      (step (3*i+1) (by omega) (by omega) _ (step (3*i) (by omega) (by omega) _ prev))

private theorem available {old scaled img : Image}
    (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (w : old.w = img.w) (h : old.h = img.h) :
    ∃ target, Image.scaleNearest lim 3 img = .ok target := by
  obtain ⟨_,hw,hh⟩ := Image.generate_eq_ok cert
  rw [w] at hw
  rw [h] at hh
  simp [Image.scaleNearest,Image.generate,hw,hh]

variable (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled)

/-- Patch changed blocks directly in the old front. Identical inputs return
the previous result immediately. Dimension changes retain the checked
row-reuse fallback, including the original side-limit errors. -/
def scaleNearestBlocks (img : Image) : Result Image :=
  if dims : old.w = img.w ∧ old.h = img.h then
    if old.bytes == img.bytes then .ok scaled else
      .ok ⟨scaled.w,scaled.h,blocks old scaled img,by
        obtain ⟨target,fresh⟩ := available cert dims.1 dims.2
        exact (blocks_ok cert fresh dims.1 dims.2).1⟩
  else scaleNearestReuse old scaled cert img

/-- The patched front is byte-identical to fresh nearest-neighbour scaling. -/
theorem scaleNearestBlocks_eq (img : Image) :
    scaleNearestBlocks old scaled cert img = Image.scaleNearest lim 3 img := by
  unfold scaleNearestBlocks
  split
  · rename_i dims
    split
    · rename_i same
      have eq : old = img := by
        cases old
        cases img
        exact Surface.mk.injEq .. |>.mpr ⟨dims.1,dims.2,eq_of_beq same⟩
      rw [← eq,cert]
    obtain ⟨target,fresh⟩ := available cert dims.1 dims.2
    obtain ⟨sw,sh,_⟩ := Image.scaleNearest_spec (by decide) cert
    obtain ⟨tw,th,_⟩ := Image.scaleNearest_spec (by decide) fresh
    rw [fresh,Except.ok.injEq]
    apply Surface.ext_chanAt (by dsimp; omega) (by dsimp; omega)
    intro x y k hk
    by_cases inside : target.InB x y
    · have ⟨_,_,_,_⟩ := inside
      rw [chanAt_of_inB (by unfold InB; dsimp; omega), chanAt_of_inB inside]
      dsimp only
      rw [(blocks_ok cert fresh dims.1 dims.2).2 _ _ _ (by omega) (by omega) hk,
        Buf.ite_pos (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        chanAt_of_inB inside]
    · rw [chanAt_of_not_inB,chanAt_of_not_inB inside]
      unfold InB at *
      dsimp
      omega
  · exact scaleNearestReuse_eq ..

/-- Inactive compiler selector for the previous-front branch. -/
theorem scaleNearestReuse_eq_blocks : @scaleNearestReuse = @scaleNearestBlocks := by
  funext lim old scaled cert img
  exact (scaleNearestReuse_eq old scaled cert img).trans
    (scaleNearestBlocks_eq old scaled cert img).symm

end LeanGtk.Image.Fast
