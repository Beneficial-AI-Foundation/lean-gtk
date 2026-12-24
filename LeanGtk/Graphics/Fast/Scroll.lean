import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.Fast.Solid

/-! # Whole-row vertical scrolling (Plan.md §4.3 R-7, §8.4 P-3)

Positive shifts move content down. Copy all overlapping rows in one slice,
then replace the remaining strip. Only the caller needs to know why the
two display lists agree under translation.
-/

namespace LeanGtk.Scroll
open Surface

private def start (s : Surface) (dy : Int) := min dy.toNat s.h
private def count (s : Surface) (dy : Int) := s.h - dy.natAbs

private theorem fits (s : Surface) (dy : Int) :
    4*s.w*start s dy + 4*s.w*count s dy ≤ s.bytes.size := by
  rw [s.size_eq, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold start count
  omega

/-- Translate the overlapping rows in one operation. Exposed rows still hold old pixels. -/
def shift (s : Surface) (dy : Int) : Surface :=
  ⟨s.w, s.h, s.bytes.copySlice (4*s.w*start s (-dy)) s.bytes (4*s.w*start s dy)
    (4*s.w*count s dy), (Buf.size_copySlice _ _ _ _ _ (fits s dy)).trans s.size_eq⟩

private theorem below {w x y k : Nat} (hx : x < w) (hk : k < 4) (n : Nat) :
    off w x y + k < 4*w*n ↔ y < n := by
  by_cases h : y < n
  · have := off_add_le (w := w) (n := 1) (by omega : x + 1 ≤ w) h
    omega
  · have h₁ := Nat.mul_le_mul_right w (Nat.le_of_not_gt h)
    rw [Nat.mul_assoc, Nat.mul_comm w n]
    unfold off
    omega

/-- Each raw channel comes from its translated source when that source exists. -/
theorem chan_shift (s : Surface) (dy x y : Int) {k : Nat} (hk : k < 4) :
    (shift s dy).chanAt x y k =
      if s.InB x y ∧ s.InB x (y-dy) then s.chanAt x (y-dy) k else s.chanAt x y k := by
  by_cases hb : s.InB x y
  · rw [chanAt_of_inB (show (shift s dy).InB x y from hb), chanAt_of_inB hb]
    have hs := fits s (-dy)
    rw [show count s (-dy) = count s dy by simp [count]] at hs
    rw [shift]
    dsimp only
    rw [Buf.rd_copySlice _ _ _ _ _ hs (fits s dy)]
    have ⟨_,_,_,_⟩ := hb
    have hx : x.toNat < s.w := by omega
    have win (n : Nat) := below (y := y.toNat) hx hk n
    rw [← Nat.mul_add]
    have lower := win (start s dy)
    have upper := win (start s dy + count s dy)
    simp only [start, count] at lower upper
    by_cases inside : s.InB x (y-dy)
    · have ⟨_,_,_,_⟩ := inside
      rw [Buf.ite_pos (by unfold start count; omega), Buf.ite_pos ⟨hb,inside⟩,
        chanAt_of_inB inside]
      have row : start s (-dy) + y.toNat = (y-dy).toNat + start s dy := by
        unfold start
        omega
      have e := congrArg (fun n => n * s.w) row
      simp only [Nat.add_mul] at e
      have lo := Nat.mul_le_mul_right s.w (show start s dy ≤ y.toNat by unfold start; omega)
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm s.w (start s (-dy)), Nat.mul_assoc,
        Nat.mul_comm s.w (start s dy)]
      unfold off
      omega
    · rw [Buf.ite_neg (by unfold InB at inside; unfold start count; omega),
        Buf.ite_neg (fun h => inside h.2)]
  · rw [chanAt_of_not_inB (show ¬ (shift s dy).InB x y from hb), chanAt_of_not_inB hb,
      Buf.ite_neg (fun h => hb h.1)]

/-- A bulk copy of whole pixels preserves premultiplication. -/
theorem shift_premul {s : Surface} (hp : s.Premul) (dy : Int) : (shift s dy).Premul := by
  intro x y k hk
  rw [chan_shift _ _ _ _ (by omega), chan_shift _ _ _ _ (by decide)]
  split <;> exact hp _ _ _ hk

/-- The newly exposed strip, clipped even for shifts larger than the canvas. -/
def exposed (s : Surface) (dy : Int) : IRect :=
  if 0 ≤ dy then ⟨0,0,s.w,start s dy⟩
  else ⟨0,s.h - start s (-dy),s.w,s.h⟩

/-- A clipped renderer for a particular display list. The tree layer can
supply its premultiplied span renderer without a dependency from graphics. -/
structure Painter (d : DisplayList) where
  draw : IRegion → (s : Surface) → s.Premul → Surface
  correct : ∀ clip s hp, draw clip s hp = render d clip s

/-- The reference renderer also implements the clipped painter interface. -/
def reference (d : DisplayList) : Painter d :=
  ⟨fun clip s _ => render d clip s, fun _ _ _ => rfl⟩

/-- Copy the overlap and replace exposed pixels over the fresh background. -/
def raster {d : DisplayList} (paint : Painter d) (bg : Rgba) (s : Surface)
    (hp : s.Premul) (dy : Int) : Surface :=
  let r := exposed s dy
  paint.draw (.ofRect r) (FastSolid.fillRect (shift s dy) r bg)
    (by rw [FastSolid.fillRect_eq]; exact fillRect_premul (shift_premul hp dy) _ _)

/-- The shifted source exists exactly outside the replacement strip on the canvas. -/
theorem exposed_iff {s : Surface} {x y : Int} (hb : s.InB x y) (dy : Int) :
    (exposed s dy).contains ⟨x,y⟩ ↔ ¬ s.InB x (y-dy) := by
  unfold InB at *
  unfold exposed
  split <;> simp only [GRect.contains, start] <;> omega

/-- Scrolling agrees with the new list wherever replacement was necessary.
The overlap reads directly from the old frame. -/
theorem raster_get {d : DisplayList} (paint : Painter d) (bg : Rgba) (s : Surface)
    (hp : s.Premul) (dy x y : Int) (hb : s.InB x y) :
    (raster paint bg s hp dy).get x y =
      if s.InB x (y-dy) then s.get x (y-dy) else (frame d bg s).get x y := by
  unfold raster
  dsimp only
  rw [paint.correct, FastSolid.fillRect_eq, render_eq_denote _ _ _ (x,y), get_fillRect]
  by_cases src : s.InB x (y-dy)
  · have outside := mt (exposed_iff hb dy).mp (fun h => h src)
    rw [Buf.ite_neg (fun h => outside ((GRegion.contains_ofRect ..).mp h.1)),
      Buf.ite_neg (fun h => outside h.1), Buf.ite_pos src]
    exact get_congr fun k hk => by rw [chan_shift _ _ _ _ hk, Buf.ite_pos ⟨hb,src⟩]
  · have inside := (exposed_iff hb dy).mpr src
    have hit : ((shift s dy).fillRect (exposed s dy) bg).InB x y := by
      simpa [InB, shift] using hb
    rw [Buf.ite_pos ⟨(GRegion.contains_ofRect ..).mpr inside,hit⟩, Buf.ite_pos ⟨inside,hb⟩,
      Buf.ite_neg src, frame_get _ _ _ _ _ hb]

/-- Only translated in-bounds pixels require agreement with the next frame. -/
theorem raster_eq {d : DisplayList} (paint : Painter d) (bg : Rgba) (s : Surface)
    (hp : s.Premul) (dy : Int)
    (same : ∀ x y, s.InB x y → s.InB x (y-dy) → s.get x (y-dy) = (frame d bg s).get x y) :
    raster paint bg s hp dy = frame d bg s := by
  have eq : raster paint bg s hp dy =
      render d (.ofRect (exposed s dy)) ((shift s dy).fillRect (exposed s dy) bg) := by
    simp only [raster, paint.correct, FastSolid.fillRect_eq]
  apply ext_get (by simp [eq, frame, shift]) (by simp [eq, frame, shift])
    (by rw [eq]; exact render_premul _ _ (fillRect_premul (shift_premul hp dy) _ _))
    (frame_premul _ _ _)
  intro x y
  by_cases hb : s.InB x y
  · rw [raster_get _ _ _ _ _ _ _ hb]
    split
    · exact same x y hb ‹_›
    · rfl
  · rw [get_of_not_inB, get_of_not_inB] <;> simpa [InB, eq, frame, shift] using hb

end LeanGtk.Scroll
