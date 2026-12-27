import LeanGtk.Graphics.Denote
import LeanGtk.Core.Region

/-!
# Surface rendering (Plan.md §3.2, §4.3 R-0, R-1)

Visit the intersection of the clip's bounding box and the surface in row-major order.
Test region membership once per pixel, so even overlapping rectangles apply a draw once.
The proof tracks raw bytes as well as colours. Outside the clip, even noncanonical
RGBA input bytes survive unchanged.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk
namespace Surface

/-- Equal dimensions and equal raw RGBA channels imply identical surfaces. -/
theorem ext_chanAt {s t : Surface} (hw : s.w = t.w) (hh : s.h = t.h)
    (h : ∀ x y k, k < 4 → s.chanAt x y k = t.chanAt x y k) : s = t := by
  have hb : s.bytes = t.bytes := by
    apply Buf.ext_rd (by rw [s.size_eq, t.size_eq, hw, hh])
    intro j hj
    rw [s.size_eq, Nat.mul_assoc, Nat.mul_comm s.w s.h] at hj
    have hpos : 0 < s.w := by
      by_cases hn : 0 < s.w
      · exact hn
      rw [show s.w = 0 by omega, Nat.mul_zero, Nat.mul_zero] at hj
      omega
    let x := j / 4 % s.w
    let y := j / 4 / s.w
    have hx : x < s.w := Nat.mod_lt _ hpos
    have hy : y < s.h := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hoff : off s.w x y + j % 4 = j := by
      unfold off x y
      rw [Nat.mul_comm _ s.w, Nat.div_add_mod, Nat.div_add_mod]
    have hs : s.InB x y := by simp [InB, hx, hy]
    have ht : t.InB x y := by simpa [InB, hw, hh] using hs
    have e := h x y (j % 4) (by omega)
    rw [chanAt_of_inB hs, chanAt_of_inB ht, ← hw, Int.toNat_natCast, Int.toNat_natCast, hoff] at e
    exact e
  cases s
  cases t
  congr <;> assumption

/-- Pixel equality is byte equality for premultiplied surfaces with equal dimensions. -/
theorem ext_get {s t : Surface} (hw : s.w = t.w) (hh : s.h = t.h)
    (hs : s.Premul) (ht : t.Premul) (h : ∀ x y, s.get x y = t.get x y) : s = t := by
  apply ext_chanAt hw hh
  intro x y k hk
  rw [← get_chan_of_premul hs x y hk, ← get_chan_of_premul ht x y hk, h]

/-- Map one pixel when it belongs to the clip. -/
def mapPixel (clip : IRegion) (f : Px → Rgba → Rgba) (x y : Int) (s : Surface) : Surface :=
  if clip.contains ⟨x, y⟩ then s.set x y (f (x, y) (s.get x y)) else s

/-- Pointwise read-modify-write, in two tail-recursive folds bounded by the surface. -/
def mapRegion (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) : Surface :=
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  Fold.range (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) s fun acc y =>
    Fold.range x0 x1 acc fun row x => mapPixel clip f x y row

private def Mapped (clip : IRegion) (f : Px → Rgba → Rgba) (s t : Surface)
    (P : Int → Int → Prop) [∀ x y, Decidable (P x y)] : Prop :=
  t.w = s.w ∧ t.h = s.h ∧ ∀ x y k, k < 4 →
    t.chanAt x y k =
      if clip.contains ⟨x, y⟩ ∧ s.InB x y ∧ P x y then (f (x, y) (s.get x y)).chan k
      else s.chanAt x y k

private theorem mapPixel_spec (clip : IRegion) (f : Px → Rgba → Rgba) (x y : Int) (s : Surface) :
    Mapped clip f s (mapPixel clip f x y s) (fun u v => u = x ∧ v = y) := by
  unfold Mapped mapPixel
  split <;> refine ⟨by simp, by simp, ?_⟩ <;> intro u v k hk
  · rw [chanAt_set _ _ _ _ _ _ hk]
    split <;> split <;> grind
  · split <;> grind

private theorem mapRange_spec (clip : IRegion) (f : Px → Rgba → Rgba) (s : Surface)
    (lo hi : Nat) (hle : lo ≤ hi) (step : Surface → Nat → Surface)
    (index : Int → Int → Int) (P : Int → Int → Prop) [∀ x y, Decidable (P x y)]
    (hs : ∀ t i, Mapped clip f t (step t i) (fun x y => index x y = i ∧ P x y)) :
    Mapped clip f s (Fold.range lo hi s step)
      (fun x y => lo ≤ index x y ∧ index x y < hi ∧ P x y) := by
  apply Fold.range_induction (fun i t => Mapped clip f s t
    (fun x y => lo ≤ index x y ∧ index x y < i ∧ P x y)) hle
  · exact ⟨rfl, rfl, fun x y k _ => by simp; omega⟩
  intro i t hlo _ ih
  obtain ⟨hw, hh, hc⟩ := ih
  obtain ⟨hw', hh', hc'⟩ := hs t i
  refine ⟨hw'.trans hw, hh'.trans hh, ?_⟩
  intro x y k hk
  have hb : t.InB x y ↔ s.InB x y := by unfold InB; rw [hw, hh]
  rw [hc' x y k hk]
  split
  · next h =>
    have eq : t.get x y = s.get x y := get_congr fun j hj => by
      rw [hc x y j hj, Buf.ite_neg]
      exact fun hn => (Int.lt_irrefl _ (h.2.2.1 ▸ hn.2.2.2.1 : (i : Int) < i))
    rw [eq, Buf.ite_pos ⟨h.1, hb.mp h.2.1, by omega, by omega, h.2.2.2⟩]
  · rw [hc x y k hk]
    split <;> split <;> grind

private theorem mapRegion_spec (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) :
    Mapped clip f s (s.mapRegion clip f) (fun _ _ => True) := by
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  let y0 := clipLo r.y0 s.h
  let y1 := clipHi r.y0 r.y1 s.h
  let step := fun (t : Surface) (y : Nat) =>
    Fold.range x0 x1 t fun row x => mapPixel clip f x y row
  have hrow (t : Surface) (y : Nat) :
      Mapped clip f t (step t y) (fun u v => v = y ∧ x0 ≤ u ∧ u < x1) := by
    have hr := mapRange_spec clip f t x0 x1 (Nat.le_max_left _ _)
      (fun row x => mapPixel clip f x y row) (fun u _ => u) (fun _ v => v = y)
      (fun row x => mapPixel_spec clip f x y row)
    refine ⟨hr.1, hr.2.1, fun u v k hk => ?_⟩
    unfold step
    rw [hr.2.2 u v k hk]
    split <;> split <;> grind
  have hr := mapRange_spec clip f s y0 y1 (Nat.le_max_left _ _) step
    (fun _ v => v) (fun u _ => x0 ≤ u ∧ u < x1) hrow
  refine ⟨hr.1, hr.2.1, ?_⟩
  intro x y k hk
  change (Fold.range y0 y1 s step).chanAt x y k = _
  rw [hr.2.2 x y k hk]
  have hbox (hc : clip.contains ⟨x, y⟩) (hb : s.InB x y) :
      y0 ≤ y ∧ y < y1 ∧ x0 ≤ x ∧ x < x1 := by
    have hm : r.x0 ≤ x ∧ x < r.x1 ∧ r.y0 ≤ y ∧ y < r.y1 := GRegion.contains_bounds _ _ hc
    unfold InB at hb
    unfold x1 y1 x0 y0 clipHi clipLo
    omega
  split <;> split <;> grind

/-- Mapping a region preserves surface width. -/
@[simp] theorem mapRegion_w (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) :
    (s.mapRegion clip f).w = s.w := (mapRegion_spec s clip f).1

/-- Mapping a region preserves surface height. -/
@[simp] theorem mapRegion_h (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) :
    (s.mapRegion clip f).h = s.h := (mapRegion_spec s clip f).2.1

/-- The four mapped bytes inside the region, the original raw bytes elsewhere. -/
theorem chanAt_mapRegion (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba)
    (x y : Int) {k : Nat} (hk : k < 4) :
    (s.mapRegion clip f).chanAt x y k = if clip.contains ⟨x, y⟩ ∧ s.InB x y then
      (f (x, y) (s.get x y)).chan k else s.chanAt x y k := by
  simpa only [and_true] using (mapRegion_spec s clip f).2.2 x y k hk

/-- Read the mapped colour or the original colour according to pixel membership. -/
theorem get_mapRegion (s : Surface) (clip : IRegion) (f : Px → Rgba → Rgba) (x y : Int) :
    (s.mapRegion clip f).get x y = if clip.contains ⟨x, y⟩ ∧ s.InB x y then
      f (x, y) (s.get x y) else s.get x y := by
  split
  · next h =>
    exact get_eq_of_chan fun k hk => by
      rw [chanAt_mapRegion _ _ _ _ _ hk, Buf.ite_pos h]
  · next h =>
    exact get_congr fun k hk => by
      rw [chanAt_mapRegion _ _ _ _ _ hk, Buf.ite_neg h]

/-- A pointwise colour mapping preserves valid premultiplied data. -/
theorem mapRegion_premul {s : Surface} (hs : s.Premul) (clip : IRegion)
    (f : Px → Rgba → Rgba) : (s.mapRegion clip f).Premul := by
  intro x y k hk
  rw [chanAt_mapRegion _ _ _ _ _ (by omega), chanAt_mapRegion _ _ _ _ _ (by decide)]
  split
  · exact Rgba.chan_le _ _
  · exact hs x y k hk

end Surface

/-- Reference renderer. The surface is the initial background and the output canvas. -/
def render (d : DisplayList) (clip : IRegion) (s : Surface) : Surface :=
  s.mapRegion clip ⟦d⟧

/-- Rendering preserves the dimensions of the destination (width). -/
@[simp] theorem render_w (d : DisplayList) (clip : IRegion) (s : Surface) :
    (render d clip s).w = s.w := s.mapRegion_w clip _

/-- Rendering preserves the dimensions of the destination (height). -/
@[simp] theorem render_h (d : DisplayList) (clip : IRegion) (s : Surface) :
    (render d clip s).h = s.h := s.mapRegion_h clip _

/-- Rendering preserves all pixel bounds. -/
@[simp] theorem render_inB (d : DisplayList) (clip : IRegion) (s : Surface) (x y : Int) :
    (render d clip s).InB x y ↔ s.InB x y := by simp [Surface.InB]

/-- The renderer preserves the premultiplied invariant. -/
theorem render_premul (d : DisplayList) (clip : IRegion) {s : Surface} (hs : s.Premul) :
    (render d clip s).Premul := Surface.mapRegion_premul hs clip _

/-- R-0. The rendered pixel agrees with display-list semantics under the external clip. -/
theorem render_eq_denote (d : DisplayList) (clip : IRegion) (s : Surface) (p : Px) :
    (render d clip s).get p.1 p.2 =
      if clip.contains ⟨p.1, p.2⟩ ∧ s.InB p.1 p.2 then ⟦d⟧ p (s.get p.1 p.2)
      else s.get p.1 p.2 := s.get_mapRegion clip _ p.1 p.2

/-- R-1. A pixel outside the clip is untouched. -/
theorem render_outside_clip (d : DisplayList) (clip : IRegion) (s : Surface) (p : Px)
    (h : ¬ clip.contains ⟨p.1, p.2⟩) : (render d clip s).get p.1 p.2 = s.get p.1 p.2 := by
  rw [render_eq_denote, Buf.ite_neg (fun hc => h hc.1)]

/-- Agreement in the clip implies identical output bytes even on noncanonical inputs. -/
theorem render_congr {a b : DisplayList} {clip : IRegion} (s : Surface)
    (h : ∀ p : Px, clip.contains ⟨p.1, p.2⟩ → ∀ c : Rgba, ⟦a⟧ p c = ⟦b⟧ p c) :
    render a clip s = render b clip s := by
  apply Surface.ext_chanAt (by simp) (by simp)
  intro x y k hk
  unfold render
  rw [Surface.chanAt_mapRegion _ _ _ _ _ hk, Surface.chanAt_mapRegion _ _ _ _ _ hk]
  split
  · next hc => rw [h (x, y) hc.1]
  · rfl

end LeanGtk
