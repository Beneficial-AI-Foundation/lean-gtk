import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Render

/-! # Damage and incremental repaint (Plan.md §4.3 R-4) -/

namespace LeanGtk

deriving instance DecidableEq for Gradient, Paint, Mask, Shadow, Surface, Clip

/-- A finite union of damaged rectangles, or the full plane for unknown extents. -/
inductive Damage where
  | region (pixels : IRegion)
  | full

namespace Damage

/-- Damage with no dirty pixels. -/
def empty : Damage := .region .empty

/-- Resolve unknown extents to the actual surface. -/
def onSurface (delta : Damage) (s : Surface) : IRegion :=
  match delta with
  | .region r => r
  | .full => .ofRect s.bounds

/-- Device-space membership before intersecting with a canvas. -/
def contains (delta : Damage) (p : Px) : Prop :=
  match delta with
  | .region r => r.contains ⟨p.1, p.2⟩
  | .full => True

instance (delta : Damage) (p : Px) : Decidable (delta.contains p) := by
  cases delta <;> unfold contains <;> infer_instance

/-- Retain disjoint old and new extents as separate rectangles. -/
def union : Damage → Damage → Damage
  | .region r, .region s => .region (r ∪ s)
  | _, _ => .full

/-- Being outside the union excludes both of its operands. -/
theorem outside_union {a b : Damage} {p : Px} (h : ¬ (union a b).contains p) :
    ¬ a.contains p ∧ ¬ b.contains p := by
  cases a <;> cases b <;> simp [union, contains, GRegion.contains_union] at h ⊢
  exact h

open DisplayList

/-- Convert a drawing extent to damage. -/
def extent (d : DisplayList) : Damage :=
  match d.bounds with
  | none => .full
  | some r => .region (.ofRect r)

private theorem outside_extent (d : DisplayList) (p : Px) (h : ¬ (extent d).contains p)
    (c : Rgba) : ⟦d⟧ p c = c := by
  apply bounds_sound
  unfold extent at h
  cases he : d.bounds <;> simp [he, contains, Bounds.contains, GRegion.contains_ofRect] at h ⊢
  exact h

mutual
private def same (a b : DisplayList) : Bool :=
  match a, b with
  | .fill p r t, .fill q s u => decide (p = q ∧ r = s ∧ t = u)
  | .stroke p r t, .stroke q s u => decide (p = q ∧ r = s ∧ t = u)
  | .roundedRect p r t, .roundedRect q s u => decide (p = q ∧ r = s ∧ t = u)
  | .border p r v t, .border q s w u => decide (p = q ∧ r = s ∧ v = w ∧ t = u)
  | .shadow p r, .shadow q s => decide (p = q ∧ r = s)
  | .image p r, .image q s => decide (p = q ∧ r = s)
  | .glyphRun p r, .glyphRun q s => decide (p = q ∧ r = s)
  | .clip r d, .clip s e => decide (r = s) && same d e
  | .transform r d, .transform s e => decide (r = s) && same d e
  | .opacityGroup r d, .opacityGroup s e => decide (r = s) && same d e
  | .container ds, .container es => sameChildren ds es
  | _, _ => false
termination_by structural a

private def sameChildren (as bs : List DisplayList) : Bool :=
  match as, bs with
  | [], [] => true
  | d :: ds, e :: es => same d e && sameChildren ds es
  | _, _ => false
termination_by structural as
end

private theorem same_sound (a b : DisplayList) (h : same a b = true) : a = b := by
  induction a using DisplayList.rec (motive_2 := fun ds =>
    ∀ es, sameChildren ds es = true → ds = es) generalizing b with
  | fill | stroke | roundedRect | border | shadow | image | glyphRun =>
    cases b <;> simp [same] at h ⊢ <;> exact h
  | clip _ _ ih | transform _ _ ih | opacityGroup _ _ ih =>
    cases b <;> simp [same] at h ⊢ <;> exact ⟨h.1, ih _ h.2⟩
  | container _ ih =>
    cases b <;> simp [same] at h ⊢ <;> exact ih _ h
  | nil => rename_i es h; cases es <;> simp [sameChildren] at h ⊢
  | cons _ _ ih ihs =>
    rename_i es h; cases es <;> simp [sameChildren] at h ⊢
    exact ⟨ih _ h.1, ihs _ h.2⟩

/-- Compare a pair of draw commands, including transforms, masks and backing bytes. -/
def change (a b : DisplayList) : Damage :=
  if same a b then empty else union (extent a) (extent b)

private theorem change_sound (a b : DisplayList) (p : Px) (h : ¬ (change a b).contains p)
    (c : Rgba) : ⟦a⟧ p c = ⟦b⟧ p c := by
  unfold change at h
  split at h
  · rename_i hs; rw [same_sound _ _ hs]
  · obtain ⟨ha,hb⟩ := outside_union h
    rw [outside_extent a p ha, outside_extent b p hb]

/-- Pair siblings in paint order. An inserted or removed suffix damages its own hull.
Prepend each new region so the fold does not repeatedly copy the growing accumulator. -/
def siblings (acc : Damage) (as bs : List DisplayList) : Damage :=
  match as, bs with
  | [], [] => acc
  | [], _ :: _ => union (extent (.container bs)) acc
  | _ :: _, [] => union (extent (.container as)) acc
  | a :: aa, b :: bb => siblings (union (change a b) acc) aa bb
termination_by structural as

private theorem siblings_sound (as bs : List DisplayList) (acc : Damage) (p : Px)
    (h : ¬ (siblings acc as bs).contains p) (c : Rgba) :
    ¬ acc.contains p ∧ ⟦container as⟧ p c = ⟦container bs⟧ p c := by
  induction as generalizing bs acc c with
  | nil =>
    cases bs with
    | nil => exact ⟨h, rfl⟩
    | cons b bb =>
      rw [siblings] at h
      obtain ⟨hb, ha⟩ := outside_union h
      exact ⟨ha, by rw [denote_empty, outside_extent _ _ hb]⟩
  | cons a aa ih =>
    cases bs with
    | nil =>
      rw [siblings] at h
      obtain ⟨ha, hb⟩ := outside_union h
      exact ⟨hb, by rw [denote_empty, outside_extent _ _ ha]⟩
    | cons b bb =>
      rw [siblings] at h
      obtain ⟨hu, e⟩ := ih bb _ h (⟦b⟧ p c)
      obtain ⟨hd, ha⟩ := outside_union hu
      exact ⟨ha, by rw [denote_cons, denote_cons b, change_sound a b p hd, e]⟩

end Damage

open DisplayList

/-- Compare root siblings as individual draws, preserving unchanged siblings and any
gaps between dirty rectangles. A single root draw is compared as a whole. -/
def damage (a b : DisplayList) : Damage :=
  match a, b with
  | .container xs, .container ys => Damage.siblings Damage.empty xs ys
  | _, _ => Damage.change a b

/-- R-4. Outside the damage, the two lists agree over every possible background. -/
theorem damage_sound (a b : DisplayList) (p : Px) (h : ¬ (damage a b).contains p) (c : Rgba) :
    ⟦a⟧ p c = ⟦b⟧ p c := by
  unfold damage at h
  split at h
  · exact (Damage.siblings_sound _ _ _ _ h c).2
  · exact Damage.change_sound _ _ _ h c

/-- Clear the damaged region to the frame background and redraw its contents once. -/
def repaint (d : DisplayList) (delta : Damage) (bg : Rgba) (s : Surface) : Surface :=
  let r := delta.onSurface s
  render d r (s.mapRegion r (fun _ _ => bg))

/-- A fresh frame uses the dimensions of the supplied canvas and a uniform background. -/
def frame (d : DisplayList) (bg : Rgba) (canvas : Surface) : Surface :=
  render d (.ofRect canvas.bounds) (Image.ofFn canvas.w canvas.h (fun _ _ => bg))

/-- All bytes of a fresh frame are premultiplied. -/
theorem frame_premul (d : DisplayList) (bg : Rgba) (s : Surface) : (frame d bg s).Premul :=
  render_premul _ _ (Image.ofFn_premul _ _ _)

/-- Frame evaluation at a pixel of the canvas. -/
theorem frame_get (d : DisplayList) (bg : Rgba) (s : Surface) (x y : Int) (h : s.InB x y) :
    (frame d bg s).get x y = ⟦d⟧ (x,y) bg := by
  unfold frame
  rw [render_eq_denote _ _ _ (x,y), Buf.ite_pos ⟨(GRegion.contains_ofRect _ _).mpr h, h⟩,
    Image.get_ofFn, Buf.ite_pos (by exact h)]

/-- R-4. Repainting the computed damage gives exactly the new frame, including raw bytes. -/
theorem frame_equation (a b : DisplayList) (bg : Rgba) (s : Surface) :
    repaint b (damage a b) bg (frame a bg s) = frame b bg s := by
  unfold repaint
  dsimp only
  apply Surface.ext_get (by simp [frame]) (by simp [frame])
    (render_premul _ _ (Surface.mapRegion_premul (frame_premul _ _ _) _ _))
    (frame_premul _ _ _)
  intro x y
  let r := (damage a b).onSurface (frame a bg s)
  have hf : (frame a bg s).InB x y ↔ s.InB x y := by simp [Surface.InB, frame]
  have hc : ((frame a bg s).mapRegion r (fun _ _ => bg)).InB x y ↔ s.InB x y := by
    simpa [Surface.InB] using hf
  by_cases h : s.InB x y
  · rw [render_eq_denote _ _ _ (x,y), Surface.get_mapRegion, frame_get _ _ _ _ _ h,
      frame_get _ _ _ _ _ h]
    by_cases hr : r.contains ⟨x,y⟩
    · rw [Buf.ite_pos ⟨hr, hc.mpr h⟩, Buf.ite_pos ⟨hr, hf.mpr h⟩]
    · rw [Buf.ite_neg (fun hh => hr hh.1), Buf.ite_neg (fun hh => hr hh.1)]
      apply damage_sound
      unfold r at hr
      cases e : damage a b with
      | region _ => rw [e] at hr; exact hr
      | full =>
        rw [e] at hr
        exact False.elim (hr ((GRegion.contains_ofRect _ _).mpr (hf.mpr h)))
  · rw [Surface.get_of_not_inB, Surface.get_of_not_inB] <;>
      simp [Surface.InB, frame] at h ⊢ <;> exact h

end LeanGtk
