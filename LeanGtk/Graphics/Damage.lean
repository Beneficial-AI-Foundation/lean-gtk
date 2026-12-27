import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Render

/-! # Damage and incremental repaint (Plan.md §4.3 R-4) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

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

/-- Keep only the damage inside a rectangle, which bounds even an unknown extent. -/
private def within (r : IRect) : Damage → Damage
  | .region g => .region (g ∩ .ofRect r)
  | .full => .region (.ofRect r)

private theorem outside_within {r : IRect} {d : Damage} {p : Px} (h : ¬ (within r d).contains p)
    (hr : r.contains ⟨p.1, p.2⟩) : ¬ d.contains p := by
  cases d <;> simp [within, contains, GRegion.contains_inter, GRegion.contains_ofRect, hr] at h ⊢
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

mutual
/-- Compare inside equal rectangular clips and paired containers, so that only the draws
that differ are damaged, and never past the clip around them. Every other pair is compared
as a whole. -/
private def nested (a b : DisplayList) : Damage :=
  match a, b with
  | .clip (.rect r) d, .clip (.rect s) e =>
    if r = s then within r (nested d e) else change (.clip (.rect r) d) (.clip (.rect s) e)
  | .container ds, .container es => siblings empty ds es
  | a, b => change a b
termination_by structural a

/-- Pair siblings in paint order. An inserted or removed suffix damages its own hull.
Prepend each new region so the fold does not repeatedly copy the growing accumulator. -/
def siblings (acc : Damage) (as bs : List DisplayList) : Damage :=
  match as, bs with
  | [], [] => acc
  | [], b :: bb => union (extent (.container (b :: bb))) acc
  | a :: aa, [] => union (extent (.container (a :: aa))) acc
  | a :: aa, b :: bb => siblings (union (nested a b) acc) aa bb
termination_by structural as
end

private theorem nested_sound (a b : DisplayList) (p : Px) (h : ¬ (nested a b).contains p)
    (c : Rgba) : ⟦a⟧ p c = ⟦b⟧ p c := by
  induction a using DisplayList.rec (motive_2 := fun as => ∀ bs acc (c : Rgba),
      ¬ (siblings acc as bs).contains p →
        ¬ acc.contains p ∧ ⟦container as⟧ p c = ⟦container bs⟧ p c)
      generalizing b c with
  | fill | stroke | roundedRect | border | shadow | image | glyphRun | transform | opacityGroup =>
    unfold nested at h; exact change_sound _ _ _ h c
  | clip r d ih =>
    unfold nested at h
    split at h
    · rename_i heq
      cases heq
      split at h
      · rename_i hr; subst hr
        rw [denote_clip_rect, denote_clip_rect]
        split
        · rename_i hp; exact ih _ (outside_within h hp) c
        · rfl
      · exact change_sound _ _ _ h c
    · rename_i heq; cases heq
    · exact change_sound _ _ _ h c
  | container ds ih =>
    cases b with
    | container es => unfold nested at h; exact (ih es _ c h).2
    | _ => unfold nested at h; exact change_sound _ _ _ h c
  | nil =>
    rename_i bs acc c h
    cases bs with
    | nil => unfold siblings at h; exact ⟨h, rfl⟩
    | cons b bb =>
      unfold siblings at h
      obtain ⟨hb, ha⟩ := outside_union h
      exact ⟨ha, by rw [denote_empty, outside_extent _ _ hb]⟩
  | cons a aa ih ihs =>
    rename_i bs acc c h
    cases bs with
    | nil =>
      unfold siblings at h
      obtain ⟨ha, hb⟩ := outside_union h
      exact ⟨hb, by rw [denote_empty, outside_extent _ _ ha]⟩
    | cons b bb =>
      unfold siblings at h
      obtain ⟨hu, e⟩ := ihs bb _ (⟦b⟧ p c) h
      obtain ⟨hd, ha⟩ := outside_union hu
      exact ⟨ha, by rw [denote_cons, denote_cons b, ih b hd c, e]⟩

end Damage

open DisplayList

/-- Compare draws in pairs, inside containers and equal rectangular clips at any depth. Unchanged
draws and the gaps between dirty rectangles are preserved. Any other pair is compared as a whole. -/
def damage (a b : DisplayList) : Damage := Damage.nested a b

/-- R-4. Outside the damage, the two lists agree over every possible background. -/
theorem damage_sound (a b : DisplayList) (p : Px) (h : ¬ (damage a b).contains p) (c : Rgba) :
    ⟦a⟧ p c = ⟦b⟧ p c :=
  Damage.nested_sound a b p h c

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
