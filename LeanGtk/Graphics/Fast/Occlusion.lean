import LeanGtk.Graphics.Opaque
import LeanGtk.Graphics.Render

/-! # Skip paint hidden by an opaque sibling (Plan.md §4.3 R-5, §8.4)

Test cheap geometric exclusions before checking the two device edges
of a solid rectangle. Exact edge equality handles subpixel coordinates
and flattening limits conservatively. No pixel scan or mask is required.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Occlusion
open DisplayList Raster

private def encloses (outer inner : IRect) : Bool :=
  decide (outer.x0 ≤ inner.x0 ∧ inner.x1 ≤ outer.x1 ∧
    outer.y0 ≤ inner.y0 ∧ inner.y1 ≤ outer.y1)

private theorem enclosed {outer inner : IRect} (h : encloses outer inner) :
    inner ⊆ outer := by
  intro p hp
  have := of_decide_eq_true h
  simp only [GRect.contains] at hp ⊢
  omega

private def device (r : Rect) : IRect :=
  ⟨r.x0.units/64,r.y0.units/64,r.x1.units/64,r.y1.units/64⟩

private def solid (view : IRect) (r : Rect) (rad : Len) (ink : Rgba) : Bool :=
  ink.a == 255 && rad == 0 && !(decide r.IsEmpty) && encloses (device r) view &&
    decide (edges {} Aff.id (Path.ofRoundedRect r rad) = Coverage.rectEdges (device r) false)

private theorem solid_eq (view : IRect) (r : Rect) (rad : Len) (ink : Rgba)
    (ok : solid view r rad ink) (p : Px) (inside : view.contains ⟨p.1,p.2⟩) (bg : Rgba) :
    ⟦roundedRect r rad (.solid ink)⟧ p bg = ink := by
  simp only [solid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq] at ok
  have hit := enclosed ok.1.2 _ inside
  have pos : (device r).x0 < (device r).x1 ∧ (device r).y0 < (device r).y1 := by
    simp only [GRect.contains] at hit
    omega
  have pixel : (pixelBox p).contains ⟨p.1,p.2⟩ := by simp [pixelBox,GRect.contains]; omega
  simp only [denote,eval,ok.1.1.2,↓reduceIte,draw,samplePaint,coverage,ok.2,
    Coverage.spec_rect _ _ _ _ pos.1 pos.2,hit,pixel,and_self,
    Rgba.premulChan_opaque,Rgba.modulate_full,over₈_opaque ink _ ok.1.1.1.1]

/-- Look through hard clips and the leading background of a group.
Transforms, masks and partial group opacity are barriers. -/
def covers (view : IRect) : DisplayList → Bool
  | .clip (.rect r) d => encloses r view && covers view d
  | .container (d :: _) => covers view d
  | .roundedRect r rad (.solid c) => solid view r rad c
  | _ => false

/-- A successful geometric test certifies background independence throughout the view. -/
theorem covers_opaque (view : IRect) (d : DisplayList) (ok : covers view d)
    (p : Px) (inside : view.contains ⟨p.1,p.2⟩) : d.opaqueRegion p := by
  apply (opaqueRegion_iff ..).mpr
  intro a b
  induction d using covers.induct with
  | case1 r child ih =>
    simp only [covers,Bool.and_eq_true] at ok
    have hit := enclosed ok.1 _ inside
    rw [denote_clip_rect,denote_clip_rect,Buf.ite_pos hit,Buf.ite_pos hit]
    exact ih ok.2
  | case2 child rest ih =>
    rw [denote_cons,denote_cons]
    rw [ih (by simpa [covers] using ok)]
  | case3 r rad c =>
    exact (solid_eq view r rad c ok p inside a).trans (solid_eq view r rad c ok p inside b).symm
  | case4 => rw [covers] at ok <;> first | assumption | contradiction

-- Scan from the frontmost sibling, stopping before testing the first
-- command in paint order, which cannot hide any siblings.
private def seek (view : IRect) (later : List DisplayList) : List DisplayList → Option DisplayList
  | [] | [_] => none
  | d :: e :: earlier =>
    if covers view d then some (.container (d :: later))
    else seek view (d :: later) (e :: earlier)

private theorem seek_eq (view : IRect) (later rev : List DisplayList) (out : DisplayList)
    (ok : seek view later rev = some out) (p : Px) (inside : view.contains ⟨p.1,p.2⟩)
    (bg : Rgba) : ⟦out⟧ p bg = ⟦container (rev.reverse ++ later)⟧ p bg := by
  induction rev generalizing later with
  | nil => contradiction
  | cons d rev ih =>
    cases rev with
    | nil => contradiction
    | cons e rest =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [seek] at ok
      split at ok
      · rename_i cover
        cases ok
        rw [denote_append,denote_cons,denote_cons]
        rw [(opaqueRegion_iff ..).mp (covers_opaque view d cover p inside) bg
          (⟦container (e :: rest).reverse⟧ p bg)]
      · exact ih (d :: later) ok

/-- Look through device clips and singleton containers to the first sibling
group. Return a shortened list only when at least one command is discarded. -/
def select? (d : DisplayList) (view : IRect) : Option DisplayList :=
  match d with
  | .clip (.rect r) child => (select? child (view ∩ r)).map (.clip (.rect r))
  | .container [child] => select? child view
  | .container ds => seek view [] ds.reverse
  | _ => none

/-- The surviving suffix produces the same colour at every requested pixel. -/
theorem select_eq (d : DisplayList) (view : IRect) (out : DisplayList)
    (ok : select? d view = some out) (p : Px) (inside : view.contains ⟨p.1,p.2⟩)
    (bg : Rgba) : ⟦out⟧ p bg = ⟦d⟧ p bg := by
  induction d, view using select?.induct generalizing out with
  | case1 view r child ih =>
    rw [select?] at ok
    obtain ⟨next,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [denote_clip_rect,denote_clip_rect]
    split
    · rename_i hit
      exact ih next h ((GRect.contains_inter ..).mpr ⟨inside,hit⟩)
    · rfl
  | case2 view child ih =>
    rw [select?] at ok
    rw [denote_cons,denote_empty]
    exact ih out ok inside
  | case3 view ds no =>
    rw [select?] at ok <;> try assumption
    simpa using seek_eq view [] ds.reverse out ok p inside bg
  | case4 => rw [select?] at ok <;> first | assumption | contradiction

end LeanGtk.Occlusion
