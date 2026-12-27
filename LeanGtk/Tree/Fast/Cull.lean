import LeanGtk.Graphics.Fast.Occlusion
import LeanGtk.Tree.Fast.Spans

/-! # Occlusion selection for span rendering (Plan.md §4.3 R-5, §8.4 P-1)

Only the transient raster input is shortened. The retained presentation,
damage and interaction data continue to use the original tree.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Occlusion
open DisplayList

private def replace (t : PaintedTree) (out : DisplayList) : PaintedTree :=
  ⟨{ t.root with own := [out], opacity := 255, children := #[] }, t.ancestor⟩

-- Do not compile a second display list for a layer or an empty leaf.
-- For sibling-only roots, disjoint children cannot cover the whole clip.
private def eligible (t : PaintedTree) (view : IRect) : Bool :=
  t.root.opacity == 255 && (!t.root.own.isEmpty ||
    (t.root.children.size > 1 && t.root.children.any fun child =>
      let r := child.extent
      let v := view ∩ t.visualBounds
      decide (r.x0 ≤ v.x0 ∧ v.x1 ≤ r.x1 ∧ r.y0 ≤ v.y0 ∧ v.y1 ≤ r.y1)))

/-- Select a transient tree for this clip. Misses keep the existing span path. -/
def choose (t : PaintedTree) (clip : IRegion) : PaintedTree :=
  if eligible t clip.bounds then
    match select? t.displayList clip.bounds with
    | some out => replace t out
    | none => t
  else t

/-- Every requested pixel agrees on arbitrary destination colours. -/
theorem choose_eq (t : PaintedTree) (clip : IRegion) (p : Px)
    (h : clip.contains ⟨p.1,p.2⟩) (bg : Rgba) :
    ⟦(choose t clip).displayList⟧ p bg = ⟦t.displayList⟧ p bg := by
  unfold choose
  split
  · split
    · rename_i out ok
      rw [PaintedTree.displayList_eq (replace t out)]
      change ⟦DisplayList.clip (.rect t.visualBounds) (.container [out])⟧ p bg = _
      rw [denote_clip_rect,denote_cons,denote_empty,
        select_eq _ _ _ ok p (GRegion.contains_bounds _ _ h)]
      split
      · rfl
      · rename_i outside
        rw [PaintedTree.displayList_eq,denote_clip_rect,Buf.ite_neg outside]
    · rfl
  · rfl

/-- Render a possibly shortened list over a premultiplied front. -/
def renderPremul (t : PaintedTree) (clip : IRegion) (s : Surface) (hp : s.Premul) : Surface :=
  Spans.renderPremul (choose t clip) clip s hp

/-- The clip-local choice preserves all bytes of the span result. -/
theorem renderPremul_eq (t : PaintedTree) (clip : IRegion) (s : Surface) (hp : s.Premul) :
    renderPremul t clip s hp = Spans.renderPremul t clip s hp := by
  rw [renderPremul, ← Spans.renderPremul_eq, ← Spans.renderPremul_eq,
    PaintedTree.render_eq, PaintedTree.render_eq]
  exact render_congr s (choose_eq t clip)

/-- Render a possibly shortened list over a newly cleared surface. -/
def renderFresh (t : PaintedTree) (clip : IRegion) (w h : Nat) (bg : Rgba) : Surface :=
  Spans.renderFresh (choose t clip) clip w h bg

/-- The fresh span result agrees for any background and dimensions. -/
theorem renderFresh_eq (t : PaintedTree) (clip : IRegion) (w h : Nat) (bg : Rgba) :
    renderFresh t clip w h bg = Spans.renderFresh t clip w h bg :=
  renderPremul_eq t clip _ _

end LeanGtk.Occlusion
