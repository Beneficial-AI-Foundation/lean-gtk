import LeanGtk.Graphics.Render

/-!
# Counted renderer (Plan.md §4.1 S-6, §4.3 R-0)

The meter counts each rectangle in the initial clip hull, each row and pixel of the
surface-clipped hull, each rectangle tested for membership up to the first hit, and each
display node, clip-tree node and glyph visited. Vector draws also charge the actual scanline
work from `Raster.fillCounted` on the pixel window. The bound uses all device edges and
all nodes, even if a mask or singular transform prevents a visit.

This is a count of renderer operations. Numeric operations, geometry preparation, paint
sampling, blur and image sampling are primitives at this level. The model does not estimate
elapsed time, allocation or the internal cost of those primitives.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.RenderWork

open DisplayList Raster

/-- Structural totals before clipping. Each positioned outline counts as one additional node. -/
structure Budget where
  /-- Display, clip and individual glyph nodes. -/
  nodes : Nat
  /-- Flattened vector edges at the device transform. -/
  edgeCount : Nat

/-- A node visit and at most one single-pixel fill per node. Four sample lines per pixel
and at most one byte emitted in the one-row mask (plus the row charge). -/
def Budget.cost (b : Budget) : Nat := 3 * b.nodes + 4 * b.edgeCount

/-- Combine disjoint parts of a display tree. -/
def Budget.add (a b : Budget) : Budget := ⟨a.nodes + b.nodes, a.edgeCount + b.edgeCount⟩

/-- Work budgets add componentwise. -/
@[simp] theorem Budget.cost_add (a b : Budget) : (a.add b).cost = a.cost + b.cost := by
  simp only [Budget.cost, Budget.add]; omega

/-- Each clip intersection queries both operands. -/
def clipNodes : Clip → Nat
  | .rect _ | .mask _ => 1
  | .both a b => 1 + clipNodes a + clipNodes b

private def glyphBudget (t : Aff) (acc : Budget) (g : OutlineGlyph) : Budget :=
  acc.add ⟨1, (edges {} (g.placement * t) g.outline).size⟩

mutual
/-- Count nodes and device edges once per scene, independent of the destination and pixel. -/
def measure (t : Aff) (d : DisplayList) : Budget :=
  match d with
  | .fill path _ _ => ⟨1, (edges {} t path).size⟩
  | .stroke path style _ => ⟨1, (Stroke.strokePath {} t style path).size⟩
  | .roundedRect r radius _ => ⟨1, (edges {} t (Path.ofRoundedRect r radius)).size⟩
  | .border r radius w _ => ⟨1, (edges {} t (borderPath r radius w)).size⟩
  | .shadow .. | .image .. => ⟨1,0⟩
  | .glyphRun gs _ => gs.foldl (glyphBudget t) ⟨1,0⟩
  | .clip c child => (measure t child).add ⟨1 + clipNodes c,0⟩
  | .transform m child => (measure (m * t) child).add ⟨1,0⟩
  | .opacityGroup _ child => (measure t child).add ⟨1,0⟩
  | .container ds => measureChildren t ⟨1,0⟩ ds
termination_by structural d

/-- Accumulate sibling budgets in a tail call. -/
def measureChildren (t : Aff) (acc : Budget) (ds : List DisplayList) : Budget :=
  match ds with
  | [] => acc
  | d :: rest => measureChildren t (acc.add (measure t d)) rest
termination_by structural ds
end

private def drawC (p : Px) (k : UInt8) (dst src : Rgba) (es : Array Edge) (rule : FillRule) :
    Rgba × Nat :=
  let m := fillCounted es rule (pixelBox p)
  let a := Rgba.premulChan (m.1.get p.1 p.2) k
  (over₈ (src.modulate a) dst, 1 + m.2)

private theorem drawC_spec (p : Px) (k : UInt8) (dst src : Rgba) (es : Array Edge)
    (rule : FillRule) :
    (drawC p k dst src es rule).1 = draw {} p k dst src es rule ∧
      (drawC p k dst src es rule).2 ≤ 3 + 4 * es.size := by
  constructor
  · simp only [drawC, draw, coverage_eq_fill, coverageFill, fillCounted_fst]
  · have bound := fillCounted_steps_le es rule (pixelBox p) {}
    have dims := fill_dims_le es rule (pixelBox p) {}
    simp only [pixelBox] at dims
    have hw : (fillCounted es rule (pixelBox p)).1.w ≤ 1 := by
      rw [fillCounted_fst]; unfold pixelBox; omega
    have hh : (fillCounted es rule (pixelBox p)).1.h ≤ 1 := by
      rw [fillCounted_fst]; unfold pixelBox; omega
    have he := Nat.le_trans bound (Nat.mul_le_mul_right _ hh)
    rw [Nat.one_mul, show ({} : Config).samples = 4 by rfl] at he
    simp only [drawC]; omega

private def glyphStep (t : Aff) (p : Px) (k : UInt8) (src : Rgba)
    (st : Rgba × Nat) (g : OutlineGlyph) : Rgba × Nat :=
  let out := drawC p k st.1 src (edges {} (g.placement * t) g.outline) .nonzero
  (out.1, st.2 + out.2)

private theorem glyphs_spec (t : Aff) (p : Px) (k : UInt8) (src : Rgba)
    (gs : List OutlineGlyph) (st : Rgba × Nat) (b : Budget) (h : st.2 ≤ b.cost) :
    (gs.foldl (glyphStep t p k src) st).1 =
      gs.foldl (fun bg g => draw {} p k bg src (edges {} (g.placement * t) g.outline) .nonzero) st.1 ∧
    (gs.foldl (glyphStep t p k src) st).2 ≤ (gs.foldl (glyphBudget t) b).cost := by
  induction gs generalizing st b with
  | nil => exact ⟨rfl, h⟩
  | cons g gs ih =>
    have hd := drawC_spec p k st.1 src (edges {} (g.placement * t) g.outline) .nonzero
    have step : (glyphStep t p k src st g).2 ≤ (glyphBudget t b g).cost := by
      rw [glyphBudget, Budget.cost_add]
      exact Nat.add_le_add h hd.2
    simp only [List.foldl_cons]
    have hs := ih _ _ step
    simp only [glyphStep, hd.1] at hs ⊢
    exact hs

mutual

/-- Count an actual traversal, keeping the inherited map, clip byte and prior colour. -/
def visit (t : Aff) (p : Px) (k : UInt8) (dst : Rgba) (d : DisplayList) : Rgba × Nat :=
  match d with
  | .fill path rule paint => drawC p k dst (samplePaint t p paint) (edges {} t path) rule
  | .stroke path style paint =>
    drawC p k dst (samplePaint t p paint) (Stroke.strokePath {} t style path) .nonzero
  | .roundedRect r radius paint =>
    if r.IsEmpty then (dst, 1) else
      drawC p k dst (samplePaint t p paint) (edges {} t (Path.ofRoundedRect r radius)) .nonzero
  | .border r radius w paint =>
    if r.IsEmpty ∨ w ≤ 0 then (dst, 1) else
      drawC p k dst (samplePaint t p paint) (edges {} t (borderPath r radius w)) .evenOdd
  | .shadow .. | .image .. => (eval {} t p k dst d, 1)
  | .glyphRun gs paint => gs.foldl (glyphStep t p k (samplePaint t p paint)) (dst, 1)
  | .clip c child =>
    let a := clipByte t p k c
    let n := 1 + clipNodes c
    if a = 0 then (dst, n) else
      let out := visit t p a dst child
      (out.1, n + out.2)
  | .transform m child =>
    if m.det = 0 then (dst, 1) else
      let out := visit (m * t) p k dst child
      (out.1, 1 + out.2)
  | .opacityGroup alpha child =>
    let out := visit t p 255 Rgba.transparent child
    (over₈ ((out.1.modulate alpha).modulate k) dst, 1 + out.2)
  | .container ds => visitChildren t p k (dst, 1) ds
termination_by structural d

/-- Visit each child exactly once and accumulate its work in order. -/
def visitChildren (t : Aff) (p : Px) (k : UInt8) (st : Rgba × Nat) (ds : List DisplayList) :
    Rgba × Nat :=
  match ds with
  | [] => st
  | d :: rest =>
    let out := visit t p k st.1 d
    visitChildren t p k (out.1, st.2 + out.2) rest
termination_by structural ds
end

/-- Removing the counter recovers the original semantics. Every visit fits within the
per-pixel node and edge budget of its subtree. -/
theorem visit_spec (d : DisplayList) (p : Px) (t : Aff) (k : UInt8) (dst : Rgba) :
    (visit t p k dst d).1 = eval {} t p k dst d ∧
    (visit t p k dst d).2 ≤ (measure t d).cost := by
  induction d using DisplayList.rec (motive_2 := fun ds =>
    ∀ (t : Aff) (k : UInt8) (st : Rgba × Nat) (b : Budget), st.2 ≤ b.cost →
    (visitChildren t p k st ds).1 = evalChildren {} t p k st.1 ds ∧
    (visitChildren t p k st ds).2 ≤ (measureChildren t b ds).cost) generalizing t k dst with
  | fill | stroke =>
    rw [visit, eval, measure]
    exact drawC_spec _ _ _ _ _ _
  | roundedRect | border =>
    simp only [visit, eval, measure, Budget.cost, Nat.mul_one]
    split
    · exact ⟨rfl, by dsimp; omega⟩
    · exact drawC_spec _ _ _ _ _ _
  | shadow | image =>
    rw [visit, measure]
    exact ⟨rfl, by simp [Budget.cost]⟩
  | glyphRun gs paint =>
    simp only [visit, eval, measure, ← Array.foldl_toList]
    exact glyphs_spec _ _ _ _ _ (dst,1) ⟨1,0⟩ (by simp [Budget.cost])
  | clip c child ih =>
    simp only [visit, eval, measure, Budget.cost_add]
    split
    · exact ⟨rfl, by simp only [Budget.cost]; omega⟩
    · have hc := ih t (clipByte t p k c) dst
      exact ⟨hc.1, by simp only [Budget.cost] at hc ⊢; omega⟩
  | transform m child ih =>
    simp only [visit, eval, measure, Budget.cost_add]
    split
    · exact ⟨rfl, by simp [Budget.cost]⟩
    · have hc := ih (m * t) k dst
      exact ⟨hc.1, by simp only [Budget.cost] at hc ⊢; omega⟩
  | opacityGroup alpha child ih =>
    have hc := ih t 255 Rgba.transparent
    simp only [visit, eval, measure, Budget.cost_add, hc.1]
    simp only [Budget.cost] at hc ⊢
    constructor
    · trivial
    · omega
  | container ds ih =>
    rw [visit, eval, measure]
    exact ih t k (dst,1) ⟨1,0⟩ (by simp [Budget.cost])
  | nil => rename_i t k st b h; exact ⟨rfl,h⟩
  | cons d ds ih ihs =>
    rename_i t k st b h
    have hd := ih t k st.1
    simp only [visitChildren, evalChildren, measureChildren, hd.1]
    exact ihs t k _ _ (by rw [Budget.cost_add]; exact Nat.add_le_add h hd.2)


private def member (p : IPoint) (n : Nat) : List IRect → Bool × Nat
  | [] => (false, n)
  | r :: rs => if r.contains p then (true, n + 1) else member p (n + 1) rs

private theorem member_spec (p : IPoint) (n : Nat) (rs : List IRect) :
    ((member p n rs).1 = true ↔ ∃ r ∈ rs, r.contains p) ∧ (member p n rs).2 ≤ n + rs.length := by
  induction rs generalizing n with
  | nil => simp [member]
  | cons r rs ih =>
    rw [member, List.length_cons]
    split
    · rename_i h
      exact ⟨iff_of_true rfl ⟨r, List.mem_cons_self, h⟩, by dsimp; omega⟩
    · rename_i h
      rw [(ih (n + 1)).1]
      exact ⟨by simp [h], by have := (ih (n + 1)).2; omega⟩

private def pixel (d : DisplayList) (clip : IRegion) (y : Nat)
    (st : Surface × Nat) (x : Nat) : Surface × Nat :=
  let hit := member ⟨x,y⟩ (st.2 + 1) clip.rects
  if hit.1 then
    let out := visit Aff.id (x,y) 255 (st.1.get x y) d
    (st.1.set x y out.1, hit.2 + out.2)
  else (st.1, hit.2)

private theorem pixel_spec (d : DisplayList) (clip : IRegion) (y : Nat)
    (st : Surface × Nat) (x : Nat) :
    (pixel d clip y st x).1 = Surface.mapPixel clip ⟦d⟧ x y st.1 ∧
      (pixel d clip y st x).2 ≤ st.2 + (1 + clip.rects.length + (measure Aff.id d).cost) := by
  have hm := member_spec ⟨x,y⟩ (st.2 + 1) clip.rects
  have hv := visit_spec d (x,y) Aff.id 255 (st.1.get x y)
  simp only [pixel, Surface.mapPixel, hm.1, GRegion.contains, denote]
  split
  · exact ⟨by rw [hv.1], by dsimp; omega⟩
  · exact ⟨rfl, by dsimp; omega⟩

private theorem range_spec (lo hi cap : Nat) (st : Surface × Nat)
    (step : Surface × Nat → Nat → Surface × Nat) (ref : Surface → Nat → Surface)
    (h : ∀ s i, (step s i).1 = ref s.1 i ∧ (step s i).2 ≤ s.2 + cap) :
    (Fold.range lo hi st step).1 = Fold.range lo hi st.1 ref ∧
    (Fold.range lo hi st step).2 ≤ st.2 + (hi - lo) * cap := by
  rw [Fold.range_eq_list_foldl, Fold.range_eq_list_foldl]
  have hl (is : List Nat) (s : Surface × Nat) :
      (is.foldl step s).1 = is.foldl ref s.1 ∧ (is.foldl step s).2 ≤ s.2 + is.length * cap := by
    induction is generalizing s with
    | nil => simp
    | cons i is ih =>
      have ht := ih (step s i)
      have hs := h s i
      rw [List.foldl_cons, List.foldl_cons, List.length_cons, Nat.succ_mul, ht.1, hs.1]
      exact ⟨rfl, by omega⟩
  simpa only [List.length_range'] using hl (List.range' lo (hi-lo)) st

open Surface

/-- Column visits per row of the clipped hull. -/
def width (clip : IRegion) (s : Surface) : Nat :=
  clipHi clip.bounds.x0 clip.bounds.x1 s.w - clipLo clip.bounds.x0 s.w

/-- Number of rows of the clipped hull. -/
def height (clip : IRegion) (s : Surface) : Nat :=
  clipHi clip.bounds.y0 clip.bounds.y1 s.h - clipLo clip.bounds.y0 s.h

/-- The clipped hull has `height * width` candidate pixels. Charge one row visit per row,
one pixel visit per candidate, and at most all clip rectangles and the full tree per pixel. -/
def bound (d : DisplayList) (clip : IRegion) (s : Surface) : Nat :=
  clip.rects.length + height clip s *
    (1 + width clip s * (1 + clip.rects.length + (measure Aff.id d).cost))

private def row (d : DisplayList) (clip : IRegion) (x0 x1 : Nat)
    (st : Surface × Nat) (y : Nat) : Surface × Nat :=
  Fold.range x0 x1 (st.1, st.2 + 1) (pixel d clip y)

end LeanGtk.RenderWork

namespace LeanGtk
open RenderWork Surface

/-- Instrument the same clipped row and column folds as the reference renderer. -/
def renderCounted (d : DisplayList) (clip : IRegion) (s : Surface) : Surface × Nat :=
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  Fold.range (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) (s, clip.rects.length)
    (RenderWork.row d clip x0 x1)

/-- S-6. The counted renderer produces the same surface with work bounded by the clipped
hull, rectangle count, node count and transformed edge count. -/
theorem renderCounted_spec (d : DisplayList) (clip : IRegion) (s : Surface) :
    (renderCounted d clip s).1 = render d clip s ∧
    (renderCounted d clip s).2 ≤ RenderWork.bound d clip s := by
  let r := clip.bounds
  let x0 := clipLo r.x0 s.w
  let x1 := clipHi r.x0 r.x1 s.w
  let cap := 1 + clip.rects.length + (measure Aff.id d).cost
  let ref := fun (acc : Surface) (y : Nat) =>
    Fold.range x0 x1 acc fun row x => mapPixel clip ⟦d⟧ x y row
  have hr (st : Surface × Nat) (y : Nat) :
      (RenderWork.row d clip x0 x1 st y).1 = ref st.1 y ∧
      (RenderWork.row d clip x0 x1 st y).2 ≤ st.2 + (1 + (x1-x0) * cap) := by
    rw [← Nat.add_assoc]
    exact range_spec x0 x1 cap (st.1,st.2+1) (pixel d clip y)
      (fun row x => mapPixel clip ⟦d⟧ x y row) (pixel_spec d clip y)
  exact range_spec (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h) (1 + (x1-x0) * cap)
    (s,clip.rects.length) (RenderWork.row d clip x0 x1) ref hr

end LeanGtk
