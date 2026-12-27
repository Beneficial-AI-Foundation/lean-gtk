import LeanGtk.Graphics.Denote
import LeanGtk.Core.Region

/-!
# Conservative device bounds (Plan.md §4.3 R-2)

Vector bounds enclose the actual flattened device edges, including strokes and glyph
placements. Raster primitives use their native grid at identity. Under a general affine
map their bound is unknown, so culling must retain them unless an outer clip intervenes.
A finite empty rectangle and an unknown bound have distinct representations.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.DisplayList

open Raster

namespace Bounds

/-- An unknown bound conservatively contains the entire plane. -/
def contains (b : Option IRect) (p : Px) : Prop :=
  match b with
  | none => True
  | some r => r.contains ⟨p.1, p.2⟩

instance (b : Option IRect) (p : Px) : Decidable (contains b p) := by
  cases b <;> unfold contains <;> infer_instance

/-- Enclose both operands, propagating any unknown extent. -/
def join (a b : Option IRect) : Option IRect := do
  return (← a) ∪ (← b)

/-- An excluded pixel lies outside each operand of a hull. -/
theorem outside_join (a b : Option IRect) (p : Px) (h : ¬ contains (join a b) p) :
    ¬ contains a p ∧ ¬ contains b p := by
  cases a with
  | none => exact absurd True.intro h
  | some a =>
    cases b with
    | none => exact absurd True.intro h
    | some b =>
      exact ⟨fun ha => h (GRect.subset_hull_left a b _ ha),
             fun hb => h (GRect.subset_hull_right a b _ hb)⟩

/-- Round outwards from the extremal subpixel endpoints. -/
def edgeBox (es : Array Edge) : IRect :=
  let bb := edgeBBox es
  ⟨floorSub bb.1, floorSub bb.2.1, ceilSub bb.2.2.1, ceilSub bb.2.2.2⟩

/-- The edge box encloses every covered sample, even for unbalanced edge sets. -/
theorem outside_edges (cfg : Config) (es : Array Edge) (rule : FillRule) (p : Px)
    (h : ¬ (edgeBox es).contains ⟨p.1, p.2⟩) : coverage cfg es rule p = 0 := by
  have hb : ∀ e ∈ es.toList, FillProof.Within (edgeBBox es) e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp he)
    exact (FillProof.edgeBBox_go _ _ 0 _ _ _ _ (by omega)).2.2.2.2 k hk (Nat.zero_le _)
  have hz := FillProof.area_eq_zero rule es cfg p.1 p.2 fun j hj k hk =>
    FillProof.insideAt_outside rule es _ hb p.1 p.2
      (by simp only [edgeBox, GRect.contains] at h; omega)
      _ _ (Coverage.sampleY_bounds _ _ _ hj) (by unfold subUnit; omega)
  unfold coverage Coverage.spec
  split
  · rw [hz, Int.natCast_zero, covByte_zero _ cfg.one_le_samples]
  · rfl

private theorem clear_over (k : UInt8) (c : Rgba) :
    over₈ (Rgba.transparent.modulate k) c = c :=
  over₈_transparent _ _ (by simp [Rgba.modulate, Rgba.transparent, Rgba.premulChan, div255])

private theorem draw_outside (p : Px) (k : UInt8) (dst src : Rgba)
    (es : Array Edge) (rule : FillRule) (h : ¬ (edgeBox es).contains ⟨p.1, p.2⟩) :
    draw {} p k dst src es rule = dst := by
  unfold draw
  rw [outside_edges _ _ _ _ h]
  apply over₈_transparent
  simp [Rgba.modulate, Rgba.premulChan, div255]

private def glyphEdges (t : Aff) (g : OutlineGlyph) := edges {} (g.placement * t) g.outline

private def addGlyph (t : Aff) (r : IRect) (g : OutlineGlyph) :=
  r ∪ edgeBox (glyphEdges t g)

private theorem glyphs_outside (t : Aff) (p : Px) (k : UInt8) (src dst : Rgba)
    (gs : List OutlineGlyph) (r : IRect)
    (h : ¬ (gs.foldl (addGlyph t) r).contains ⟨p.1,p.2⟩) :
    ¬ r.contains ⟨p.1,p.2⟩ ∧
      gs.foldl (fun bg g => draw {} p k bg src (glyphEdges t g) .nonzero) dst = dst := by
  induction gs generalizing r with
  | nil => exact ⟨h, rfl⟩
  | cons g gs ih =>
    obtain ⟨hout, heq⟩ := ih _ h
    have ha := outside_join (some r) (some (edgeBox (glyphEdges t g))) p hout
    refine ⟨ha.1, ?_⟩
    rw [List.foldl_cons, draw_outside _ _ _ _ _ _ ha.2, heq]

/-- Raster payloads can use their native box directly on the device grid. -/
def localBox (t : Aff) (r : IRect) : Option IRect :=
  if t = Aff.id then some r else none

/-- A clip can refine the child bounds even if the latter are unknown. -/
def restrict (t : Aff) (c : Clip) (b : Option IRect) : Option IRect :=
  if t = Aff.id then some (c.bounds ∩ b.getD c.bounds) else b

mutual
/-- Device extent with the local-to-device map accumulated through the tree. -/
def atMap (t : Aff) (d : DisplayList) : Option IRect :=
  match d with
  | .fill path _ _ => some (edgeBox (edges {} t path))
  | .stroke path style _ => some (edgeBox (Stroke.strokePath {} t style path))
  | .roundedRect r radius _ => some (edgeBox (edges {} t (Path.ofRoundedRect r radius)))
  | .border r radius w _ => some (edgeBox (edges {} t (borderPath r radius w)))
  | .shadow m s => localBox t ((Blur.grow m.bounds s.radius).translate ⟨s.dx,s.dy⟩)
  | .image img _ => localBox t img.bounds
  | .glyphRun gs _ => some (gs.foldl (addGlyph t) GRect.empty)
  | .clip c child => restrict t c (atMap t child)
  | .transform m child => if m.det = 0 then some GRect.empty else atMap (m * t) child
  | .opacityGroup a child => if a = 0 then some GRect.empty else atMap t child
  | .container cs => children t (some GRect.empty) cs
termination_by structural d

/-- Tail-recursive sibling hull. -/
def children (t : Aff) (acc : Option IRect) (cs : List DisplayList) : Option IRect :=
  match cs with
  | [] => acc
  | d :: ds => children t (join acc (atMap t d)) ds
termination_by structural cs
end

private theorem grid (p : Px) :
    (localPoint Aff.id p).x.floor = p.1 ∧ (localPoint Aff.id p).y.floor = p.2 := by
  have hi : Aff.id.inv = Aff.id := by
    rw [← Aff.mul_id Aff.id.inv, Aff.inv_mul]
    change (Aff.translate 0 0).det ≠ 0
    rw [Aff.det_translate]
    decide
  simp only [localPoint, hi, Aff.apply_id]
  exact ⟨roundHalf_intCast _, roundHalf_intCast _⟩

private theorem outside_local (t : Aff) (r : IRect) (p : Px)
    (h : ¬ contains (localBox t r) p) : t = Aff.id ∧ ¬ r.contains ⟨p.1,p.2⟩ := by
  by_cases ht : t = Aff.id <;> simp [localBox, ht, contains] at h ⊢
  exact h

private theorem outside_restrict (t : Aff) (c : Clip) (b : Option IRect) (p : Px)
    (h : ¬ contains (restrict t c b) p) (k : UInt8) (hk : clipByte t p k c ≠ 0) :
    ¬ contains b p := by
  by_cases ht : t = Aff.id
  · subst t
    have hc : c.bounds.contains ⟨p.1,p.2⟩ := by
      apply Decidable.byContradiction
      intro hn
      apply hk
      rw [clipByte, (grid p).1, (grid p).2, Clip.cov_eq_zero_of_not_contains hn]
      simp [Rgba.premulChan, div255]
    cases b <;> simp [restrict, contains, GRect.contains_inter, hc] at h ⊢
    exact h
  · simpa [restrict, ht] using h

/-- Outside a subtree's device bounds its colour function is the identity for any
inherited clip byte and any accumulated map. -/
theorem atMap_sound (d : DisplayList) (p : Px) (t : Aff) (k : UInt8) (dst : Rgba)
    (h : ¬ contains (atMap t d) p) : eval {} t p k dst d = dst := by
  induction d using DisplayList.rec (motive_2 := fun ds =>
    ∀ (t : Aff) (k : UInt8) (dst : Rgba) (acc : Option IRect),
      ¬ contains (children t acc ds) p →
      ¬ contains acc p ∧ evalChildren {} t p k dst ds = dst) generalizing t k dst with
  | fill path rule paint | stroke path style paint =>
    rw [eval]
    exact draw_outside _ _ _ _ _ _ h
  | roundedRect r radius paint | border r radius w paint =>
    rw [eval]
    split
    · rfl
    · exact draw_outside _ _ _ _ _ _ h
  | shadow m s =>
    obtain ⟨rfl, hout⟩ := outside_local t _ p h
    rw [GRect.contains_translate_iff] at hout
    simp only [eval, (grid p).1, (grid p).2]
    rw [Blur.blurR_get_outside _ _ _ _ hout]
    apply over₈_transparent
    simp [Rgba.modulate, Rgba.premulChan, div255]
  | image img f =>
    obtain ⟨rfl, hout⟩ := outside_local t _ p h
    simp only [eval, sampleImage, (grid p).1, (grid p).2, hout, ↓reduceIte, clear_over]
  | glyphRun gs paint =>
    change ¬ (gs.foldl (addGlyph t) GRect.empty).contains ⟨p.1,p.2⟩ at h
    rw [← Array.foldl_toList] at h
    simp only [eval, ← Array.foldl_toList]
    exact (glyphs_outside t p k (samplePaint t p paint) dst _ _ h).2
  | clip c child ih =>
    simp only [eval]
    split
    · rfl
    · rename_i hk
      exact ih t _ dst (outside_restrict t c _ p h k hk)
  | transform m child ih =>
    rw [eval]
    split
    · rfl
    · rename_i hm
      exact ih _ k dst (by simpa only [atMap, hm, ↓reduceIte] using h)
  | opacityGroup a child ih =>
    simp only [eval]
    by_cases ha : a = 0
    · rw [ha, Rgba.modulate_zero, clear_over]
    · have hc := ih t 255 Rgba.transparent (by simpa only [atMap, ha, ↓reduceIte] using h)
      rw [hc]
      apply over₈_transparent
      simp [Rgba.modulate, Rgba.transparent, Rgba.premulChan, div255]
  | container cs ih => exact (ih t k dst _ h).2
  | nil => exact ⟨by assumption, rfl⟩
  | cons d ds ihd ihds =>
    rename_i t k dst acc hn
    obtain ⟨hout, heq⟩ := ihds t k dst (join acc (atMap t d)) hn
    obtain ⟨ha, hd⟩ := outside_join _ _ p hout
    exact ⟨ha, by rw [evalChildren, ihd t k dst hd, heq]⟩

end Bounds

/-- Conservative half-open device bounds, or none when no finite box is known. -/
def bounds (d : DisplayList) : Option IRect := Bounds.atMap Aff.id d

/-- R-2. A display list cannot change a pixel outside its bounds. -/
theorem bounds_sound (d : DisplayList) (p : Px) (c : Rgba)
    (h : ¬ Bounds.contains d.bounds p) : ⟦d⟧ p c = c :=
  Bounds.atMap_sound d p Aff.id 255 c h

end LeanGtk.DisplayList
