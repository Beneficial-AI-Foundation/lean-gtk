import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Tree.Paint
import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.ImageRow
import LeanGtk.Graphics.Fast.Solid
import LeanGtk.Graphics.Fast.SolidRow

/-! # Span renderer (Plan.md §4.3 R-1, R-6, R-7, R-9, §8.4 P-1)

Compose surface operations in document order. Each mask bounds its own
source-over pass, so adjacent glyphs no longer visit one another's pixels.
A fully covered solid rectangle is one bulk fill. In a clip of one rectangle, other
solid paint and nearest-filtered images run closure-free row loops. The initial pass through
the damage region normalizes even noncanonical input bytes, as required by
the reference for empty lists and transparent paint. A premultiplication
proof lets a fresh surface omit this pass without scanning its bytes.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spans
open DisplayList

/-- Prepare an operation for an otherwise unhandled command, with an
erased proof that it implements the command at every pixel. -/
abbrev Prepare := (d : DisplayList) → {op : Px → Rgba → Rgba // op = ⟦d⟧}

private abbrev Fn := Px → Rgba → Rgba

private def after (clip : IRegion) (g f : Fn) : Fn := fun p dst =>
  if clip.contains ⟨p.1,p.2⟩ then g p (f p dst) else f p dst

private def Sub (a b : IRegion) := ∀ p, a.contains p → b.contains p

private theorem smaller (a : IRegion) (r : IRect) : Sub (a ∩ .ofRect r) a :=
  fun p h => ((GRegion.contains_inter _ _ p).mp h).1

private theorem map_after (s : Surface) (outer clip : IRegion) (f g op : Fn)
    (sub : Sub clip outer) (hit : ∀ p : Px, clip.contains ⟨p.1,p.2⟩ → s.InB p.1 p.2 →
      ∀ c, op p c = g p c) :
    (s.mapRegion outer f).mapRegion clip op = s.mapRegion outer (after clip g f) := by
  apply Surface.ext_chanAt (by simp) (by simp)
  intro x y k hk
  have hi : (s.mapRegion outer f).InB x y ↔ s.InB x y := by simp [Surface.InB]
  simp only [Surface.chanAt_mapRegion _ _ _ _ _ hk,Surface.get_mapRegion,hi,after]
  by_cases hc : clip.contains ⟨x,y⟩
  · have ho := sub _ hc
    by_cases hb : s.InB x y
    · simp only [hc,ho,hb,and_self,↓reduceIte,hit (x,y) hc hb]
    · simp [hb]
  · simp [hc]

private def full (b : ByteArray) : Nat → Bool
  | 0 => true
  | n+1 => Buf.rd b n == 255 && full b n

private theorem full_read (b : ByteArray) (n i : Nat) (h : full b n) (hi : i < n) :
    Buf.rd b i = 255 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [full,Bool.and_eq_true,beq_iff_eq] at h
    by_cases eq : i = n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem full_get (m : Mask) (h : full m.data m.data.size)
    (x y : Int) (inside : m.bounds.contains ⟨x,y⟩) : m.get x y = 255 := by
  rw [Mask.get,Buf.ite_pos inside]
  simp only [Mask.bounds,GRect.contains] at inside
  exact full_read _ _ _ h (m.idx_lt (by omega) (by omega))

private def source (m : Mask) (paint : Paint) (p : Px) : Rgba :=
  let k := m.get p.1 p.2
  if k == 0 then .transparent else
  let c := samplePaint Aff.id p paint
  if k == 255 then c else c.modulate k

private theorem source_eq (m : Mask) (paint : Paint) (p : Px) :
    source m paint p = (samplePaint Aff.id p paint).modulate (m.get p.1 p.2) := by
  unfold source
  dsimp only
  split
  · rename_i h; rw [eq_of_beq h,Rgba.modulate_zero]
  split
  · rename_i h; rw [eq_of_beq h,Rgba.modulate_full]
  · rfl

private def stamp (clip : IRegion) (m : Mask) (paint : Paint) (s : Surface) : Surface :=
  let active := clip ∩ GRegion.ofRect m.bounds
  match active.rects, paint with
  | [r],.solid c =>
    if c.a == 255 && full m.data m.data.size then FastSolid.fillRect s r c
    else SolidRow.rows s r m c
  | _,_ => Blend.rows s active (source m paint)

private theorem stamp_eq (clip : IRegion) (m : Mask) (paint : Paint) (s : Surface) :
    stamp clip m paint s = s.mapRegion (clip ∩ .ofRect m.bounds)
      (fun p d => over₈ (source m paint p) d) := by
  unfold stamp
  dsimp only
  split
  · rename_i r c hr
    have single : clip ∩ .ofRect m.bounds = .ofRect r := by
      cases h : clip ∩ .ofRect m.bounds; simp_all [GRegion.ofRect]
    split
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      rw [FastSolid.fillRect_eq]
      apply Surface.ext_chanAt (by simp) (by simp)
      intro x y k hk
      rw [Surface.chanAt_fillRect _ _ _ _ _ hk,Surface.chanAt_mapRegion _ _ _ _ _ hk]
      have eq : (clip ∩ .ofRect m.bounds).contains ⟨x,y⟩ ↔ r.contains ⟨x,y⟩ := by
        simp [GRegion.contains,hr]
      simp only [← eq]
      split
      · rename_i inside
        have hm := (GRegion.contains_ofRect _ _).mp
          (((GRegion.contains_inter _ _ _).mp inside.1).2)
        simp only [source_eq,samplePaint,full_get m ok.2 x y hm,Rgba.modulate_full,
          over₈_opaque c _ ok.1]
      · rfl
    · rw [SolidRow.rows_eq, single]
      simp only [source_eq, samplePaint]
  · exact Blend.rows_eq ..

/-- A single clip rectangle and the grid of an unreflected axis-aligned transform. Other
draws keep the prepared operation, which culls by the image box. -/
private def placed? (clip : IRegion) (m : Aff) :
    Option {q : IRect × FastNearest.Grid //
      clip = .ofRect q.1 ∧ FastNearest.prepare? m = some q.2} :=
  match clip with
  | ⟨[r]⟩ =>
    match FastNearest.prepare? m with
    | some g => if 0 < g.x.step then some ⟨(r,g),rfl,rfl⟩ else none
    | none => none
  | _ => none

/-- An untransformed nearest image. -/
private def picture (clip : IRegion) (img : Image) (s : Surface) : Surface :=
  match clip with
  | ⟨[r]⟩ => ImageRow.rows s r ImageRow.identity img
  | _ => Blend.rows s clip (fun p => img.get p.1 p.2)

private theorem picture_eq (clip : IRegion) (img : Image) (s : Surface) :
    picture clip img s = s.mapRegion clip fun p d => over₈ (img.get p.1 p.2) d := by
  unfold picture
  split
  · exact ImageRow.plain_eq ..
  · exact Blend.rows_eq ..

private theorem placed_eq {m : Aff} {g : FastNearest.Grid} (found : FastNearest.prepare? m = some g)
    (img : Image) (p : Px) (d : Rgba) :
    over₈ (g.sample p img) d = ⟦transform m (.image img .nearest)⟧ p d := by
  have det : m.det ≠ 0 := by
    unfold FastNearest.prepare? at found
    split at found
    · exact (by assumption : m.b = 0 ∧ m.c = 0 ∧ m.det ≠ 0).2.2
    · contradiction
  simp only [FastNearest.sample_eq found, denote, eval, det, ite_false, Aff.mul_id,
    Rgba.modulate_full]

private def shape (clip : IRegion) (paint : Paint) (es : Array Raster.Edge)
    (rule : FillRule) (s : Surface) : Surface :=
  stamp clip (Raster.Sparse.fill es rule (clip.bounds ∩ s.bounds)) paint s

private def ink (paint : Paint) (es : Array Raster.Edge) (rule : FillRule) : Fn :=
  fun p dst => draw {} p 255 dst (samplePaint Aff.id p paint) es rule

private theorem shape_eq (s : Surface) (outer clip : IRegion) (f : Fn) (sub : Sub clip outer)
    (paint : Paint) (es : Array Raster.Edge) (rule : FillRule) :
    shape clip paint es rule (s.mapRegion outer f) =
    s.mapRegion outer (after clip (ink paint es rule) f) := by
  have hb : (s.mapRegion outer f).bounds = s.bounds := by simp [Surface.bounds]
  rw [shape,hb,stamp_eq,Raster.Sparse.fill_eq]
  let m := Raster.fill es rule (clip.bounds ∩ s.bounds)
  let g : Fn := fun p dst => over₈ (source m paint p) dst
  rw [map_after s outer _ f g _ (fun p h => sub p (smaller _ _ p h)) (by intros; rfl)]
  change s.mapRegion outer (after (clip ∩ .ofRect m.bounds) g f) = _
  apply Surface.ext_chanAt (by simp) (by simp)
  intro x y k hk
  rw [Surface.chanAt_mapRegion _ _ _ _ _ hk,Surface.chanAt_mapRegion _ _ _ _ _ hk]
  split
  · rename_i inside
    simp only [after,GRegion.contains_inter,GRegion.contains_ofRect]
    by_cases h : clip.contains ⟨x,y⟩
    · have hw : (clip.bounds ∩ s.bounds).contains ⟨x,y⟩ :=
        (GRect.contains_inter _ _ _).mpr ⟨GRegion.contains_bounds _ _ h,inside.2⟩
      have hp : (pixelBox (x,y)).contains ⟨x,y⟩ := by simp [pixelBox,GRect.contains]; omega
      have eq : ink paint es rule (x,y) = g (x,y) := by
        funext c
        simp only [g,m,source_eq,ink,draw,Raster.fill_eq_spec,coverage,Raster.Coverage.spec,
          hw,hp,↓reduceIte,Rgba.premulChan_opaque]
      rw [eq]
      by_cases hm : m.bounds.contains ⟨x,y⟩
      · simp only [h,hm,and_self,↓reduceIte]
      · simp only [h,hm,and_false,↓reduceIte,g,source_eq,Mask.get_of_not_contains hm,
          Rgba.modulate_zero]
        rw [over₈_transparent _ _ rfl]
    · simp only [h,false_and,↓reduceIte]
  · rfl

private theorem fold_eq {α : Type} (s : Surface) (outer clip : IRegion)
    (act : α → Surface → Surface) (meaning : α → Fn)
    (correct : ∀ a f, act a (s.mapRegion outer f) =
      s.mapRegion outer (after clip (meaning a) f)) (xs : List α) (f : Fn) :
    xs.foldl (fun acc a => act a acc) (s.mapRegion outer f) =
      s.mapRegion outer (after clip (fun p d => xs.foldl (fun bg a => meaning a p bg) d) f) := by
  induction xs generalizing f with
  | nil =>
    have eq : after clip (fun _ d => d) f = f := by funext p c; simp [after]
    exact congrArg (s.mapRegion outer) eq.symm
  | cons a xs ih =>
    rw [List.foldl_cons,correct,ih]
    apply congrArg (s.mapRegion outer)
    funext p c
    simp only [after,List.foldl_cons]
    split <;> rfl

private def glyph (paint : Paint) (g : OutlineGlyph) : Fn :=
  ink paint (edges {} (g.placement * Aff.id) g.outline) .nonzero

-- The blurred and moved mask of a shadow, built once for all its pixels.
private def shade (clip : IRegion) (m : Mask) (style : Shadow) (s : Surface) : Surface :=
  stamp clip ((Blur.blurR style.radius m).shift style.dx style.dy) (.solid style.color) s

private theorem shade_eq (s : Surface) (outer clip : IRegion) (f : Fn) (sub : Sub clip outer)
    (m : Mask) (style : Shadow) :
    shade clip m style (s.mapRegion outer f) =
      s.mapRegion outer (after clip ⟦.shadow m style⟧ f) := by
  rw [shade,stamp_eq]
  generalize hm : (Blur.blurR style.radius m).shift style.dx style.dy = moved
  let g : Fn := fun p dst => over₈ (source moved (.solid style.color) p) dst
  have same : ⟦.shadow m style⟧ = g := by
    funext p dst
    have hi : Aff.id.inv = Aff.id := by
      rw [← Aff.mul_id Aff.id.inv,Aff.inv_mul]
      change (Aff.translate 0 0).det ≠ 0
      rw [Aff.det_translate]
      decide
    have hx : (Gradient.pixelCentre p.1 p.2).x.floor = p.1 := roundHalf_intCast _
    have hy : (Gradient.pixelCentre p.1 p.2).y.floor = p.2 := roundHalf_intCast _
    simp only [denote,eval,g,source_eq,samplePaint,localPoint,hi,Aff.apply_id,hx,hy,← hm,
      Mask.shift_get,Rgba.premulChan_opaque]
  rw [same,map_after s outer _ f g _ (fun p h => sub p (smaller _ _ p h)) (by intros; rfl)]
  apply congrArg (s.mapRegion outer)
  funext p c
  simp only [after,GRegion.contains_inter,GRegion.contains_ofRect]
  by_cases h : clip.contains ⟨p.1,p.2⟩
  · by_cases hb : moved.bounds.contains ⟨p.1,p.2⟩
    · simp only [h,hb,and_self,↓reduceIte]
    · simp only [h,hb,and_false,↓reduceIte,g,source_eq,Mask.get_of_not_contains hb,
        Rgba.modulate_zero]
      rw [over₈_transparent _ _ rfl]
  · simp only [h,false_and,↓reduceIte]

private def run (prep : Prepare) (clip : IRegion) (d : DisplayList) (s : Surface) : Surface :=
  match d with
  | .clip (.rect r) child => run prep (clip ∩ .ofRect r) child s
  | .container cs => cs.attach.foldl (fun dst c => run prep clip c.val dst) s
  | .image img .nearest => picture clip img s
  | .transform m (.image img .nearest) =>
    match placed? clip m with
    | some q => ImageRow.rows s q.val.1 q.val.2 img
    | none => s.mapRegion clip (prep (.transform m (.image img .nearest))).val
  | .fill path rule paint => shape clip paint (edges {} Aff.id path) rule s
  | .stroke path style paint =>
    shape clip paint (Raster.Stroke.strokePath {} Aff.id style path) .nonzero s
  | .roundedRect r radius paint =>
    if r.IsEmpty then s else shape clip paint (edges {} Aff.id (Path.ofRoundedRect r radius)) .nonzero s
  | .border r radius width paint =>
    if r.IsEmpty ∨ width ≤ 0 then s else
      shape clip paint (edges {} Aff.id (borderPath r radius width)) .evenOdd s
  | .glyphRun gs paint =>
    gs.foldl (fun dst g => shape clip paint (edges {} (g.placement * Aff.id) g.outline) .nonzero dst) s
  | .shadow m style => shade clip m style s
  | other => s.mapRegion clip (prep other).val
termination_by sizeOf d
decreasing_by
  all_goals simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

private theorem children (cs : List DisplayList) (p : Px) (dst : Rgba) :
    cs.attach.foldl (fun bg c => ⟦c.val⟧ p bg) dst = ⟦container cs⟧ p dst := by
  have h : cs.attach.map Subtype.val = cs := by simp
  rw [← List.foldl_map (f := Subtype.val) (g := fun bg c => ⟦c⟧ p bg),h]
  clear h
  induction cs generalizing dst with
  | nil => simp
  | cons d ds ih => rw [List.foldl_cons,ih,denote_cons]

private theorem run_eq (prep : Prepare) (s : Surface) (outer clip : IRegion) (sub : Sub clip outer)
    (d : DisplayList) (f : Fn) :
    run prep clip d (s.mapRegion outer f) = s.mapRegion outer (after clip ⟦d⟧ f) := by
  rw [run.eq_def]
  split
  · next r child =>
    rw [run_eq prep s outer _ (fun p h => sub p (smaller clip r p h)) child f]
    apply congrArg (s.mapRegion outer)
    funext p dst
    simp only [after,GRegion.contains_inter,GRegion.contains_ofRect,denote_clip_rect]
    split <;> split <;> grind
  · next cs =>
    rw [fold_eq s outer clip (fun c => run prep clip c.val) (fun c => ⟦c.val⟧)
      (fun c g => run_eq prep s outer clip sub c.val g) cs.attach f]
    simp only [children]
  · rw [picture_eq]
    apply map_after _ _ _ _ _ _ sub
    intros; simp only [denote,eval,PaintedTree.nearest_id,Rgba.modulate_full]
  · next m img =>
    split
    · next q _ =>
      obtain ⟨⟨r,g⟩,only,found⟩ := q
      dsimp only at only found ⊢
      rw [ImageRow.rows_eq, ← only]
      exact map_after _ _ _ _ _ _ sub (by intros; exact placed_eq found ..)
    · rw [(prep _).property]
      exact map_after s outer clip f _ _ sub (by intros; rfl)
  · exact shape_eq s outer clip f sub _ _ _
  · exact shape_eq s outer clip f sub _ _ _
  · split
    · rename_i h
      apply congrArg (s.mapRegion outer)
      funext p c
      simp only [after,denote,eval,h,↓reduceIte,ite_self]
    · rename_i h
      conv => rhs; arg 3; ext p c; simp only [after,denote,eval,h,↓reduceIte]
      exact shape_eq s outer clip f sub _ _ _
  · split
    · rename_i h
      apply congrArg (s.mapRegion outer)
      funext p c
      simp only [after,denote,eval,h,↓reduceIte,ite_self]
    · rename_i h
      conv => rhs; arg 3; ext p c; simp only [after,denote,eval,h,↓reduceIte]
      exact shape_eq s outer clip f sub _ _ _
  · next gs paint =>
    rw [← Array.foldl_toList]
    conv => rhs; arg 3; ext p c; simp only [after,denote,eval,← Array.foldl_toList]
    exact fold_eq s outer clip
      (fun (g : OutlineGlyph) => shape clip paint (edges {} (g.placement * Aff.id) g.outline) .nonzero)
      (glyph paint) (fun g acc => shape_eq s outer clip acc sub paint
        (edges {} (g.placement * Aff.id) g.outline) .nonzero) gs.toList f
  · exact shade_eq s outer clip f sub _ _
  · rw [(prep d).property]
    exact map_after s outer clip f _ _ sub (by intros; rfl)
termination_by sizeOf d
decreasing_by
  all_goals subst d; simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

-- An opacity group needs its complete layer before blending. Preserve
-- the prepared renderer for these trees instead of allocating a layer.
private def layered (d : DisplayList) : Bool :=
  match d with
  | .opacityGroup .. => true
  | .clip (.rect _) child => layered child
  | .container cs => cs.attach.any (fun c => layered c.val)
  | _ => false
termination_by sizeOf d
decreasing_by
  all_goals simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

/-- Draw commands in order, invoking the supplied compiler for transforms
and other commands outside the span kernels. -/
def renderWith (prep : Prepare) (t : PaintedTree) (clip : IRegion) (s : Surface) : Surface :=
  let d := t.displayList
  if layered d then t.render clip s else
  run prep clip d (Blend.rows s clip (fun _ => Rgba.transparent))

/-- Any certified command compiler can participate in this substitution. -/
theorem renderWith_eq (prep : Prepare) : PaintedTree.render = renderWith prep := by
  funext t clip s
  unfold renderWith
  dsimp only
  split
  · rfl
  rw [PaintedTree.render_eq,LeanGtk.render,Blend.rows_eq,Blend.rowsRef,
    run_eq prep s clip clip (fun _ h => h)]
  apply Surface.ext_chanAt (by simp) (by simp)
  intro x y k hk
  rw [Surface.chanAt_mapRegion _ _ _ _ _ hk,Surface.chanAt_mapRegion _ _ _ _ _ hk]
  split
  · rename_i h
    simp only [after,h.1,↓reduceIte,over₈_transparent Rgba.transparent _ rfl]
  · rfl

/-- Standalone span renderer using the interpreter for other commands. -/
def render : PaintedTree → IRegion → Surface → Surface :=
  renderWith (fun d => ⟨⟦d⟧,rfl⟩)

/-- Full prepared render equality, with arbitrary input bytes and regions. -/
theorem render_eq : PaintedTree.render = render :=
  renderWith_eq _

/-- Use prepared image grids alongside span and blend kernels. -/
def renderGrid : PaintedTree → IRegion → Surface → Surface :=
  renderWith GridDraw.prepare

/-- The combined renderer preserves every surface byte. -/
theorem renderGrid_eq : PaintedTree.render = renderGrid :=
  renderWith_eq GridDraw.prepare

private theorem normalize_eq (clip : IRegion) (s : Surface) (hs : s.Premul) :
    Blend.rows s clip (fun _ => Rgba.transparent) = s := by
  rw [Blend.rows_eq,Blend.rowsRef]
  apply Surface.ext_chanAt (by simp) (by simp)
  intro x y k hk
  rw [Surface.chanAt_mapRegion _ _ _ _ _ hk]
  split
  · rw [over₈_transparent _ _ rfl,Surface.get_chan_of_premul hs _ _ hk]
  · rfl

/-- Use the certified canvas directly. Group opacity keeps the complete
prepared layer, and other trees start their span passes on the input. -/
def renderPremul (t : PaintedTree) (clip : IRegion) (s : Surface) (_ : s.Premul) : Surface :=
  let d := t.displayList
  if layered d then t.render clip s else run GridDraw.prepare clip d s

/-- The skipped transparent pass could only normalize raw channels.
Premultiplication already guarantees exactly those bytes. -/
theorem renderPremul_eq (t : PaintedTree) (clip : IRegion) (s : Surface) (hs : s.Premul) :
    t.render clip s = renderPremul t clip s hs := by
  rw [renderGrid_eq]
  simp only [renderGrid,renderWith,renderPremul,normalize_eq clip s hs]

/-- A bulk solid clear is premultiplied by construction, including a
partially transparent background. No runtime validation is needed. -/
def renderFresh (t : PaintedTree) (clip : IRegion) (w h : Nat) (bg : Rgba) : Surface :=
  renderPremul t clip (FastSolid.image w h bg) (by
    rw [FastSolid.image_eq]
    exact Image.ofFn_premul _ _ _)

/-- Rendering a fresh solid canvas this way preserves every surface byte. -/
theorem renderFresh_eq (t : PaintedTree) (clip : IRegion) (w h : Nat) (bg : Rgba) :
    t.render clip (FastSolid.image w h bg) = renderFresh t clip w h bg :=
  renderPremul_eq ..

end LeanGtk.Spans
