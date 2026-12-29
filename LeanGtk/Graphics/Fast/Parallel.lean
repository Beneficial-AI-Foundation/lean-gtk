import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Graphics.Fast.Solid
import LeanGtk.Graphics.Fast.SolidRow

/-! # Parallel band rasterisation (Plan.md §4.12 P-4, §8.4 "cores")

Cut the rows touched by the clip into horizontal bands, render each band
in a pure `Task` and copy the results back in bulk. A band is a small
surface with an origin. Geometry, masks, paints and clips keep their
device coordinates and only surface accesses subtract the origin, so no
display list is ever translated (translation is not exact near the raster
coordinate limit).

The caller's surface is never captured by a task. An object that a task
has seen is marked multi-threaded for the rest of its life, and the
runtime then treats it as shared at every write. Each task receives a
copy of its own rows instead, and the join writes into the original.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Parallel
open DisplayList Surface

private abbrev Fn := Px → Rgba → Rgba

/-- Express a device region in the coordinates of a band starting at row `oy`. -/
def lift (oy : Nat) (clip : IRegion) : IRegion := clip.translate ⟨0,-(oy : Int)⟩

/-- A band pixel is in the lifted region when its device pixel is in the original. -/
theorem contains_lift (oy : Nat) (clip : IRegion) (x y : Int) :
    (lift oy clip).contains ⟨x,y⟩ ↔ clip.contains ⟨x,y+oy⟩ := by
  have h := GRegion.contains_translate clip ⟨0,-(oy : Int)⟩ ⟨x,y+oy⟩
  have e : (⟨x,y+oy⟩ : GPoint Int) + ⟨0,-(oy : Int)⟩ = ⟨x,y⟩ := by
    change (⟨x+0,y+oy+(-(oy : Int))⟩ : GPoint Int) = _
    congr 1 <;> omega
  rwa [e] at h

/-- Apply a device-space colour operation to a band. -/
def paintAt (f : Px → Rgba → Rgba) (oy : Nat) (clip : IRegion) (s : Surface) : Surface :=
  s.mapRegion (lift oy clip) fun p => f (p.1,p.2+oy)

/-- The reference band renderer: the display list's meaning at device pixels. -/
def renderAt (d : DisplayList) : Nat → IRegion → Surface → Surface := paintAt ⟦d⟧

/-- The raw bytes of a painted band. -/
theorem chan_paintAt (f : Px → Rgba → Rgba) (oy : Nat) (clip : IRegion) (s : Surface)
    (x y : Int) {k : Nat} (hk : k < 4) :
    (paintAt f oy clip s).chanAt x y k =
      if clip.contains ⟨x,y+oy⟩ ∧ s.InB x y then (f (x,y+oy) (s.get x y)).chan k
      else s.chanAt x y k := by
  simp only [paintAt,chanAt_mapRegion _ _ _ _ _ hk,contains_lift]

/-- A band at the origin is an ordinary clipped render. -/
theorem renderAt_zero (d : DisplayList) (clip : IRegion) (s : Surface) :
    renderAt d 0 clip s = render d clip s := by
  apply ext_chanAt (by simp [renderAt,paintAt]) (by simp [renderAt,paintAt])
  intro x y k hk
  rw [renderAt,chan_paintAt _ _ _ _ _ _ hk,render,chanAt_mapRegion _ _ _ _ _ hk]
  simp

/-! ## Span kernels with a band origin -/

-- Pixels that a skipped or transparent draw may leave alone byte for byte.
private def Clean (oy : Nat) (clip : IRegion) (s : Surface) : Prop :=
  ∀ x y, clip.contains ⟨x,y+oy⟩ → ∀ k, k < 3 →
    (s.chanAt x y k).toNat ≤ (s.chanAt x y 3).toNat

private theorem Clean.of_premul {s : Surface} (hp : s.Premul) (oy : Nat) (clip : IRegion) :
    Clean oy clip s := fun x y _ => hp x y

private theorem Clean.chan {oy : Nat} {clip : IRegion} {s : Surface} (h : Clean oy clip s)
    {x y : Int} (hc : clip.contains ⟨x,y+oy⟩) {k : Nat} (hk : k < 4) :
    (s.get x y).chan k = s.chanAt x y k := by
  match k, hk with
  | 0, _ => exact clampTo_of_le (h x y hc 0 (by decide))
  | 1, _ => exact clampTo_of_le (h x y hc 1 (by decide))
  | 2, _ => exact clampTo_of_le (h x y hc 2 (by decide))
  | 3, _ => rfl

private theorem Clean.paint {oy : Nat} {clip : IRegion} {s : Surface} (h : Clean oy clip s)
    (f : Fn) (c : IRegion) : Clean oy clip (paintAt f oy c s) := by
  intro x y hc k hk
  rw [chan_paintAt _ _ _ _ _ _ (by omega),chan_paintAt _ _ _ _ _ _ (by decide)]
  split
  · exact Rgba.chan_le _ _
  · exact h x y hc k hk

private theorem Clean.inter {oy : Nat} {clip : IRegion} {s : Surface} (h : Clean oy clip s)
    (r : IRect) : Clean oy (clip ∩ .ofRect r) s :=
  fun x y hc => h x y ((GRegion.contains_inter _ _ _).mp hc).1

-- Narrowing the clip is harmless where the operation is the identity.
private theorem narrow {oy : Nat} {a b : IRegion} {s : Surface} (h : Clean oy b s)
    (f g : Fn) (sub : ∀ p, a.contains p → b.contains p)
    (hit : ∀ x y, a.contains ⟨x,y+oy⟩ → s.InB x y → ∀ c, f (x,y+oy) c = g (x,y+oy) c)
    (miss : ∀ x y, b.contains ⟨x,y+oy⟩ → ¬ a.contains ⟨x,y+oy⟩ → s.InB x y →
      ∀ c, g (x,y+oy) c = c) :
    paintAt f oy a s = paintAt g oy b s := by
  apply ext_chanAt (by simp [paintAt]) (by simp [paintAt])
  intro x y k hk
  rw [chan_paintAt _ _ _ _ _ _ hk,chan_paintAt _ _ _ _ _ _ hk]
  by_cases hb : s.InB x y
  · by_cases ha : a.contains ⟨x,y+oy⟩
    · simp only [ha,sub _ ha,hb,and_self,↓reduceIte,hit x y ha hb]
    · by_cases hc : b.contains ⟨x,y+oy⟩
      · simp only [ha,hc,hb,and_true,↓reduceIte,miss x y hc ha hb,h.chan hc hk]
      · simp only [ha,hc,false_and,↓reduceIte]
  · simp only [hb,and_false,↓reduceIte]

private theorem compose (f g : Fn) (oy : Nat) (clip : IRegion) (s : Surface) :
    paintAt g oy clip (paintAt f oy clip s) = paintAt (fun p c => g p (f p c)) oy clip s := by
  apply ext_chanAt (by simp [paintAt]) (by simp [paintAt])
  intro x y k hk
  have hb : (paintAt f oy clip s).InB x y ↔ s.InB x y := by simp [paintAt,InB]
  rw [chan_paintAt _ _ _ _ _ _ hk,chan_paintAt (fun p c => g p (f p c)) _ _ _ _ _ hk]
  simp only [hb]
  split
  · rename_i h
    have e : (paintAt f oy clip s).get x y = f (x,y+oy) (s.get x y) :=
      get_eq_of_chan fun j hj => by rw [chan_paintAt _ _ _ _ _ _ hj,Buf.ite_pos h]
    rw [e]
  · rename_i h
    rw [chan_paintAt _ _ _ _ _ _ hk,Buf.ite_neg h]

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

private def stamp (oy : Nat) (clip : IRegion) (m : Mask) (paint : Paint) (s : Surface) : Surface :=
  let active := lift oy (clip ∩ GRegion.ofRect m.bounds)
  match active.rects, paint with
  | [r],.solid c =>
    if c.a == 255 && full m.data m.data.size then FastSolid.fillRect s r c
    else SolidRow.rowsIn s r (.ofMask m oy) c
  | _,_ => Blend.rows s active fun p => source m paint (p.1,p.2+oy)

private theorem stamp_eq (oy : Nat) (clip : IRegion) (m : Mask) (paint : Paint) (s : Surface) :
    stamp oy clip m paint s =
      paintAt (fun p d => over₈ (source m paint p) d) oy (clip ∩ .ofRect m.bounds) s := by
  unfold stamp
  dsimp only
  split
  · rename_i r c hr
    split
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      rw [FastSolid.fillRect_eq]
      apply ext_chanAt (by simp [paintAt]) (by simp [paintAt])
      intro x y k hk
      rw [chanAt_fillRect _ _ _ _ _ hk,chan_paintAt _ _ _ _ _ _ hk]
      have eq : (clip ∩ .ofRect m.bounds).contains ⟨x,y+oy⟩ ↔ r.contains ⟨x,y⟩ := by
        rw [← contains_lift]
        simp [GRegion.contains,hr]
      simp only [← eq]
      split
      · rename_i inside
        have hm := (GRegion.contains_ofRect _ _).mp
          (((GRegion.contains_inter _ _ _).mp inside.1).2)
        simp only [source_eq,samplePaint,full_get m ok.2 x _ hm,Rgba.modulate_full,
          over₈_opaque c _ ok.1]
      · rfl
    · have single : lift oy (clip ∩ .ofRect m.bounds) = .ofRect r := by
        cases h : lift oy (clip ∩ .ofRect m.bounds); simp_all [GRegion.ofRect]
      rw [SolidRow.rowsIn_eq,paintAt,single]
      simp only [source_eq,samplePaint,SolidRow.Cover.get_ofMask]
  · exact Blend.rows_eq ..

-- Device rows covered by a band.
private def window (oy : Nat) (s : Surface) : IRect := ⟨0,oy,s.w,oy+s.h⟩

private theorem in_window {oy : Nat} {s : Surface} {x y : Int} (h : s.InB x y) :
    (window oy s).contains ⟨x,y+oy⟩ := by
  unfold InB at h
  simp only [window,GRect.contains]
  omega

private def shape (oy : Nat) (clip : IRegion) (paint : Paint) (es : Array Raster.Edge)
    (rule : FillRule) (s : Surface) : Surface :=
  stamp oy clip (Raster.Sparse.fill es rule (clip.bounds ∩ window oy s)) paint s

private def ink (paint : Paint) (es : Array Raster.Edge) (rule : FillRule) : Fn :=
  fun p dst => draw {} p 255 dst (samplePaint Aff.id p paint) es rule

private theorem shape_eq (oy : Nat) (clip : IRegion) (paint : Paint) (es : Array Raster.Edge)
    (rule : FillRule) (s : Surface) (hs : Clean oy clip s) :
    shape oy clip paint es rule s = paintAt (ink paint es rule) oy clip s := by
  rw [shape,stamp_eq,Raster.Sparse.fill_eq]
  let m := Raster.fill es rule (clip.bounds ∩ window oy s)
  have eq (x y : Int) (hc : clip.contains ⟨x,y+oy⟩) (hb : s.InB x y) (c : Rgba) :
      over₈ (source m paint (x,y+oy)) c = ink paint es rule (x,y+oy) c := by
    have hw : (clip.bounds ∩ window oy s).contains ⟨x,y+oy⟩ :=
      (GRect.contains_inter _ _ _).mpr ⟨GRegion.contains_bounds _ _ hc,in_window hb⟩
    have hp : (pixelBox (x,y+oy)).contains ⟨x,y+oy⟩ := by
      simp [pixelBox,GRect.contains]; omega
    simp only [m,source_eq,ink,draw,Raster.fill_eq_spec,coverage,Raster.Coverage.spec,
      hw,hp,↓reduceIte,Rgba.premulChan_opaque]
  refine narrow hs _ _ (fun p h => ((GRegion.contains_inter _ _ _).mp h).1) ?_ ?_
  · exact fun x y ha hb => eq x y ((GRegion.contains_inter _ _ _).mp ha).1 hb
  · intro x y hc ha hb c
    rw [← eq x y hc hb c]
    have hm : ¬ m.bounds.contains ⟨x,y+oy⟩ := fun hm =>
      ha ((GRegion.contains_inter _ _ _).mpr ⟨hc,(GRegion.contains_ofRect _ _).mpr hm⟩)
    simp only [source_eq,Mask.get_of_not_contains hm,Rgba.modulate_zero]
    exact over₈_transparent _ _ rfl

private theorem paint_id {oy : Nat} {clip : IRegion} {s : Surface} (hs : Clean oy clip s) :
    paintAt (fun _ c => c) oy clip s = s := by
  apply ext_chanAt (by simp [paintAt]) (by simp [paintAt])
  intro x y k hk
  rw [chan_paintAt _ _ _ _ _ _ hk]
  split
  · rename_i h; exact hs.chan h.1 hk
  · rfl

private theorem fold_eq {α : Type} (oy : Nat) (clip : IRegion)
    (act : α → Surface → Surface) (meaning : α → Fn)
    (correct : ∀ a s, Clean oy clip s → act a s = paintAt (meaning a) oy clip s)
    (xs : List α) (s : Surface) (hs : Clean oy clip s) :
    xs.foldl (fun acc a => act a acc) s =
      paintAt (fun p c => xs.foldl (fun bg a => meaning a p bg) c) oy clip s := by
  induction xs generalizing s with
  | nil => exact (paint_id hs).symm
  | cons a xs ih =>
    rw [List.foldl_cons,correct a s hs,ih _ (hs.paint _ _),compose]
    rfl

-- One flattened pass for the operations outside the span kernels. The
-- argument is an already prepared operation, never a function to prepare.
@[noinline] private def pointwise (op : Fn) (oy : Nat) (clip : IRegion) (s : Surface) : Surface :=
  paintAt op oy clip s

private def composite (oy : Nat) (clip : IRegion) (a : UInt8) (layer s : Surface) : Surface :=
  Blend.rows s (lift oy clip) fun p => (layer.get p.1 p.2).modulate a

private def clear (s : Surface) : Surface := FastSolid.image s.w s.h .transparent

private theorem clear_premul (s : Surface) : (clear s).Premul := by
  rw [clear,FastSolid.image_eq]
  exact Image.ofFn_premul _ _ _

private def run (oy : Nat) (clip : IRegion) (d : DisplayList) (s : Surface) : Surface :=
  match d with
  | .clip (.rect r) child =>
    let inner := clip ∩ .ofRect r
    if inner.isEmpty then s else run oy inner child s
  | .container cs => cs.attach.foldl (fun dst c => run oy clip c.val dst) s
  | .opacityGroup a child => composite oy clip a (run oy clip child (clear s)) s
  | .image img .nearest => Blend.rows s (lift oy clip) fun p => img.get p.1 (p.2+oy)
  | .fill path rule paint => shape oy clip paint (edges {} Aff.id path) rule s
  | .stroke path style paint =>
    shape oy clip paint (Raster.Stroke.strokePath {} Aff.id style path) .nonzero s
  | .roundedRect r radius paint =>
    if r.IsEmpty then s else
      shape oy clip paint (edges {} Aff.id (Path.ofRoundedRect r radius)) .nonzero s
  | .border r radius width paint =>
    if r.IsEmpty ∨ width ≤ 0 then s else
      shape oy clip paint (edges {} Aff.id (borderPath r radius width)) .evenOdd s
  | .glyphRun gs paint =>
    gs.foldl (fun dst g =>
      shape oy clip paint (edges {} (g.placement * Aff.id) g.outline) .nonzero dst) s
  | other => pointwise (GridDraw.prepare other).val oy clip s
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

private theorem run_eq (oy : Nat) (clip : IRegion) (d : DisplayList) (s : Surface)
    (hs : Clean oy clip s) : run oy clip d s = renderAt d oy clip s := by
  rw [run.eq_def]
  split
  · next r child =>
    dsimp only
    have step : renderAt child oy (clip ∩ .ofRect r) s =
        renderAt (.clip (.rect r) child) oy clip s := by
      refine narrow hs _ _ (fun p h => ((GRegion.contains_inter _ _ _).mp h).1) ?_ ?_
      · intro x y h _ c
        rw [denote_clip_rect,Buf.ite_pos ((GRegion.contains_ofRect _ _).mp
          ((GRegion.contains_inter _ _ _).mp h).2)]
      · intro x y hc h _ c
        rw [denote_clip_rect,Buf.ite_neg fun hr => h ((GRegion.contains_inter _ _ _).mpr
          ⟨hc,(GRegion.contains_ofRect _ _).mpr hr⟩)]
    split
    · rename_i empty
      rw [← step]
      apply ext_chanAt (by simp [renderAt,paintAt]) (by simp [renderAt,paintAt])
      intro x y k hk
      rw [renderAt,chan_paintAt _ _ _ _ _ _ hk,
        Buf.ite_neg fun h => (GRegion.isEmpty_iff _).mp empty _ h.1]
    · rw [run_eq oy _ child s (hs.inter r),step]
  · next cs =>
    rw [fold_eq oy clip (fun c => run oy clip c.val) (fun c => ⟦c.val⟧)
      (fun c t ht => run_eq oy clip c.val t ht) cs.attach s hs]
    simp only [children]
    rfl
  · next a child =>
    rw [run_eq oy clip child (clear s) (.of_premul (clear_premul s) _ _),composite,
      Blend.rows_eq,Blend.rowsRef]
    apply ext_chanAt (by simp [renderAt,paintAt]) (by simp [renderAt,paintAt])
    intro x y k hk
    rw [chanAt_mapRegion _ _ _ _ _ hk,renderAt,renderAt,chan_paintAt _ _ _ _ _ _ hk]
    simp only [contains_lift]
    split
    · rename_i h
      have size : (clear s).InB x y := by
        simpa [clear,FastSolid.image_eq,Image.ofFn,InB] using h.2
      have blank : (clear s).get x y = .transparent := by
        rw [clear,FastSolid.image_eq,Image.get_ofFn]
        split <;> rfl
      have e : (paintAt ⟦child⟧ oy clip (clear s)).get x y =
          ⟦child⟧ (x,y+oy) .transparent := get_eq_of_chan fun j hj => by
        rw [chan_paintAt _ _ _ _ _ _ hj,Buf.ite_pos ⟨h.1,size⟩,blank]
      rw [e,denote_opacityGroup]
    · rfl
  · next img =>
    rw [Blend.rows_eq,Blend.rowsRef,renderAt,paintAt]
    congr 1
    funext p c
    have hx : (Gradient.pixelCentre p.1 (p.2+oy)).x.floor = p.1 := roundHalf_intCast _
    have hy : (Gradient.pixelCentre p.1 (p.2+oy)).y.floor = p.2+oy :=
      roundHalf_intCast _
    have hi : Aff.id.inv = Aff.id := by
      rw [← Aff.mul_id Aff.id.inv,Aff.inv_mul]
      change (Aff.translate 0 0).det ≠ 0
      rw [Aff.det_translate]
      decide
    simp only [denote,eval,sampleImage,localPoint,hi,Aff.apply_id,hx,hy,Rgba.modulate_full]
    split
    · rfl
    · rename_i out
      rw [get_of_not_inB (by simpa [Surface.bounds,GRect.contains,InB] using out)]
  · exact shape_eq _ _ _ _ _ _ hs
  · exact shape_eq _ _ _ _ _ _ hs
  · split
    · rename_i h
      conv => lhs; rw [← paint_id hs]
      apply congrArg (fun f => paintAt f oy clip s)
      funext p c
      simp only [denote,eval,h,↓reduceIte]
    · rename_i h
      rw [shape_eq _ _ _ _ _ _ hs]
      apply congrArg (fun f => paintAt f oy clip s)
      funext p c
      simp only [denote,eval,h,↓reduceIte,ink]
  · split
    · rename_i h
      conv => lhs; rw [← paint_id hs]
      apply congrArg (fun f => paintAt f oy clip s)
      funext p c
      simp only [denote,eval,h,↓reduceIte]
    · rename_i h
      rw [shape_eq _ _ _ _ _ _ hs]
      apply congrArg (fun f => paintAt f oy clip s)
      funext p c
      simp only [denote,eval,h,↓reduceIte,ink]
  · next gs paint =>
    rw [← Array.foldl_toList,fold_eq oy clip
      (fun (g : OutlineGlyph) =>
        shape oy clip paint (edges {} (g.placement * Aff.id) g.outline) .nonzero)
      (fun g => ink paint (edges {} (g.placement * Aff.id) g.outline) .nonzero)
      (fun g t ht => shape_eq oy clip paint _ _ t ht) gs.toList s hs]
    apply congrArg (fun f => paintAt f oy clip s)
    funext p c
    simp only [denote,eval,← Array.foldl_toList]
    rfl
  · rw [pointwise,(GridDraw.prepare d).property]
    rfl
termination_by sizeOf d
decreasing_by
  all_goals subst d; simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

/-! ## Painters -/

/-- A pixel-local renderer of `d` that can work on a band. `good` states
what it needs from the input bytes. `correct` is the whole hypothesis: at
band pixel `(x, y)` it applies the meaning of `d` at device pixel
`(x, y + oy)`, and other bytes are unchanged. -/
structure Painter (d : DisplayList) (good : Surface → Prop) where
  draw : Nat → IRegion → (s : Surface) → good s → Surface
  correct : ∀ oy clip s hs, draw oy clip s hs = renderAt d oy clip s

-- Restrict the clip to the band before culling clipped subtrees.
private def visible (oy : Nat) (clip : IRegion) (s : Surface) : IRegion :=
  clip ∩ .ofRect (window oy s)

private theorem visible_eq (d : DisplayList) (oy : Nat) (clip : IRegion) (s : Surface) :
    renderAt d oy (visible oy clip s) s = renderAt d oy clip s := by
  apply ext_chanAt (by simp [renderAt,paintAt]) (by simp [renderAt,paintAt])
  intro x y k hk
  rw [renderAt,chan_paintAt _ _ _ _ _ _ hk,chan_paintAt _ _ _ _ _ _ hk]
  simp only [visible,GRegion.contains_inter,GRegion.contains_ofRect]
  by_cases h : s.InB x y
  · simp only [in_window h,and_true]
  · simp only [h,and_false]

/-- Span kernels over a premultiplied canvas. -/
def spans (d : DisplayList) : Painter d Premul :=
  ⟨fun oy clip s _ => run oy (visible oy clip s) d s, fun oy clip s hs => by
    rw [run_eq _ _ _ _ (.of_premul hs _ _),visible_eq]⟩

private theorem normalize_eq (d : DisplayList) (oy : Nat) (clip : IRegion) (s : Surface) :
    run oy clip d (Blend.rows s (lift oy clip) fun _ => .transparent) =
      renderAt d oy clip s := by
  have e : Blend.rows s (lift oy clip) (fun _ => .transparent) =
      paintAt (fun _ c => c) oy clip s := by
    rw [Blend.rows_eq,Blend.rowsRef,paintAt]
    congr 1
    funext p c
    exact over₈_transparent _ _ rfl
  rw [e,run_eq,renderAt,compose]
  · intro x y hc k hk
    rw [chan_paintAt _ _ _ _ _ _ (by omega),chan_paintAt _ _ _ _ _ _ (by decide)]
    split
    · exact Rgba.chan_le _ _
    · rename_i h
      rw [chanAt_of_not_inB fun hb => h ⟨hc,hb⟩,chanAt_of_not_inB fun hb => h ⟨hc,hb⟩]
      exact Nat.le_refl _

/-- Span kernels over arbitrary bytes. A first pass over the clip gives
noncanonical pixels the colours that the reference renderer reads. -/
def anyBytes (d : DisplayList) : Painter d (fun _ => True) :=
  ⟨fun oy clip s _ =>
    let c := visible oy clip s
    run oy c d (Blend.rows s (lift oy c) fun _ => .transparent),
   fun oy clip s _ => by rw [normalize_eq,visible_eq]⟩

/-! ## Bands -/

/-- Consecutive nonempty `(start, height)` bands covering `[lo, hi)`. Any
list of heights is a valid partition: zero heights are skipped, rows
beyond `hi` are cut off and the last band takes all rows left over. -/
def bands : List Nat → Nat → Nat → List (Nat × Nat)
  | [], lo, hi => if lo < hi then [(lo,hi-lo)] else []
  | n :: ns, lo, hi =>
    if n = 0 then bands ns lo hi
    else if lo + n < hi then (lo,n) :: bands ns (lo+n) hi
    else if lo < hi then [(lo,hi-lo)] else []

private theorem fits (s : Surface) (y n : Nat) :
    (s.bytes.extract (4*s.w*y) (4*s.w*(y + min n (s.h-y)))).size =
      4 * s.w * min n (s.h-y) := by
  rw [ByteArray.size_extract,s.size_eq]
  by_cases h : y ≤ s.h
  · rw [Nat.min_eq_left (Nat.mul_le_mul_left _ (by omega)),Nat.mul_add]
    omega
  · rw [show s.h - y = 0 by omega,Nat.min_zero,Nat.add_zero]
    omega

/-- Copy up to `n` whole rows starting at `y` in one operation. -/
def slice (s : Surface) (y n : Nat) : Surface :=
  ⟨s.w,min n (s.h-y),s.bytes.extract (4*s.w*y) (4*s.w*(y + min n (s.h-y))),fits s y n⟩

/-- Overwrite whole rows starting at `y` in one operation. A band of the
wrong size is ignored. -/
def paste (dst : Surface) (y : Nat) (b : Surface) : Surface :=
  match dst with
  | ⟨w,h,bytes,sz⟩ =>
    if ok : b.w = w ∧ y + b.h ≤ h then
      ⟨w,h,b.bytes.copySlice 0 bytes (4*w*y) (4*w*b.h),
        (Buf.size_copySlice _ _ _ _ _ (by
          rw [sz,← Nat.mul_add]; exact Nat.mul_le_mul_left _ ok.2)).trans sz⟩
    else ⟨w,h,bytes,sz⟩

variable {d : DisplayList} {good : Surface → Prop}

-- Start one task for each band but the last, which the calling thread
-- renders itself instead of waiting.
private def start (paint : Painter d good) (clip : IRegion) (s : Surface)
    (hs : ∀ y n, good (slice s y n)) : List (Nat × Nat) → List (Nat × Task Surface)
  | [] => []
  | [(y,n)] => [(y,.pure (paint.draw y clip (slice s y n) (hs y n)))]
  | (y,n) :: b :: rest =>
    let band := slice s y n
    have ok : good band := hs y n
    let job := Task.spawn fun _ => paint.draw y clip band ok
    let more := start paint clip s hs (b :: rest)
    (y,job) :: more

private def join (s : Surface) (jobs : List (Nat × Task Surface)) : Surface :=
  jobs.foldl (fun dst job => paste dst job.1 job.2.get) s

/-- Render the bands given by `heights` in parallel and assemble them. -/
def raster (paint : Painter d good) (heights : List Nat) (clip : IRegion) (s : Surface)
    (hs : ∀ y n, good (slice s y n)) : Surface :=
  let r := clip.bounds
  let jobs := start paint clip s hs (bands heights (clipLo r.y0 s.h) (clipHi r.y0 r.y1 s.h))
  join s jobs

/-- Default number of clip pixels that justifies one more band. -/
def defaultGrain : Nat := 32768

/-- Band count: at most `workers`, at most one per row, and at least
`grain` clip pixels per band. Zero and one mean the sequential path. -/
def count (workers grain : Nat) (clip : IRegion) (s : Surface) : Nat :=
  let r := clip.bounds
  let rows := clipHi r.y0 r.y1 s.h - clipLo r.y0 s.h
  let cols := clipHi r.x0 r.x1 s.w - clipLo r.x0 s.w
  min workers (min rows (rows*cols / grain))

/-- Equal band heights, rounded up. The last band takes the remainder. -/
def even (n : Nat) (clip : IRegion) (s : Surface) : List Nat :=
  let r := clip.bounds
  let rows := clipHi r.y0 r.y1 s.h - clipLo r.y0 s.h
  List.replicate (n-1) ((rows+n-1) / n)

private def dispatch (paint : Painter d good) (workers grain : Nat) (clip : IRegion)
    (s : Surface) (whole : good s) (hs : ∀ y n, good (slice s y n)) : Surface :=
  let n := count workers grain clip s
  if n ≤ 1 then paint.draw 0 clip s whole else raster paint (even n clip s) clip s hs

/-! ## Correctness -/

/-- A slice reads the rows it was cut from. -/
theorem chan_slice (s : Surface) (oy n : Nat) (x y : Int) (k : Nat) (hk : k < 4)
    (h : (slice s oy n).InB x y) :
    s.InB x (y+oy) ∧ (slice s oy n).chanAt x y k = s.chanAt x (y+oy) k := by
  have hh := h
  simp only [InB,slice] at hh
  have hb : s.InB x (y+oy) := by unfold InB; omega
  refine ⟨hb,?_⟩
  rw [chanAt_of_inB h,chanAt_of_inB hb]
  have lt := off_add_le (w := s.w) (h := min n (s.h-oy)) (x := x.toNat) (y := y.toNat) (n := 1)
    (by omega) (by omega)
  have size := fits s oy n
  have e : (y+oy).toNat = oy + y.toNat := by omega
  have o : off s.w x.toNat (y+oy).toNat = 4*s.w*oy + off s.w x.toNat y.toNat := by
    unfold off
    rw [e,Nat.add_mul,Nat.mul_assoc 4 s.w oy,Nat.mul_comm s.w oy]
    omega
  have lt' : off s.w x.toNat y.toNat + k <
      (s.bytes.extract (4*s.w*oy) (4*s.w*(oy + min n (s.h-oy)))).size := by omega
  have big := s.size_eq
  have le := off_add_le (w := s.w) (h := s.h) (x := x.toNat) (y := (y+oy).toNat) (n := 1)
    (by omega) (by omega)
  change Buf.rd (s.bytes.extract (4*s.w*oy) (4*s.w*(oy + min n (s.h-oy))))
    (off s.w x.toNat y.toNat + k) = _
  unfold Buf.rd
  rw [dite_eq_left lt',dite_eq_left (by omega),ByteArray.getElem_extract]
  congr 1
  omega

/-- Slicing keeps premultiplied pixels premultiplied. -/
theorem slice_premul {s : Surface} (hp : s.Premul) (oy n : Nat) : (slice s oy n).Premul := by
  intro x y k hk
  by_cases h : (slice s oy n).InB x y
  · rw [(chan_slice s oy n x y k (by omega) h).2,(chan_slice s oy n x y 3 (by decide) h).2]
    exact hp _ _ _ hk
  · rw [chanAt_of_not_inB h,chanAt_of_not_inB h]
    exact Nat.le_refl _

/-- Pasting replaces exactly the band's rows. -/
theorem chan_paste (dst b : Surface) (oy : Nat) (hw : b.w = dst.w) (hh : oy + b.h ≤ dst.h)
    (x y : Int) (k : Nat) (hk : k < 4) :
    (paste dst oy b).chanAt x y k =
      if b.InB x (y-oy) then b.chanAt x (y-oy) k else dst.chanAt x y k := by
  obtain ⟨w,h,bytes,sz⟩ := dst
  dsimp only at hw hh
  simp only [paste,hw,hh,and_self,↓reduceDIte]
  by_cases hb : (⟨w,h,bytes,sz⟩ : Surface).InB x y
  · have hb' := hb
    simp only [InB] at hb'
    rw [chanAt_of_inB hb]
    rw [chanAt_of_inB (by exact hb)]
    dsimp only
    have room : 4*w*oy + 4*w*b.h ≤ bytes.size := by
      rw [sz,← Nat.mul_add]; exact Nat.mul_le_mul_left _ hh
    have src : 0 + 4*w*b.h ≤ b.bytes.size := by rw [b.size_eq,hw]; omega
    rw [Buf.rd_copySlice _ _ _ _ _ src room]
    have o (i j : Nat) : off w i (oy+j) = 4*w*oy + off w i j := by
      unfold off
      rw [Nat.add_mul,Nat.mul_assoc 4 w oy,Nat.mul_comm w oy]
      omega
    by_cases hi : b.InB x (y-oy)
    · have hi' := hi
      simp only [InB] at hi'
      have e : y.toNat = oy + (y-oy).toNat := by omega
      have lt := off_add_le (w := w) (h := b.h) (x := x.toNat) (y := (y-oy).toNat) (n := 1)
        (by omega) (by omega)
      rw [Buf.ite_pos hi,chanAt_of_inB hi,e,o,Buf.ite_pos (by omega),hw]
      congr 1
      omega
    · rw [Buf.ite_neg hi,Buf.ite_neg]
      intro ⟨lo,up⟩
      by_cases low : y.toNat < oy
      · have := off_add_le (w := w) (h := oy) (x := x.toNat) (n := 1) (by omega) low
        omega
      · have e : y.toNat = oy + (y.toNat-oy) := by omega
        rw [e,o] at up
        have : b.h ≤ y.toNat - oy := by simp only [InB] at hi; omega
        have := Nat.mul_le_mul_right w this
        rw [Nat.mul_assoc 4 w b.h,Nat.mul_comm w b.h] at up
        unfold off at up
        omega
  · rw [chanAt_of_not_inB (by exact hb),chanAt_of_not_inB hb,Buf.ite_neg]
    simp only [InB] at hb ⊢
    omega

private theorem paste_size (dst b : Surface) (oy : Nat) :
    (paste dst oy b).w = dst.w ∧ (paste dst oy b).h = dst.h := by
  unfold paste
  split
  split <;> exact ⟨rfl,rfl⟩

private theorem start_eq (paint : Painter d good) (clip : IRegion) (s : Surface)
    (hs : ∀ y n, good (slice s y n)) (bs : List (Nat × Nat)) (dst : Surface) :
    join dst (start paint clip s hs bs) =
      bs.foldl (fun t b => paste t b.1 (renderAt d b.1 clip (slice s b.1 b.2))) dst := by
  unfold join
  induction bs generalizing dst with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => simp only [start,List.foldl_cons,List.foldl_nil,paint.correct]
    | cons c cs =>
      rw [start,List.foldl_cons,List.foldl_cons,ih]
      simp only [Task.spawn,paint.correct]

/-- One band holds the bytes of the whole render at its rows. -/
theorem chan_band (d : DisplayList) (clip : IRegion) (s : Surface) (oy n : Nat) (x y : Int)
    (k : Nat) (hk : k < 4) (h : (slice s oy n).InB x y) :
    (renderAt d oy clip (slice s oy n)).chanAt x y k = (render d clip s).chanAt x (y+oy) k := by
  obtain ⟨hb,e⟩ := chan_slice s oy n x y k hk h
  have g : (slice s oy n).get x y = s.get x (y+oy) :=
    get_congr fun j hj => (chan_slice s oy n x y j hj h).2
  rw [renderAt,chan_paintAt _ _ _ _ _ _ hk,render,chanAt_mapRegion _ _ _ _ _ hk]
  simp only [h,hb,and_true,g,e]

private theorem fold_bands (d : DisplayList) (clip : IRegion) (s : Surface)
    (heights : List Nat) (lo hi : Nat) (top : hi ≤ s.h) (dst : Surface)
    (hw : dst.w = s.w) (hh : dst.h = s.h) :
    let out := (bands heights lo hi).foldl
      (fun t b => paste t b.1 (renderAt d b.1 clip (slice s b.1 b.2))) dst
    out.w = s.w ∧ out.h = s.h ∧ ∀ x y k, k < 4 → out.chanAt x y k =
      if s.InB x y ∧ lo ≤ y ∧ y < hi then (render d clip s).chanAt x y k
      else dst.chanAt x y k := by
  -- One paste of the rows [a, a+n).
  have one (t : Surface) (tw : t.w = s.w) (th : t.h = s.h) (a n : Nat) (h : a + n ≤ s.h)
      (x y : Int) (k : Nat) (hk : k < 4) :
      (paste t a (renderAt d a clip (slice s a n))).chanAt x y k =
        if s.InB x y ∧ a ≤ y ∧ y < (a+n : Nat) then (render d clip s).chanAt x y k
        else t.chanAt x y k := by
    have w' : (renderAt d a clip (slice s a n)).w = s.w := by simp [renderAt,paintAt,slice]
    have h' : (renderAt d a clip (slice s a n)).h = min n (s.h-a) := by
      simp [renderAt,paintAt,slice]
    rw [chan_paste _ _ _ (by rw [w',tw]) (by rw [h',th]; omega) _ _ _ hk]
    have iff : (renderAt d a clip (slice s a n)).InB x (y-a) ↔
        s.InB x y ∧ a ≤ y ∧ y < (a+n : Nat) := by
      simp only [InB,w',h']
      omega
    simp only [iff]
    split
    · rename_i hit
      rw [chan_band d clip s a n x (y-a) k hk
        (by simpa [renderAt,paintAt,InB] using iff.mpr hit),Int.sub_add_cancel]
    · rfl
  have final (t : Surface) (tw : t.w = s.w) (th : t.h = s.h) (lo : Nat) :
      let out := (if lo < hi then [(lo,hi-lo)] else []).foldl
        (fun t b => paste t b.1 (renderAt d b.1 clip (slice s b.1 b.2))) t
      out.w = s.w ∧ out.h = s.h ∧ ∀ x y k, k < 4 → out.chanAt x y k =
        if s.InB x y ∧ lo ≤ y ∧ y < hi then (render d clip s).chanAt x y k
        else t.chanAt x y k := by
    split
    · rename_i lt
      refine ⟨(paste_size ..).1.trans tw,(paste_size ..).2.trans th,fun x y k hk => ?_⟩
      have := one t tw th lo (hi-lo) (by omega) x y k hk
      rw [show lo + (hi-lo) = hi by omega] at this
      exact this
    · exact ⟨tw,th,fun x y k _ => (Buf.ite_neg (by omega)).symm⟩
  induction heights generalizing lo dst with
  | nil => exact final dst hw hh lo
  | cons n ns ih =>
    rw [bands]
    split
    · exact ih lo dst hw hh
    split
    · rename_i lt
      rw [List.foldl_cons]
      obtain ⟨a,b,c⟩ := ih (lo+n) (paste dst lo (renderAt d lo clip (slice s lo n)))
        ((paste_size ..).1.trans hw) ((paste_size ..).2.trans hh)
      refine ⟨a,b,fun x y k hk => ?_⟩
      rw [c x y k hk,one dst hw hh lo n (by omega) x y k hk]
      by_cases hb : s.InB x y
      · simp only [hb,true_and]
        split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega
      · simp only [hb,false_and,↓reduceIte]
    · exact final dst hw hh lo

/-- P-4 for any pixel-local painter and any partition into bands. -/
theorem raster_eq (paint : Painter d good) (heights : List Nat) (clip : IRegion) (s : Surface)
    (hs : ∀ y n, good (slice s y n)) : raster paint heights clip s hs = render d clip s := by
  unfold raster
  dsimp only
  rw [start_eq]
  have top : clipHi clip.bounds.y0 clip.bounds.y1 s.h ≤ s.h := by
    unfold clipHi clipLo; omega
  obtain ⟨w,h,c⟩ := fold_bands d clip s heights _ _ top s rfl rfl
  apply ext_chanAt (by rw [w,render_w]) (by rw [h,render_h])
  intro x y k hk
  rw [c x y k hk]
  split
  · rfl
  · rename_i out
    rw [render,chanAt_mapRegion _ _ _ _ _ hk,Buf.ite_neg]
    intro ⟨hc,hb⟩
    apply out
    have hm := GRegion.contains_bounds _ _ hc
    simp only [GRect.contains] at hm
    have hb' := hb
    simp only [InB] at hb'
    refine ⟨hb,?_⟩
    unfold clipHi clipLo
    omega

private theorem dispatch_eq (paint : Painter d good) (workers grain : Nat) (clip : IRegion)
    (s : Surface) (whole : good s) (hs : ∀ y n, good (slice s y n)) :
    dispatch paint workers grain clip s whole hs = render d clip s := by
  unfold dispatch
  dsimp only
  split
  · rw [paint.correct,renderAt_zero]
  · exact raster_eq ..

/-- Render over arbitrary bytes with up to `workers` bands. -/
def render (workers : Nat) (d : DisplayList) (clip : IRegion) (s : Surface)
    (grain : Nat := defaultGrain) : Surface :=
  dispatch (anyBytes d) workers grain clip s trivial fun _ _ => trivial

/-- P-4: every worker count and grain gives the sequential bytes. -/
theorem render_eq (workers : Nat) (d : DisplayList) (clip : IRegion) (s : Surface)
    (grain : Nat) : render workers d clip s grain = LeanGtk.render d clip s :=
  dispatch_eq ..

/-- Render over a premultiplied canvas without the normalizing pass. -/
def renderPremul (workers : Nat) (d : DisplayList) (clip : IRegion) (s : Surface)
    (hp : s.Premul) (grain : Nat := defaultGrain) : Surface :=
  dispatch (spans d) workers grain clip s hp (slice_premul hp)

/-- P-4 on the premultiplied path. -/
theorem renderPremul_eq (workers : Nat) (d : DisplayList) (clip : IRegion) (s : Surface)
    (hp : s.Premul) (grain : Nat) :
    renderPremul workers d clip s hp grain = LeanGtk.render d clip s :=
  dispatch_eq ..

/-! ## Task bound -/

/-- A partition has at most one band more than its list of heights. -/
theorem bands_length (hs : List Nat) (lo hi : Nat) : (bands hs lo hi).length ≤ hs.length+1 := by
  induction hs generalizing lo with
  | nil => rw [bands]; split <;> simp
  | cons n ns ih =>
    rw [bands]
    split
    · exact Nat.le_succ_of_le (ih lo)
    split
    · exact Nat.succ_le_succ (ih (lo+n))
    split <;> simp

/-- An automatic partition with at least two bands never exceeds `workers`. -/
theorem even_length (workers grain : Nat) (clip : IRegion) (s : Surface) (lo hi : Nat)
    (h : 1 < count workers grain clip s) :
    (bands (even (count workers grain clip s) clip s) lo hi).length ≤ workers := by
  have := bands_length (even (count workers grain clip s) clip s) lo hi
  rw [even,List.length_replicate] at this
  have le : count workers grain clip s ≤ workers := Nat.min_le_left ..
  exact Nat.le_trans this (by omega)

/-- An automatic partition starts at most one task for each row, however many workers there are. -/
theorem even_rows (workers grain : Nat) (clip : IRegion) (s : Surface) (lo hi : Nat)
    (h : 1 < count workers grain clip s) :
    (bands (even (count workers grain clip s) clip s) lo hi).length ≤ s.h := by
  have := bands_length (even (count workers grain clip s) clip s) lo hi
  rw [even,List.length_replicate] at this
  have le : count workers grain clip s ≤ s.h := by
    refine Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (Nat.min_le_left ..) ?_)
    simp only [clipHi]
    omega
  exact Nat.le_trans this (by omega)

end LeanGtk.Parallel
