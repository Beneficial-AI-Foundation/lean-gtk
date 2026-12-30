import LeanGtk.Graphics.Fast.Transfer
import LeanGtk.Tree.Fast.Spans
import LeanGtk.App.Snapshot
import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.PixelFormat

/-!
# Presenting one committed frame (Plan.md §3.3, §4.7 V-5, §4.3 R-4 and R-10)

The front buffer carries an erased proof tying its bytes to the display list
and target. Reuse needs no byte comparison. Incompatible targets and exposure
requests refresh the entire canvas. Upload one clipped bounding rectangle of
the damage, so overlapping dirty regions never duplicate transfer bytes.
-/

attribute [local csimp] LeanGtk.Spans.renderGrid_eq

namespace LeanGtk

attribute [local csimp] LeanGtk.Transfer.rectBytes_eq_fast

/-- A native backend blits these tightly packed rows at the given device rectangle. -/
structure PresentOp where
  rect : IRect
  format : PixelFormat
  bytes : ByteArray

namespace Presentation

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Requested device dimensions and transfer format. Set force on an exposure
or whenever the backend has discarded its previously presented contents. -/
structure Target where
  w : Nat
  h : Nat
  background : Rgba := .transparent
  format : PixelFormat := .rgba
  force : Bool := false

/-- Reference rasterisation on a freshly cleared canvas. -/
def fresh (t : Target) (d : DisplayList) : Surface :=
  render d (.ofRect ⟨0,0,t.w,t.h⟩) (Image.ofFn t.w t.h (fun _ _ => t.background))

/-- Cache only a complete surface certified against the reference frame. -/
structure Front where
  target : Target
  displayList : DisplayList
  surface : Surface
  correct : surface = fresh target displayList

/-- Identify a reusable surface. A format change also requires a full transfer. -/
def reusable (t : Target) (b : Front) : Prop :=
  t.force = false ∧ b.target.w = t.w ∧ b.target.h = t.h ∧
  b.target.background = t.background ∧ b.target.format = t.format

instance (t : Target) (b : Front) : Decidable (reusable t b) := by
  unfold reusable
  infer_instance

/-- The old and new commands determine repaint damage on compatible targets. -/
def dirty (t : Target) (previous : Option Front) (d : DisplayList) : Damage :=
  match previous with
  | some b => if reusable t b then damage b.displayList d else .full
  | none => .full

private theorem frame_fresh (t : Target) (s : Surface) (d : DisplayList)
    (hw : s.w = t.w) (hh : s.h = t.h) : frame d t.background s = fresh t d := by
  simp [frame,Surface.bounds,hw,hh,fresh]

private theorem reuse_eq (t : Target) (b : Front) (d : DisplayList) (h : reusable t b) :
    repaint d (damage b.displayList d) t.background b.surface = fresh t d := by
  obtain ⟨_,hw,hh,hbg,_⟩ := h
  have hwidth : b.surface.w = t.w := by rw [b.correct]; simp [fresh,hw]
  have hheight : b.surface.h = t.h := by rw [b.correct]; simp [fresh,hh]
  have old : frame b.displayList t.background b.surface = b.surface := by
    rw [frame_fresh t _ _ hwidth hheight,b.correct]
    simp [fresh,hw,hh,hbg]
  have he := frame_equation b.displayList d t.background b.surface
  rw [old,frame_fresh t _ _ hwidth hheight] at he
  exact he

-- A full-window, opaque PixelView already owns the exact reference pixels.
-- Check only the alpha bytes. Translucent or transformed content falls back.
private def allOpaque (bytes : ByteArray) : Nat → Bool
  | 0 => true
  | n+1 => Buf.rd bytes (4*n+3) == 255 && allOpaque bytes n

private theorem alpha (img : Image) (ok : allOpaque img.bytes (img.w * img.h))
    (x y : Int) (inside : img.InB x y) : img.chanAt x y 3 = 255 := by
  rw [Surface.chanAt_of_inB inside]
  have each (n i : Nat) (h : allOpaque img.bytes n) (hi : i < n) :
      Buf.rd img.bytes (4*i+3) = 255 := by
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [allOpaque, Bool.and_eq_true, beq_iff_eq] at h
      by_cases e : i = n
      · exact e.symm ▸ h.1
      · exact ih h.2 (by omega)
  apply each _ _ ok
  unfold Surface.InB at inside
  rw [Nat.mul_comm img.w]
  have h := Nat.mul_le_mul_right img.w (show y.toNat + 1 ≤ img.h by omega)
  rw [Nat.succ_mul] at h
  omega

private def singleImage (a b : IRect) (img : Image) : DisplayList :=
  .clip (.rect a) (.container [.clip (.rect b) (.image img .nearest)])

private theorem direct_eq (t : Target) (a b : IRect) (img : Image)
    (ok : img.w = t.w ∧ img.h = t.h ∧ a = img.bounds ∧ b = img.bounds ∧
      allOpaque img.bytes (img.w * img.h)) :
    img = fresh t (singleImage a b img) := by
  obtain ⟨hw,hh,rfl,rfl,opaqueBytes⟩ := ok
  rw [← frame_fresh t img _ hw hh]
  have premul : img.Premul := by
    intro x y k _
    by_cases hi : img.InB x y
    · rw [alpha img opaqueBytes x y hi]
      exact Nat.le_of_lt_succ (UInt8.toNat_lt _)
    · simp only [Surface.chanAt_of_not_inB hi]; exact Nat.le_refl _
  apply Surface.ext_get (by simp [frame]) (by simp [frame]) premul (frame_premul _ _ _)
  intro x y
  by_cases hi : img.InB x y
  · have hb : img.bounds.contains ⟨x,y⟩ := hi
    rw [frame_get _ _ _ _ _ hi]
    simp only [singleImage, DisplayList.denote_clip_rect, hb, ↓reduceIte,
      DisplayList.denote_cons, DisplayList.denote_empty]
    simp only [DisplayList.denote, DisplayList.eval, PaintedTree.nearest_id, Rgba.modulate_full]
    exact (over₈_opaque _ _ (alpha img opaqueBytes x y hi)).symm
  · rw [Surface.get_of_not_inB hi, Surface.get_of_not_inB]
    simpa [Surface.InB,frame] using hi

private def direct (t : Target) (d : DisplayList) : Option {s : Surface // s = fresh t d} :=
  match d with
  | .clip (.rect a) (.container [.clip (.rect b) (.image img .nearest)]) =>
    if h : img.w = t.w ∧ img.h = t.h ∧ a = img.bounds ∧ b = img.bounds ∧
        allOpaque img.bytes (img.w * img.h) then some ⟨img,direct_eq t a b img h⟩ else none
  | _ => none

private def fullRaster (t : Target) (p : PaintedTree) : Surface :=
  p.render (.ofRect ⟨0,0,t.w,t.h⟩) (Image.ofFn t.w t.h (fun _ _ => t.background))

private def raster (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim)
    (delta : Damage) : Surface :=
  if let some s := direct t f.displayList then s.val else
  match previous with
  | some b =>
    if reusable t b then
      let clip := delta.onSurface b.surface
      f.painted.render clip (b.surface.mapRegion clip (fun _ _ => t.background))
    else fullRaster t f.painted
  | none => fullRaster t f.painted

private theorem raster_eq (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    raster t previous f (dirty t previous f.displayList) = fresh t f.displayList := by
  unfold raster
  split
  · next s _ => exact s.property
  rw [f.displayList_eq]
  cases previous with
  | none => exact PaintedTree.render_eq ..
  | some b =>
    dsimp only
    split
    · rename_i h
      simp only [dirty,h,↓reduceIte,PaintedTree.render_eq]
      exact reuse_eq t b f.painted.displayList h
    · exact PaintedTree.render_eq ..

/-- The bounding rectangle is cropped to the actual device dimensions. -/
def uploadRect (s : Surface) (delta : Damage) : IRect :=
  (delta.onSurface s).bounds ∩ s.bounds

/-- Issue no blit for empty damage. Pack a nonempty rectangle in backend byte order. -/
def upload (fmt : PixelFormat) (s : Surface) (delta : Damage) : Array PresentOp :=
  let r := uploadRect s delta
  if r.IsEmpty then #[] else #[⟨r,fmt,Surface.rectBytes fmt s r⟩]

/-- The snapshot for dispatch, the next reusable front, and this frame's native operations. -/
structure Output (σ μ ε : Type) (lim : Limits) where
  snapshot : Snapshot.Frame σ μ ε lim
  front : Front
  delta : Damage
  ops : Array PresentOp

/-- Use the cached display list for damage and the prepared tree for both fresh and
incremental rasterisation. Check both dimensions before allocating any pixels. -/
def present (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) := do
  lim.check .side t.w
  lim.check .side t.h
  let delta := dirty t previous f.displayList
  let pixels := raster t previous f delta
  let front := Front.mk t f.displayList pixels (raster_eq ..)
  return ⟨f,front,delta,upload t.format pixels delta⟩

/-- Commit one ordinary keyed update and present the final model. -/
def run (cfg : Snapshot.Context lim) (t : Target) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (model : σ) (messages : List μ) (previous : Option Front) :
    Result (Output σ μ ε lim) := do
  let f ← Snapshot.run cfg p old model messages
  present t previous f

/-- Commit a batch containing local edits and application messages, then present once. -/
def runLocal (cfg : Snapshot.Context lim) (t : Target) (p : Program σ (LocalMsg μ) ε ρ)
    (old : Option (Retained (LocalMsg μ))) (model : σ) (messages : List (LocalMsg μ))
    (previous : Option Front) : Result (Output σ (LocalMsg μ) ε lim) := do
  let f ← Snapshot.runLocal cfg p old model messages
  present t previous f

/-- Every damaged in-bounds pixel is covered by an operation with the reference bytes. -/
theorem upload_covers (fmt : PixelFormat) (s : Surface) (delta : Damage) (x y : Int)
    (hin : s.InB x y) (hd : delta.contains (x,y)) :
    ∃ op ∈ upload fmt s delta, op.rect.contains ⟨x,y⟩ ∧ op.format = fmt ∧
      op.bytes = Surface.rectBytes fmt s op.rect := by
  have hs : s.bounds.contains ⟨x,y⟩ := hin
  have hr : (delta.onSurface s).contains ⟨x,y⟩ := by
    cases delta with
    | full => exact (GRegion.contains_ofRect ..).mpr hs
    | region r => exact hd
  have hp : (uploadRect s delta).contains ⟨x,y⟩ :=
    (GRect.contains_inter ..).mpr ⟨GRegion.contains_bounds _ _ hr,hs⟩
  have hn : ¬(uploadRect s delta).IsEmpty := fun h => (GRect.isEmpty_iff _).mp h _ hp
  simp [upload,hn,hp]

/-- Inspect an accepted frame, including the exact cached bytes and transfer operations. -/
theorem present_ok (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim)
    (out : Output σ μ ε lim) (h : present t previous f = .ok out) :
    out.snapshot = f ∧ out.front.target = t ∧ out.front.displayList = f.displayList ∧
    out.front.surface = fresh t f.displayList ∧ out.front.surface.Bounded lim ∧
    out.front.surface.Premul ∧ out.delta = dirty t previous f.displayList ∧
    out.ops = upload t.format (fresh t f.displayList) out.delta := by
  simp only [present,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i a hw
  split at h <;> try contradiction
  rename_i b hh
  cases a
  cases b
  cases h
  refine ⟨rfl,rfl,rfl,raster_eq ..,?_,?_,rfl,?_⟩
  · simp only [Surface.Bounded,raster_eq,fresh,render_w,render_h,Image.ofFn_w,Image.ofFn_h]
    exact ⟨(Limits.check_eq_ok_iff ..).mp hw,(Limits.check_eq_ok_iff ..).mp hh⟩
  · simp only [raster_eq,fresh]
    exact render_premul _ _ (Image.ofFn_premul _ _ _)
  · simp only [raster_eq]

/-- Damage always includes a pixel whose value changed on the new canvas. -/
theorem changed_dirty (t : Target) (b : Front) (d : DisplayList) (x y : Int)
    (hin : (fresh t d).InB x y)
    (hne : b.surface.get x y ≠ (fresh t d).get x y) :
    (dirty t (some b) d).contains (x,y) := by
  simp only [dirty]
  split
  · rename_i h
    obtain ⟨_,hw,hh,hbg,_⟩ := h
    have hwidth : (fresh t d).w = t.w := by simp [fresh]
    have hheight : (fresh t d).h = t.h := by simp [fresh]
    have old : frame b.displayList t.background (fresh t d) = b.surface := by
      rw [frame_fresh t _ _ hwidth hheight,b.correct]
      simp [fresh,hw,hh,hbg]
    have now := frame_fresh t _ d hwidth hheight
    apply Decidable.byContradiction
    intro hout
    apply hne
    exact (congrArg (fun s : Surface => s.get x y) old.symm).trans
      ((frame_get _ _ _ _ _ hin).trans ((damage_sound _ _ _ hout t.background).trans
        ((frame_get d t.background _ _ _ hin).symm.trans
          (congrArg (fun s : Surface => s.get x y) now))))
  · exact True.intro

/-- Two outputs that look the same: the same pixels to upload and the same picture kept. `g` hides the private
texts of the views (review/PLAN.md §4b). -/
structure Output.Alike (g : String → String) (a b : Output σ μ ε lim) : Prop where
  snapshot : a.snapshot.Alike g b.snapshot
  front : a.front = b.front
  delta : a.delta = b.delta
  ops : a.ops = b.ops

private theorem raster_same (t : Target) (previous : Option Front) (a b : Snapshot.Frame σ μ ε lim)
    (same : a.displayList = b.displayList) :
    raster t previous a (dirty t previous a.displayList) = raster t previous b (dirty t previous b.displayList) := by
  rw [raster_eq,raster_eq,same]

/-- Frames that look the same are presented the same. -/
theorem present_alike {g : String → String} {a b : Snapshot.Frame σ μ ε lim} (same : a.Alike g b) (t : Target)
    (previous : Option Front) : Both (Output.Alike g) (present t previous a) (present t previous b) := by
  obtain ⟨_,_,_,_,_,painted,_,shown⟩ := a
  obtain ⟨_,_,_,_,_,painted',_,shown'⟩ := b
  have eq : painted = painted' := same.painted
  subst eq shown shown'
  unfold present
  refine (Both.same rfl).bind fun _ _ _ => (Both.same rfl).bind fun _ _ _ => ?_
  have pixels := raster_same t previous _ _ same.displayList
  dsimp only at pixels
  refine .ok ⟨same,?_,rfl,?_⟩ <;> simp only [pixels]

end Presentation
end LeanGtk
