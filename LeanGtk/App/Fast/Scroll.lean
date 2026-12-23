import LeanGtk.App.Fast.Frame
import LeanGtk.Graphics.Fast.PageShift
import LeanGtk.Graphics.Fast.Tiles

/-! # Reuse translated pages during presentation (Plan.md §8.4 R-7, P-1, P-3)

One certified displacement supports both a bulk copy with a freshly
painted strip and retention of previously captured tiles. The ordinary
presentation path has a complete front, so it never allocates tiles.
-/

namespace LeanGtk.Presentation

variable {σ μ ε : Type} {lim : Limits}

/-- Evidence for both the target check and the translated display lists. -/
structure PageScroll (t : Target) (old : Front) (d : DisplayList) where
  dy : Int
  compatible : reusable t old
  hit : PageShift.detect old.surface.bounds old.displayList d = some dy

/-- Reject invalidated fronts before comparing any image data. -/
def pageScroll? (t : Target) (old : Front) (d : DisplayList) : Option (PageScroll t old d) :=
  if ok : reusable t old then
    match hit : PageShift.detect old.surface.bounds old.displayList d with
    | some dy => some ⟨dy,ok,hit⟩
    | none => none
  else none

private def painter (p : PaintedTree) : Scroll.Painter p.displayList :=
  ⟨Spans.renderPremul p,fun clip s hp =>
    (Spans.renderPremul_eq p clip s hp).symm.trans (p.render_eq clip s)⟩

private theorem premul (b : Front) : b.surface.Premul := by
  rw [b.correct]
  exact render_premul _ _ (Image.ofFn_premul _ _ _)

variable {t : Target} {old : Front} {d : DisplayList}

private theorem asFresh (ok : reusable t old) (b : DisplayList) :
    frame b t.background old.surface = fresh t b := by
  simp [frame,Surface.bounds,fresh,old.correct,ok.2.1,ok.2.2.1]

private theorem asFrame (ok : reusable t old) :
    old.surface = frame old.displayList t.background old.surface := by
  rw [asFresh ok,old.correct]
  simp [fresh,ok.2.1,ok.2.2.1,ok.2.2.2.1]

/-- Scroll the previous complete front and run prepared spans only on
the newly exposed rows. -/
def scrollRaster (p : PaintedTree) (plan : PageScroll t old p.displayList) : Surface :=
  Scroll.raster (painter p) t.background old.surface (premul old) plan.dy

/-- The clipped strip and the translated overlap give the exact fresh bytes. -/
theorem scrollRaster_eq (p : PaintedTree) (plan : PageScroll t old p.displayList) :
    scrollRaster p plan = fresh t p.displayList :=
  (PageShift.raster_eq (painter p) t.background old.surface (premul old)
    (asFrame plan.compatible) plan.hit).trans (asFresh plan.compatible _)
open Surface in
/-- Copy the clipped RGBA rows in bulk, sharing full-window storage. -/
def scrollBytes (s : Surface) (r : IRect) : ByteArray :=
  if r = s.bounds then s.bytes else
  let x := clipLo r.x0 s.w
  let y := clipLo r.y0 s.h
  let blank := FastSolid.image (clipHi r.x0 r.x1 s.w - x)
    (clipHi r.y0 r.y1 s.h - y) .transparent
  (s.copyRows r blank ⟨-x,-y⟩).bytes

open Surface in
/-- A clipped row copy sends the original RGBA channels in wire order. -/
theorem scrollBytes_eq (s : Surface) (r : IRect) :
    scrollBytes s r = rectBytes .rgba s r := by
  let x := clipLo r.x0 s.w
  let y := clipLo r.y0 s.h
  let w := clipHi r.x0 r.x1 s.w - x
  let h := clipHi r.y0 r.y1 s.h - y
  let blank := FastSolid.image w h .transparent
  let dst := if r = s.bounds then s else s.copyRows r blank ⟨-x,-y⟩
  have size : dst.w = w ∧ dst.h = h := by
    unfold dst
    split
    · rename_i full
      simp [w,h,x,y,full,bounds,clipHi,clipLo]
    · simp [blank,FastSolid.image_eq]
  obtain ⟨sz,rd,inside⟩ := rectBytes_spec_raw .rgba s r
  let ref : Surface := ⟨w,h,rectBytes .rgba s r,sz⟩
  have eq : scrollBytes s r = dst.bytes := by
    unfold scrollBytes dst
    split <;> rfl
  rw [eq]
  suffices dst = ref from congrArg Surface.bytes this
  apply ext_chanAt size.1 size.2
  intro i j k hk
  by_cases hb : ref.InB i j
  · have hi : i.toNat < w := by simp only [ref,InB] at hb; omega
    have hj : j.toNat < h := by simp only [ref,InB] at hb; omega
    have pos := (inside (x+i.toNat) (y+j.toNat)).mp
      ⟨Nat.le_add_right ..,Nat.add_lt_add_left hi _,Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩
    rw [chanAt_of_inB hb]
    change _ = Buf.rd (rectBytes .rgba s r) (4*(j.toNat*w+i.toNat)+k)
    rw [rd _ _ _ hi hj hk]
    have chan (f : Nat → UInt8) : PixelFormat.rgba.encode f k = f k := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    rw [chan]
    have ix : ((x + i.toNat : Nat) : Int) = i - -(x : Int) := by unfold InB at hb; omega
    have jy : ((y + j.toNat : Nat) : Int) = j - -(y : Int) := by unfold InB at hb; omega
    rw [ix,jy] at pos ⊢
    unfold dst
    split
    · rename_i full
      simp [x,y,full,bounds,clipLo]
    · rw [chanAt_copyRows _ _ _ _ _ _ hk,Buf.ite_pos ⟨hb,pos⟩]
  · rw [chanAt_of_not_inB hb,chanAt_of_not_inB]
    simpa [ref,InB,size.1,size.2] using hb

/-- Inspect the already compiled snapshot list. On a miss retain the existing
3× source reuse, direct image, clipped fresh and damage paths. -/
def scrollChoice : RasterChoice σ μ ε lim := fun target prev f =>
  match prev with
  | none => reuseChoice target none f
  | some b =>
    match pageScroll? target b f.displayList with
    | none => reuseChoice target (some b) f
    | some plan =>
      let move : PageScroll target b f.painted.displayList := f.displayList_eq ▸ plan
      some ⟨scrollRaster f.painted move,by rw [scrollRaster_eq,f.displayList_eq]⟩

private def scrollUpload (fmt : PixelFormat) (s : Surface) (delta : Damage) : Array PresentOp :=
  let r := uploadRect s delta
  if r.IsEmpty then #[] else
  if fmt = .rgba then #[⟨r,fmt,scrollBytes s r⟩]
  else upload fmt s delta

private theorem scrollUpload_eq (fmt : PixelFormat) (s : Surface) (delta : Damage) :
    scrollUpload fmt s delta = upload fmt s delta := by
  unfold scrollUpload
  dsimp only
  split
  · rename_i empty
    simp [upload,empty]
  split
  · rename_i nonempty rgba
    simp [upload,nonempty,rgba,scrollBytes_eq]
  · rfl

/-- Preserve the native damage rectangle, copying only its packed RGBA rows. -/
def scrollPresent (target : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) := do
  lim.check .side target.w
  lim.check .side target.h
  let some s := scrollChoice target prev f | present target prev f
  let delta := dirty target prev f.displayList
  return ⟨f,⟨target,f.displayList,s.val,s.property⟩,delta,scrollUpload target.format s.val delta⟩

private theorem sameOutput (target : Target) (f : Snapshot.Frame σ μ ε lim) (delta : Damage)
    (a b : Surface) (ha : a = fresh target f.displayList) (hb : b = fresh target f.displayList) :
    Output.mk f ⟨target,f.displayList,a,ha⟩ delta (upload target.format a delta) =
      Output.mk f ⟨target,f.displayList,b,hb⟩ delta (upload target.format b delta) := by
  subst a b
  rfl

/-- Inactive selector for paired evaluation at the runtime call site. -/
theorem present_eq_scrollPresent : @present = @scrollPresent := by
  funext σ μ ε lim target prev f
  simp only [present,scrollPresent,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  split
  · rfl
  split
  · rw [scrollUpload_eq]
    apply congrArg Except.ok
    apply sameOutput
  · rfl

/-- Optional retained tiles stay in their original grid. The accumulated
vertical offset maps grid coordinates into the current front, so a scroll
need not be a multiple of the tile side. -/
structure ScrollTiles (s : Surface) (g : Tiles.Grid) (slots : Nat) where
  offset : Int
  cache : Tiles.Cache g (fun x y => s.get x (y + offset)) slots

namespace ScrollTiles

variable {s : Surface} {g : Tiles.Grid} {slots : Nat}

/-- Start with a cache captured from the current surface. -/
def ofCache (c : Tiles.Cache g s.get slots) : ScrollTiles s g slots :=
  ⟨0,by simpa using c⟩

/-- Convert a viewport coordinate back to the tile's original row. -/
def read (tiles : ScrollTiles s g slots) (x y : Int) : Option Rgba :=
  tiles.cache.read x (y - tiles.offset)

/-- Complete coverage in both source and destination viewports. -/
def keep (canvas : Surface) (off dy : Int) (r : IRect) : Bool :=
  decide (0 ≤ r.x0 ∧ r.x1 ≤ canvas.w ∧ 0 ≤ r.y0 + off ∧ r.y1 + off ≤ canvas.h ∧
    0 ≤ r.y0 + off + dy ∧ r.y1 + off + dy ≤ canvas.h)

/-- Carry existing tiles across the same displacement used for presentation.
Drop tiles crossing either viewport boundary. The new front can come from
any certified raster path. -/
def retain (tiles : ScrollTiles old.surface g slots) (next : Front)
    (plan : PageScroll next.target old next.displayList) : ScrollTiles next.surface g slots :=
  ⟨tiles.offset + plan.dy, tiles.cache.retain _
    (fun k => keep old.surface tiles.offset plan.dy (g.rect k)) (by
      intro k ok x y inside
      unfold keep at ok
      have edges := of_decide_eq_true ok
      simp only [GRect.contains] at inside
      have src : old.surface.InB x (y + tiles.offset) := by unfold Surface.InB; omega
      have dst : old.surface.InB x (y + (tiles.offset + plan.dy)) := by unfold Surface.InB; omega
      have same := PageShift.detect_eq plan.hit x (y + (tiles.offset + plan.dy)) dst
        (by rw [← Int.add_assoc,Int.add_sub_cancel]; exact src) next.target.background
      rw [← Int.add_assoc,Int.add_sub_cancel] at same
      rw [next.correct,← asFresh plan.compatible,frame_get _ _ _ _ _ dst,← Int.add_assoc,← same]
      exact (congrArg (fun surface : Surface => surface.get x (y + tiles.offset))
        (asFrame plan.compatible)).trans (frame_get _ _ _ _ _ src))⟩

end ScrollTiles
/-- Skip page analysis for small targets and direct nearest images. -/
def dispatchPresent (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  if prev.isNone || t.w * t.h < 65536 then reusePresent t prev f
  else if f.displayList matches .clip (.rect _) (.container [.clip (.rect _) (.image _ .nearest)]) then
    reusePresent t prev f
  else if (prev.bind fun b => pageScroll? t b f.displayList |>.map PageScroll.dy).isSome then
    scrollPresent t prev f
  else incrementalPresent t prev f

/-- The choice of repaint strategy never changes the published result. -/
theorem present_eq_dispatchPresent : @present = @dispatchPresent := by
  funext σ μ ε lim t prev f
  unfold dispatchPresent
  rw [← present_eq_reusePresent,← present_eq_scrollPresent,← present_eq_incrementalPresent]
  simp

end LeanGtk.Presentation
