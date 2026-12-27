import LeanGtk.App.Frame
import LeanGtk.Graphics.Fast.Image
import LeanGtk.Graphics.Fast.Nearest

/-! # Full-frame integer blits (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8)

A PixelView covering the whole canvas has two device clips, one centred
nearest-neighbour transform and no siblings. Check the whole shape, both
clips, the exact transform, dimensions and opacity before replacing the
raster. Keep the original damage calculation and upload rectangle. This
dispatch is enabled for Runtime through surfacePresent (experiment 16.4h).
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Presentation
attribute [local csimp] LeanGtk.Image.Fast.scaleNearest_eq_triple

variable {σ μ ε : Type} {lim : Limits}

namespace BlitOpacity

/-- Reference alpha check in reverse pixel order. A missing byte reads as zero. -/
def scan (bytes : ByteArray) : Nat → Bool
  | 0 => true
  | n+1 => Buf.rd bytes (4*n+3) == 255 && scan bytes n

private theorem back (i : USize) (h : 4 ≤ i) :
    (i-1).toNat + 1 = i.toNat ∧ (i-4).toNat + 4 = i.toNat := by
  have one : (1 : USize) ≤ i := by
    simp only [USize.le_iff_toNat_le] at h ⊢
    simp at h ⊢
    omega
  rw [USize.toNat_sub_of_le _ _ one,USize.toNat_sub_of_le _ _ h]
  rw [USize.le_iff_toNat_le] at h
  simp at h ⊢
  omega

-- i is the exclusive byte end. Both the bounds and the termination
-- measure erase, leaving a single machine-word cursor.
private def loop (b : ByteArray) (i : USize) (bound : i.toNat ≤ b.size) : Bool :=
  if h : 4 ≤ i then
    b.uget (i-1) (by have := back i h; omega) == 255 &&
      loop b (i-4) (by have := back i h; omega)
  else true
termination_by i.toNat
decreasing_by have := back i h; omega

private theorem loop_eq (b : ByteArray) (n : Nat) (i : USize) (bound)
    (pos : i.toNat = 4*n) : loop b i bound = scan b n := by
  induction n generalizing i with
  | zero =>
    have stop : ¬ 4 ≤ i := by simp [USize.le_iff_toNat_le,pos]
    rw [loop,dite_eq_right stop,scan]
  | succ n ih =>
    have step : 4 ≤ i := by simp [USize.le_iff_toNat_le,pos]; omega
    obtain ⟨alpha,prev⟩ := back i step
    have whereAt : (i-1).toNat = 4*n+3 := by omega
    have read : ∀ h, b.uget (i-1) h = Buf.rd b (4*n+3) := by
      intro h
      rw [← whereAt,Buf.rd,dite_eq_left h]
      cases b
      rfl
    rw [loop,dite_eq_left step,read,ih (i-4) _ (by omega),scan]

/-- Scan the first n RGBA pixels with a checked byte cursor. Use the
reference on an undersized buffer or a range too large for USize. -/
def scanFast (b : ByteArray) (n : Nat) : Bool :=
  if fits : 4*n ≤ b.size ∧ 4*n < USize.size then
    loop b (4*n).toUSize (by
      rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt fits.2]
      exact fits.1)
  else scan b n

/-- Full function equality for optional local compiler substitution. -/
theorem scan_eq_scanFast : scan = scanFast := by
  funext b n
  unfold scanFast
  split
  · rename_i fits
    exact (loop_eq b n _ _ (by
      rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt fits.2])).symm
  · rfl

end BlitOpacity
open BlitOpacity
attribute [local csimp] BlitOpacity.scan_eq_scanFast

private theorem scan_read (bytes : ByteArray) (n i : Nat) (h : scan bytes n) (hi : i < n) :
    Buf.rd bytes (4*i+3) = 255 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem alpha_at (img : Image) (ok : scan img.bytes (img.w * img.h))
    (x y : Int) (inside : img.InB x y) : (img.get x y).a = 255 := by
  change img.chanAt x y 3 = 255
  rw [Surface.chanAt_of_inB inside]
  apply scan_read _ _ _ ok
  unfold Surface.InB at inside
  rw [Nat.mul_comm img.w]
  have h := Nat.mul_le_mul_right img.w (show y.toNat + 1 ≤ img.h by omega)
  rw [Nat.succ_mul] at h
  omega

private def matrix (k : Nat) : Aff :=
  ⟨(k : Int),0,0,(k : Int),(0 : Int) + (1/2 : Rat),(0 : Int) + (1/2 : Rat)⟩

private def picture (a b : IRect) (m : Aff) (img : Image) : DisplayList :=
  .clip (.rect a) (.container [.clip (.rect b) (.container [.transform m (.image img .nearest)])])

private theorem draw (k : Nat) (hk : 0 < k) (img : Image) (bg : Rgba)
    (alpha : scan img.bytes (img.w*img.h)) (x y : Int)
    (inside : img.InB (x/k) (y/k)) :
    ⟦DisplayList.transform (matrix k) (.image img .nearest)⟧ (x,y) bg = img.get (x/k) (y/k) := by
  obtain ⟨g,hg,indices⟩ := FastNearest.integer_zoom (k : Int) (by omega) (0,0)
  change FastNearest.prepare? (matrix k) = some g at hg
  have det : (matrix k).det ≠ 0 := by
    unfold FastNearest.prepare? at hg
    split at hg
    · exact (by assumption : (matrix k).b = 0 ∧ (matrix k).c = 0 ∧ (matrix k).det ≠ 0).2.2
    · contradiction
  obtain ⟨ix,iy⟩ := indices (x,y)
  simp only [Int.sub_zero] at ix iy
  simp only [DisplayList.denote,DisplayList.eval,det,↓reduceIte,Aff.mul_id,Rgba.modulate_full,
    ← FastNearest.sample_eq hg,FastNearest.Grid.sample,ix,iy]
  exact over₈_opaque _ _ (alpha_at img alpha _ _ inside)

private theorem blit_fresh (t : Target) (a b : IRect) (m : Aff) (k : Nat) (img s : Image)
    (ok : 0 < k ∧ k*img.w = t.w ∧ k*img.h = t.h ∧ a = (⟨0,0,t.w,t.h⟩ : IRect) ∧
      b = a ∧ m = matrix k ∧ scan img.bytes (img.w*img.h))
    (scaled : Image.Fast.scaleNearest lim k img = .ok s) :
    s = fresh t (picture a b m img) := by
  obtain ⟨hk,sw,sh,rfl,rfl,rfl,alpha⟩ := ok
  rw [Image.Fast.scaleNearest_eq] at scaled
  obtain ⟨hw,hh,premul,read⟩ := Image.scaleNearest_spec hk scaled
  have width := hw.trans sw
  have height := hh.trans sh
  have eq (d : DisplayList) : frame d t.background s = fresh t d := by
    simp [frame,Surface.bounds,width,height,fresh]
  rw [← eq]
  apply Surface.ext_get (by simp [frame]) (by simp [frame]) premul (frame_premul _ _ _)
  intro x y
  by_cases hi : s.InB x y
  · have hb : (⟨0,0,t.w,t.h⟩ : IRect).contains ⟨x,y⟩ := by
      rw [← width,← height]
      exact hi
    rw [frame_get _ _ _ _ _ hi,read]
    simp only [picture,DisplayList.denote_clip_rect,hb,↓reduceIte,
      DisplayList.denote_cons,DisplayList.denote_empty]
    symm
    apply draw k hk img _ alpha
    unfold Surface.InB at hi
    rw [hw,hh] at hi
    exact ⟨((Image.ediv_range hk).mpr ⟨hi.1,hi.2.1⟩).1,
      ((Image.ediv_range hk).mpr ⟨hi.1,hi.2.1⟩).2,
      (Image.ediv_range hk).mpr hi.2.2⟩
  · rw [Surface.get_of_not_inB hi,Surface.get_of_not_inB]
    simpa [Surface.InB,frame] using hi

/-- Return a certified replacement only for opaque exact integer PixelView zooms. -/
def blit? (lim : Limits) (t : Target) (d : DisplayList) : Option {s : Surface // s = fresh t d} :=
  match d with
  | .clip (.rect a) (.container [.clip (.rect b) (.container [.transform m (.image img .nearest)])]) =>
    let k := t.w / img.w
    if ok : 0 < k ∧ k*img.w = t.w ∧ k*img.h = t.h ∧ a = (⟨0,0,t.w,t.h⟩ : IRect) ∧
        b = a ∧ m = matrix k ∧ scan img.bytes (img.w*img.h) then
      match scaled : Image.Fast.scaleNearest lim k img with
      | .ok s => some ⟨s,blit_fresh t a b m k img s ok scaled⟩
      | .error _ => none
    else none
  | _ => none

-- A side check suffices to establish existence of the scaled image. Its
-- construction below is proof-only, so inspecting a previous front never
-- expands its pixels again.
private theorem zoom3_fresh (t : Target) (a b : IRect) (m : Aff) (img : Image)
    (ok : 3*img.w = t.w ∧ 3*img.h = t.h ∧ a = (⟨0,0,t.w,t.h⟩ : IRect) ∧
      b = a ∧ m = matrix 3 ∧ scan img.bytes (img.w*img.h))
    (hw : t.w ≤ lim.side) (hh : t.h ≤ lim.side) :
    Image.scaleNearest lim 3 img = .ok (fresh t (picture a b m img)) := by
  have scaled := Image.generate_isOk (lim := lim)
    (fun x y => img.get (x / 3 : Nat) (y / 3 : Nat))
    (show 3*img.w ≤ lim.side by rw [ok.1]; exact hw)
    (show 3*img.h ≤ lim.side by rw [ok.2.1]; exact hh)
  have same := blit_fresh (lim := lim) t a b m 3 img _ ⟨by decide,ok⟩
    (by rw [Image.Fast.scaleNearest_eq]; exact scaled)
  rw [← same]
  exact scaled

private def zoom3? (lim : Limits) (t : Target) (d : DisplayList) :
    Option {img : Image // Image.scaleNearest lim 3 img = .ok (fresh t d)} :=
  match d with
  | .clip (.rect a) (.container [.clip (.rect b) (.container [.transform m (.image img .nearest)])]) =>
    if ok : t.w ≤ lim.side ∧ t.h ≤ lim.side ∧ 3*img.w = t.w ∧ 3*img.h = t.h ∧
        a = (⟨0,0,t.w,t.h⟩ : IRect) ∧ b = a ∧ m = matrix 3 ∧ scan img.bytes (img.w*img.h) then
      some ⟨img,zoom3_fresh t a b m img ok.2.2 ok.1 ok.2.1⟩
    else none
  | _ => none

/-- Recover the source of a complete opaque 3× front under the current limits.
Checks the display list and scans source alpha bytes. The front certificate
identifies the expanded surface without rendering or scaling at runtime. -/
def source? (lim : Limits) (old : Front) :
    Option {img : Image // Image.scaleNearest lim 3 img = .ok old.surface} :=
  match zoom3? lim old.target old.displayList with
  | some img => some ⟨img.val,by rw [old.correct]; exact img.property⟩
  | none => none

/-- Run a certified 3× scaler on a matching current display list. A scaler
may close over a previous source and surface for row reuse. -/
@[inline] def blit3With? (lim : Limits) (scale : Image → Result Image)
    (correct : ∀ img, scale img = Image.scaleNearest lim 3 img) (t : Target) (d : DisplayList) :
    Option {s : Surface // s = fresh t d} :=
  match zoom3? lim t d with
  | some img =>
    match h : scale img.val with
    | .ok s => some ⟨s,Except.ok.inj (h.symm.trans ((correct img.val).trans img.property))⟩
    | .error _ => none
  | none => none

/-- A full, opaque and in-budget 3× view always yields its actual source. -/
theorem source?_of_zoom (old : Front) (img : Image)
    (hw : old.target.w ≤ lim.side) (hh : old.target.h ≤ lim.side)
    (width : 3*img.w = old.target.w) (height : 3*img.h = old.target.h)
    (alpha : scan img.bytes (img.w*img.h))
    (shape : let r : IRect := ⟨0,0,old.target.w,old.target.h⟩
      old.displayList = .clip (.rect r) (.container [.clip (.rect r) (.container
        [.transform (⟨3,0,0,3,1/2,1/2⟩ : Aff) (.image img .nearest)])])) :
    (source? lim old).map Subtype.val = some img := by
  rcases old with ⟨t,d,s,hs⟩
  dsimp only at *
  subst d
  unfold source?
  dsimp only
  have mat : (⟨3,0,0,3,1/2,1/2⟩ : Aff) = matrix 3 := by simp [matrix,Rat.zero_add]
  simp only [zoom3?,hw,hh,width,height,alpha,mat,true_and,dite_true]
  rfl

/-- Any certified scaler reproduces a recognized front when supplied
the same display list and target, even if its internal cache differs. -/
theorem blit3With?_of_source (old : Front) (scale : Image → Result Image)
    (correct : ∀ img, scale img = Image.scaleNearest lim 3 img)
    (hit : (source? lim old).isSome) :
    (blit3With? lim scale correct old.target old.displayList).map Subtype.val =
      some old.surface := by
  unfold source? at hit
  unfold blit3With?
  cases h : zoom3? lim old.target old.displayList with
  | none => simp [h] at hit
  | some img =>
    have ok := (correct img.val).trans img.property
    dsimp only
    split
    · rename_i s hs
      exact congrArg some ((Except.ok.inj (hs.symm.trans ok)).trans old.correct.symm)
    · rename_i e he
      rw [ok] at he
      contradiction

-- A full RGBA upload can share the immutable front buffer. Repacking all
-- the channels here would add another per-byte loop after the row copies.
private theorem rgba_encode (f : Nat → UInt8) (k : Nat) (h : k < 4) :
    PixelFormat.rgba.encode f k = f k := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

private theorem rgba_bytes (s : Surface) : Surface.rectBytes .rgba s s.bounds = s.bytes := by
  simp [Surface.rectBytes,Surface.bounds,Surface.clipHi,Surface.clipLo]
  apply Buf.ext_rd
  · rw [(Buf.buildRows_spec ..).1,s.size_eq,Nat.mul_comm s.h]
  intro i hi
  rw [(Buf.buildRows_spec ..).1] at hi
  have pos : 0 < 4*s.w := by
    by_cases h : 4*s.w = 0
    · simp [h] at hi
    · omega
  let r := i / (4*s.w)
  let c := i % (4*s.w)
  have hr : r < s.h := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have hc : c < 4*s.w := Nat.mod_lt _ pos
  have addr : r*(4*s.w)+c = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i _
  rw [← addr,(Buf.buildRows_spec ..).2 _ _ hr hc]
  rw [rgba_encode _ _ (by omega)]
  unfold Surface.off
  rw [Nat.mul_add,Nat.mul_left_comm 4 r s.w,Nat.add_assoc,Nat.div_add_mod]

private def transfer (fmt : PixelFormat) (s : Surface) (delta : Damage) : Array PresentOp :=
  let r := uploadRect s delta
  if fmt = .rgba ∧ r = s.bounds ∧ ¬ r.IsEmpty then #[⟨r,fmt,s.bytes⟩]
  else upload fmt s delta

private theorem transfer_eq (fmt : PixelFormat) (s : Surface) (delta : Damage) :
    transfer fmt s delta = upload fmt s delta := by
  unfold transfer
  dsimp only
  split
  · rename_i h
    obtain ⟨rfl,full,nonempty⟩ := h
    rw [full] at nonempty
    simp only [upload,nonempty,↓reduceIte,full,rgba_bytes]
  · rfl

/-- A replacement raster supplies the same bytes as a fresh render, or delegates
to the existing presentation path. Selection happens after both side checks. -/
abbrev RasterChoice (σ μ ε : Type) (lim : Limits) :=
  (t : Target) → Option Front → (f : Snapshot.Frame σ μ ε lim) →
    Option {s : Surface // s = fresh t f.displayList}

/-- Retain damage and share the packed front for full RGBA uploads. -/
@[inline] def presentWith (choose : RasterChoice σ μ ε lim)
    (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) := do
  lim.check .side t.w
  lim.check .side t.h
  let some s := choose t previous f | present t previous f
  let delta := dirty t previous f.displayList
  return ⟨f,⟨t,f.displayList,s.val,s.property⟩,delta,transfer t.format s.val delta⟩

private theorem unique_output (t : Target) (f : Snapshot.Frame σ μ ε lim) (delta : Damage)
    (s r : Surface) (hs : s = fresh t f.displayList) (hr : r = fresh t f.displayList) :
    Output.mk f ⟨t,f.displayList,s,hs⟩ delta (upload t.format s delta) =
      Output.mk f ⟨t,f.displayList,r,hr⟩ delta (upload t.format r delta) := by
  subst s r
  rfl

/-- All certified choices preserve the complete result including the fallback. -/
theorem presentWith_eq (choose : RasterChoice σ μ ε lim) :
    @present σ μ ε lim = presentWith choose := by
  funext t prev f
  simp only [present,presentWith,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  split
  · rfl
  split
  · rw [transfer_eq]
    apply congrArg Except.ok
    apply unique_output
  · rfl

/-- Preserve both size checks and the previous front's damage semantics.
A failed shape check uses the ordinary raster and presentation code. -/
def fastPresent (t : Target) (previous : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  presentWith (fun target _ frame => blit? lim target frame.displayList) t previous f

/-- The replacement preserves every snapshot, front, damage region,
upload and rejection, including the reference fallback. -/
theorem present_eq_fastPresent : @present = @fastPresent := by
  funext σ μ ε lim
  exact presentWith_eq (fun t _ f => blit? lim t f.displayList)

end LeanGtk.Presentation
