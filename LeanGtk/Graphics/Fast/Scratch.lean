import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.Solid
import LeanGtk.Graphics.Fast.SolidRow

/-! # Reusable coverage storage for shape draws (Plan.md §4.3 R-6, R-7, §8.4 P-1)

The span renderer allocates one coverage mask per shape and per glyph, grown
by pushes from an empty buffer. This module draws a shape with a mask buffer
that the caller passes in and receives back. Rows overwrite the old bytes in
place and extend the buffer only past its end, so nothing is cleared. A draw
reads only the prefix that it has just written. Stale bytes after that prefix
are allowed, because a `ByteArray` cannot shrink in place.

The buffer returned by a draw has at most `retained lim` bytes. A larger one
is dropped, so one huge draw does not pin its memory. This path is opt-in.
-/

namespace LeanGtk.RasterScratch
open Raster

/-- Storage carried between draws. Its size and contents have no meaning. -/
structure Scratch where
  /-- The coverage bytes of earlier draws, or anything else. -/
  bytes : ByteArray := .empty
  deriving Inhabited

/-- Most bytes kept between draws: 64 full-width rows, 1 MiB by default. -/
def retained (lim : Limits) : Nat := 64 * lim.side

/-- Release rule: keep a buffer within the limit and drop a larger one. -/
def release (lim : Limits) (bytes : ByteArray) : Scratch :=
  if bytes.size ≤ retained lim then ⟨bytes⟩ else ⟨.empty⟩

/-- Every released scratch is within the limit. -/
theorem release_le (lim : Limits) (bytes : ByteArray) :
    (release lim bytes).bytes.size ≤ retained lim := by
  unfold release
  split
  · assumption
  · exact Nat.zero_le _

/-! ## Writing coverage over stale bytes -/

/-- A buffer with the number of bytes written by the current draw. -/
structure Cursor where
  /-- Written bytes first, then stale bytes. -/
  bytes : ByteArray
  /-- Length of the written prefix. -/
  used : Nat

@[inline] private def put (b : ByteArray) (n : Nat) (v : UInt8) : ByteArray :=
  if h : n < b.size then b.set n v h else b.push v

private def putRun (b : ByteArray) (n len : Nat) (v : UInt8) : ByteArray :=
  match len with
  | 0 => b
  | m+1 => putRun (put b n v) (n+1) m v

private def emit (c : Cursor) (len : Nat) (v : UInt8) : Cursor :=
  let ⟨b,n⟩ := c
  ⟨putRun b n len v,n+len⟩

/-- The written prefix is `out`. The buffer started with `cap` bytes and grew
only as far as the prefix needed. -/
def Holds (cap : Nat) (out : ByteArray) (c : Cursor) : Prop :=
  out.size = c.used ∧ c.bytes.size = max cap c.used ∧
    ∀ i, i < c.used → Buf.rd c.bytes i = Buf.rd out i

private theorem holds_put {cap : Nat} {out b : ByteArray} {n : Nat}
    (h : Holds cap out ⟨b,n⟩) (v : UInt8) : Holds cap (out.push v) ⟨put b n v,n+1⟩ := by
  obtain ⟨size,room,same⟩ := h
  dsimp only at size room same
  unfold put
  split
  · rename_i lt
    have eq : b.set n v lt = Buf.wr b n v := by simp [Buf.wr,lt]
    refine ⟨by simp [ByteArray.size_push,size], ?_, fun i hi => ?_⟩
    · dsimp only
      rw [Buf.size_set]
      omega
    · dsimp only at hi ⊢
      rw [eq,Buf.rd_wr,Buf.rd_push]
      by_cases e : i = n
      · simp [e,lt,size]
      · rw [Buf.ite_neg (by omega),Buf.ite_pos (by omega),same i (by omega)]
  · rename_i ge
    refine ⟨by simp [ByteArray.size_push,size], ?_, fun i hi => ?_⟩
    · dsimp only
      rw [ByteArray.size_push]
      omega
    · dsimp only at hi ⊢
      rw [Buf.rd_push,Buf.rd_push,show b.size = n by omega,size]
      split
      · exact same i (by omega)
      · rfl

/-- Two consumers of the same runs stay related if each run keeps them related. -/
theorem foldRuns_rel {α β : Type} (R : α → β → Prop) (f : α → Nat → UInt8 → α)
    (g : β → Nat → UInt8 → β) (step : ∀ a b n v, R a b → R (f a n v) (g b n v))
    (xs : Sparse.Changes) (S w : Nat) (a : α) (b : β) (h : R a b) :
    R (Sparse.foldRuns xs S w a f) (Sparse.foldRuns xs S w b g) := by
  have gap (i j : Nat) (c : Int) (a : α) (b : β) (h : R a b) :
      R (if i < j then f a (j-i) (covByte S c) else a)
        (if i < j then g b (j-i) (covByte S c) else b) := by
    split
    · exact step _ _ _ _ h
    · exact h
  unfold Sparse.foldRuns
  generalize xs.mergeSort _ = ys
  generalize (0 : Nat) = i
  generalize (0 : Int) = c
  induction ys generalizing i c a b with
  | nil => exact gap i w c a b h
  | cons y ys ih => exact ih _ _ (gap i (max i (min y.1 w)) c a b h) _ _

private theorem holds_row {cap : Nat} {out : ByteArray} {c : Cursor} (h : Holds cap out c)
    (xs : Sparse.Changes) (S w : Nat) :
    Holds cap (Sparse.pushRow xs S w out) (Sparse.foldRuns xs S w c emit) := by
  apply foldRuns_rel (Holds cap) _ emit _ xs S w out c h
  intro out c n v h
  obtain ⟨b,k⟩ := c
  induction n generalizing out b k with
  | zero => exact h
  | succ n ih =>
    have next := ih _ _ _ (holds_put h v)
    have eq : emit ⟨b,k⟩ (n+1) v = emit ⟨put b k v,k+1⟩ n v := by
      simp only [emit,putRun,Cursor.mk.injEq,true_and]
      omega
    rw [eq]
    exact next

/-! ## Rows -/

private structure State where
  idx : Nat
  active : Array Edge
  cur : Cursor

private def rowStep (rule : FillRule) (es : Array Edge) (S w : Nat) (bx r : Int)
    (st : State) : State :=
  let ⟨idx,active,cur⟩ := st
  let top := r * subUnit
  let ev := activate es (top + subUnit) es.size idx active
  let act := ev.2.filter (fun e => top < e.y1)
  let changes := Sparse.sampleLoop rule S w bx top act S 0 []
  ⟨ev.1,act,Sparse.foldRuns changes S w cur emit⟩

private def rows (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    Nat → Int → State → State
  | 0, _, st => st
  | fuel+1, r, st => rows rule es S w bx fuel (r+1) (rowStep rule es S w bx r st)

private def Same (cap : Nat) (a : RState) (b : State) : Prop :=
  a.idx = b.idx ∧ a.active = b.active ∧ Holds cap a.out b.cur

private theorem rows_same (cap : Nat) (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int)
    (fuel : Nat) (r : Int) (a : RState) (b : State) (h : Same cap a b) :
    Same cap (rowLoop rule es S w bx fuel r a) (rows rule es S w bx fuel r b) := by
  induction fuel generalizing r a b with
  | zero => exact h
  | succ fuel ih =>
    rw [rowLoop,rows,← Sparse.rowStep_eq]
    apply ih
    obtain ⟨idx,active,cur⟩ := b
    obtain ⟨hi,ha,hc⟩ := h
    dsimp only at hi ha hc
    subst hi ha
    refine ⟨rfl,rfl,?_⟩
    simp only [Sparse.rowStep,Sparse.copyRow_eq]
    exact holds_row hc ..

/-! ## A mask in borrowed storage -/

/-- Keep a buffer that is large enough. Otherwise allocate the exact size once,
instead of growing the old buffer by repeated copies.

Return a cursor and not the bare buffer. Storing the buffer in a constructor
makes the compiler pass the scratch as owned through `coverage` and `draw`.
With a bare result it is borrowed, and the first write of each draw copies it. -/
def reserve (s : Scratch) (need : Nat) : Cursor :=
  if need ≤ s.bytes.size then ⟨s.bytes,0⟩ else ⟨ByteArray.emptyWithCapacity need,0⟩

/-- Fill sorted edges into the front of the scratch storage. The window is
`(x0, y0, w, h)` as returned by `Raster.maskRect`. -/
def coverage (cfg : Config) (scratch : Scratch) (es : Array Edge) (rule : FillRule)
    (rc : Int × Int × Nat × Nat) : ByteArray :=
  (rows rule es cfg.samples rc.2.2.1 (rc.1 * subUnit) rc.2.2.2 rc.2.1
    ⟨0,#[],reserve scratch (rc.2.2.1*rc.2.2.2)⟩).cur.bytes

/-- For any scratch, the front of the storage is the reference mask. The
storage keeps its size when the mask fits and otherwise has the mask's size. -/
theorem coverage_spec (cfg : Config) (scratch : Scratch) (edges : Array Edge) (rule : FillRule)
    (clip : IRect) :
    let b := coverage cfg scratch (sortEdges edges) rule (maskRect (sortEdges edges) clip)
    let m := fill edges rule clip cfg
    b.size = max scratch.bytes.size m.data.size ∧
      ∀ i, i < m.data.size → Buf.rd b i = Buf.rd m.data i := by
  dsimp only
  let rc := maskRect (sortEdges edges) clip
  let c := reserve scratch (rc.2.2.1*rc.2.2.2)
  have start : c.used = 0 := by
    unfold c reserve
    split <;> rfl
  have h := rows_same c.bytes.size rule (sortEdges edges) cfg.samples rc.2.2.1 (rc.1 * subUnit)
    rc.2.2.2 rc.2.1 {} ⟨0,#[],c⟩
    ⟨rfl,rfl,start.symm,by dsimp only; omega,fun _ h => absurd (start ▸ h) (Nat.not_lt_zero _)⟩
  obtain ⟨_,_,size,room,same⟩ := h
  have ms : (fill edges rule clip cfg).data.size = rc.2.2.1*rc.2.2.2 :=
    (fill edges rule clip cfg).size_eq
  change (fill edges rule clip cfg).data.size = _ at size
  refine ⟨?_, fun i hi => same i (size ▸ hi)⟩
  refine room.trans ?_
  rw [← size,ms]
  unfold c reserve
  split
  · rfl
  · dsimp only
    rw [Buf.size_emptyWithCapacity]
    omega

private def full (b : ByteArray) : Nat → Bool
  | 0 => true
  | n+1 => Buf.rd b n == 255 && full b n

private theorem full_congr (a b : ByteArray) (n : Nat)
    (h : ∀ i, i < n → Buf.rd a i = Buf.rd b i) : full a n = full b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [full,full,h n (by omega),ih fun i hi => h i (by omega)]

private theorem full_read (b : ByteArray) (n i : Nat) (h : full b n) (hi : i < n) :
    Buf.rd b i = 255 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [full,Bool.and_eq_true,beq_iff_eq] at h
    by_cases eq : i = n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (by omega)

private def window (rc : Int × Int × Nat × Nat) : IRect :=
  ⟨rc.1,rc.2.1,rc.1+rc.2.2.1,rc.2.1+rc.2.2.2⟩

private def source (rc : Int × Int × Nat × Nat) (b : ByteArray) (paint : Paint) (p : Px) : Rgba :=
  let k := if (window rc).contains ⟨p.1,p.2⟩ then
    Buf.rd b ((p.2-rc.2.1).toNat*rc.2.2.1 + (p.1-rc.1).toNat) else 0
  if k == 0 then .transparent else
  let c := DisplayList.samplePaint Aff.id p paint
  if k == 255 then c else c.modulate k

/-- The mask at the front of the storage. The bytes after it are stale. -/
private def front (rc : Int × Int × Nat × Nat) (b : ByteArray) : SolidRow.Cover :=
  ⟨rc.1,rc.2.1,rc.2.2.1,rc.2.2.2,b,0,rc.2.2.1⟩

private def stamp (clip : IRegion) (rc : Int × Int × Nat × Nat) (b : ByteArray) (paint : Paint)
    (s : Surface) : Surface :=
  let active := clip ∩ GRegion.ofRect (window rc)
  match active.rects, paint with
  | [r],.solid c =>
    if c.a == 255 && full b (rc.2.2.1*rc.2.2.2) then FastSolid.fillRect s r c
    else SolidRow.rowsIn s r (front rc b) c
  | _,_ => Blend.rows s active (source rc b paint)

/-- Paint a coverage mask through a clip: the source colour of each pixel is
scaled by its coverage and composited over the destination. -/
def paintMask (clip : IRegion) (m : Mask) (paint : Paint) (s : Surface) : Surface :=
  s.mapRegion (clip ∩ .ofRect m.bounds) fun p c =>
    over₈ ((DisplayList.samplePaint Aff.id p paint).modulate (m.get p.1 p.2)) c

private theorem front_eq (m : Mask) (b : ByteArray)
    (same : ∀ i, i < m.data.size → Buf.rd b i = Buf.rd m.data i) (x y : Int) :
    (front (m.x0,m.y0,m.w,m.h) b).get x y = m.get x y := by
  rw [Mask.get]
  simp only [front,SolidRow.Cover.get,Nat.zero_add]
  change (if m.bounds.contains ⟨x,y⟩ then _ else _) = _
  split
  · rename_i h
    simp only [Mask.bounds,GRect.contains] at h
    exact same _ (m.idx_lt (by omega) (by omega))
  · rfl

private theorem source_eq (m : Mask) (b : ByteArray)
    (same : ∀ i, i < m.data.size → Buf.rd b i = Buf.rd m.data i) (paint : Paint) (p : Px) :
    source (m.x0,m.y0,m.w,m.h) b paint p =
      (DisplayList.samplePaint Aff.id p paint).modulate (m.get p.1 p.2) := by
  have cov : (if (window (m.x0,m.y0,m.w,m.h)).contains ⟨p.1,p.2⟩ then
      Buf.rd b ((p.2-m.y0).toNat*m.w + (p.1-m.x0).toNat) else 0) = m.get p.1 p.2 := by
    rw [Mask.get]
    change (if m.bounds.contains ⟨p.1,p.2⟩ then _ else _) = _
    split
    · rename_i h
      simp only [Mask.bounds,GRect.contains] at h
      exact same _ (m.idx_lt (by omega) (by omega))
    · rfl
  unfold source
  dsimp only
  rw [cov]
  split
  · rename_i h; rw [eq_of_beq h,Rgba.modulate_zero]
  split
  · rename_i h; rw [eq_of_beq h,Rgba.modulate_full]
  · rfl

private theorem stamp_eq (clip : IRegion) (m : Mask) (b : ByteArray)
    (same : ∀ i, i < m.data.size → Buf.rd b i = Buf.rd m.data i) (paint : Paint) (s : Surface) :
    stamp clip (m.x0,m.y0,m.w,m.h) b paint s = paintMask clip m paint s := by
  have blend : Blend.rows s (clip ∩ .ofRect (window (m.x0,m.y0,m.w,m.h)))
      (source (m.x0,m.y0,m.w,m.h) b paint) = paintMask clip m paint s := by
    rw [Blend.rows_eq,funext (source_eq m b same paint)]
    rfl
  unfold stamp
  dsimp only
  split
  · rename_i r c hr
    split
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      rw [FastSolid.fillRect_eq]
      apply Surface.ext_chanAt (by simp [paintMask]) (by simp [paintMask])
      intro x y k hk
      rw [paintMask,Surface.chanAt_fillRect _ _ _ _ _ hk,Surface.chanAt_mapRegion _ _ _ _ _ hk]
      have eq : (clip ∩ .ofRect m.bounds).contains ⟨x,y⟩ ↔ r.contains ⟨x,y⟩ := by
        change (clip ∩ .ofRect (window (m.x0,m.y0,m.w,m.h))).contains ⟨x,y⟩ ↔ _
        simp [GRegion.contains,hr]
      simp only [← eq]
      split
      · rename_i inside
        have hm := (GRegion.contains_ofRect _ _).mp
          (((GRegion.contains_inter _ _ _).mp inside.1).2)
        have cov : m.get x y = 255 := by
          rw [Mask.get,Buf.ite_pos hm]
          simp only [Mask.bounds,GRect.contains] at hm
          have lt := m.idx_lt (i := (x-m.x0).toNat) (j := (y-m.y0).toNat) (by omega) (by omega)
          rw [← same _ lt]
          exact full_read _ _ _ ok.2 (m.size_eq ▸ lt)
        simp only [DisplayList.samplePaint,cov,Rgba.modulate_full,over₈_opaque c _ ok.1]
      · rfl
    · have single : clip ∩ .ofRect m.bounds = .ofRect r := by
        change (clip ∩ .ofRect (window (m.x0,m.y0,m.w,m.h))) = _
        cases h : clip ∩ .ofRect (window (m.x0,m.y0,m.w,m.h)); simp_all [GRegion.ofRect]
      rw [SolidRow.rowsIn_eq,paintMask,single]
      simp only [front_eq m b same,DisplayList.samplePaint]
  · exact blend

/-! ## Draws -/

/-- One prepared shape: device edges, fill rule and paint under a clip. -/
structure Draw where
  /-- Device pixels that may change. -/
  clip : IRegion
  /-- Source colour or gradient in device coordinates. -/
  paint : Paint
  /-- Flattened outline in subpixel units. -/
  edges : Array Edge
  /-- Winding rule. -/
  rule : FillRule

/-- Reference draw: fill a fresh mask with the dense filler and paint it. -/
def drawRef (cfg : Config) (d : Draw) (s : Surface) : Surface :=
  paintMask d.clip (Raster.fill d.edges d.rule (d.clip.bounds ∩ s.bounds) cfg) d.paint s

/-- The mask bytes that a draw needs on a surface. -/
def need (d : Draw) (s : Surface) : Nat :=
  let rc := maskRect (sortEdges d.edges) (d.clip.bounds ∩ s.bounds)
  rc.2.2.1*rc.2.2.2

/-- Draw with the coverage bytes in the scratch and hand the storage back. -/
def draw (lim : Limits) (cfg : Config) (scratch : Scratch) (d : Draw) (s : Surface) :
    Surface × Scratch :=
  let es := sortEdges d.edges
  let rc := maskRect es (d.clip.bounds ∩ s.bounds)
  let bytes := coverage cfg scratch es d.rule rc
  let out := stamp d.clip rc bytes d.paint s
  (out,release lim bytes)

/-- The surface never depends on the scratch: it is the reference draw. -/
theorem draw_eq (lim : Limits) (cfg : Config) (scratch : Scratch) (d : Draw) (s : Surface) :
    (draw lim cfg scratch d s).1 = drawRef cfg d s :=
  stamp_eq d.clip (Raster.fill d.edges d.rule (d.clip.bounds ∩ s.bounds) cfg) _
    (coverage_spec cfg scratch d.edges d.rule (d.clip.bounds ∩ s.bounds)).2 d.paint s

/-- Exact size of the returned storage: the larger of the old storage and the
mask, or nothing when that exceeds the retained limit. -/
theorem draw_size (lim : Limits) (cfg : Config) (scratch : Scratch) (d : Draw) (s : Surface) :
    (draw lim cfg scratch d s).2.bytes.size =
      if max scratch.bytes.size (need d s) ≤ retained lim then max scratch.bytes.size (need d s)
      else 0 := by
  have size := (coverage_spec cfg scratch d.edges d.rule (d.clip.bounds ∩ s.bounds)).1
  rw [Mask.size_eq] at size
  change _ = max scratch.bytes.size (need d s) at size
  change (release lim _).bytes.size = _
  unfold release
  rw [size]
  split
  · exact size
  · rfl

/-- Reference sequence: each draw allocates its own mask. -/
def drawAllRef (cfg : Config) (ds : List Draw) (s : Surface) : Surface :=
  ds.foldl (fun t d => drawRef cfg d t) s

/-- Thread one scratch through a sequence of draws. -/
def drawAll (lim : Limits) (cfg : Config) (scratch : Scratch) (ds : List Draw) (s : Surface) :
    Surface × Scratch :=
  match ds with
  | [] => (s,scratch)
  | d :: ds =>
    let (s,scratch) := draw lim cfg scratch d s
    drawAll lim cfg scratch ds s

/-- Any sequence sharing one scratch equals the sequence of reference draws. -/
theorem drawAll_eq (lim : Limits) (cfg : Config) (scratch : Scratch) (ds : List Draw)
    (s : Surface) : (drawAll lim cfg scratch ds s).1 = drawAllRef cfg ds s := by
  induction ds generalizing scratch s with
  | nil => rfl
  | cons d ds ih =>
    rw [drawAll]
    refine (ih _ _).trans ?_
    exact congrArg (drawAllRef cfg ds) (draw_eq lim cfg scratch d s)

/-- A sequence returns at most the retained limit, provided that it draws
something or started within the limit. -/
theorem drawAll_le (lim : Limits) (cfg : Config) (scratch : Scratch) (ds : List Draw)
    (s : Surface) (h : ds ≠ [] ∨ scratch.bytes.size ≤ retained lim) :
    (drawAll lim cfg scratch ds s).2.bytes.size ≤ retained lim := by
  induction ds generalizing scratch s with
  | nil => exact h.resolve_left (· rfl)
  | cons d ds ih =>
    rw [drawAll]
    exact ih _ _ (.inr (release_le ..))

/-- On premultiplied pixels the reference draw is the display list's own
drawing function applied to every pixel of the clip. -/
theorem drawRef_denote (d : Draw) (s : Surface) (hs : s.Premul) :
    drawRef {} d s = s.mapRegion d.clip fun p c =>
      DisplayList.draw {} p 255 c (DisplayList.samplePaint Aff.id p d.paint) d.edges d.rule := by
  apply Surface.ext_chanAt (by simp [drawRef,paintMask]) (by simp [drawRef,paintMask])
  intro x y k hk
  rw [drawRef,paintMask,Surface.chanAt_mapRegion _ _ _ _ _ hk,
    Surface.chanAt_mapRegion _ _ _ _ _ hk]
  simp only [GRegion.contains_inter,GRegion.contains_ofRect]
  by_cases h : d.clip.contains ⟨x,y⟩ ∧ s.InB x y
  · have hw : (d.clip.bounds ∩ s.bounds).contains ⟨x,y⟩ :=
      (GRect.contains_inter _ _ _).mpr ⟨GRegion.contains_bounds _ _ h.1,h.2⟩
    have hp : (DisplayList.pixelBox (x,y)).contains ⟨x,y⟩ := by
      simp [DisplayList.pixelBox,GRect.contains]; omega
    have cov : Rgba.premulChan (DisplayList.coverage {} d.edges d.rule (x,y)) 255 =
        (Raster.fill d.edges d.rule (d.clip.bounds ∩ s.bounds) {}).get x y := by
      simp only [DisplayList.coverage,Raster.fill_eq_spec,Coverage.spec,hw,hp,↓reduceIte,
        Rgba.premulChan_opaque]
    rw [Buf.ite_pos h]
    simp only [DisplayList.draw,cov]
    split
    · rfl
    · rename_i out
      rw [Mask.get_of_not_contains (fun hm => out ⟨⟨h.1,hm⟩,h.2⟩),Rgba.modulate_zero,
        over₈_transparent _ _ rfl,Surface.get_chan_of_premul hs _ _ hk]
  · rw [Buf.ite_neg h,Buf.ite_neg (fun g => h ⟨g.1.1,g.2⟩)]

/-- A filled path as a prepared draw. -/
def ofFill (clip : IRegion) (f : Path × FillRule × Paint) : Draw :=
  ⟨clip,f.2.2,DisplayList.edges {} Aff.id f.1,f.2.1⟩

/-- Reference draws of filled paths are the reference renderer's output. -/
theorem drawAllRef_render (clip : IRegion) (fs : List (Path × FillRule × Paint)) (s : Surface)
    (hs : s.Premul) :
    drawAllRef {} (fs.map (ofFill clip)) s =
      render (.container (fs.map fun f => .fill f.1 f.2.1 f.2.2)) clip s := by
  induction fs generalizing s with
  | nil =>
    apply Surface.ext_get (by simp) (by simp) hs
      (render_premul _ _ hs)
    intro x y
    rw [render_eq_denote _ _ _ (x,y)]
    simp
  | cons f fs ih =>
    have one : drawRef {} (ofFill clip f) s = render (.fill f.1 f.2.1 f.2.2) clip s := by
      rw [drawRef_denote _ _ hs]
      rfl
    rw [List.map_cons,List.map_cons]
    change drawAllRef {} (fs.map (ofFill clip)) (drawRef {} (ofFill clip f) s) = _
    rw [one,ih _ (render_premul _ _ hs)]
    apply Surface.ext_get (by simp) (by simp) (render_premul _ _ (render_premul _ _ hs))
      (render_premul _ _ hs)
    intro x y
    rw [render_eq_denote _ _ _ (x,y),render_eq_denote _ _ _ (x,y),
      render_eq_denote _ _ _ (x,y),DisplayList.denote_cons]
    simp only [render_inB]
    split <;> rfl

end LeanGtk.RasterScratch
