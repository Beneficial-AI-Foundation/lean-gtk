import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.SolidRow

/-! # Retained opacity layers (Plan.md §4.3 R-6, R-7, §8.4 P-1, P-3)

Cache the clipped group on transparent black before opacity. For a
stationary subtree use the damage certificate. Moving solid rectangles
compare actual flattened edges after translation, including rounding
and coordinate limits. Cache slots follow paint order and are hints only.

A layer inside a clip of one rectangle is blended by the row loop of `SolidRow`, without a
closure call per pixel. Other clips blend through closures.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Layers
open DisplayList Raster

private def same (a b : DisplayList) : Bool :=
  match damage a b with
  | .region g => g.rects.isEmpty
  | .full => false

private theorem same_eq {a b : DisplayList} (ok : same a b) (p : Px) (c : Rgba) :
    ⟦a⟧ p c = ⟦b⟧ p c := by
  apply damage_sound
  unfold same at ok
  cases h : damage a b with
  | full => simp [h] at ok
  | region g =>
    simp [h] at ok
    simp [Damage.contains,GRegion.contains,ok]

private def boundary (r : Rect) (radius : Len) :=
  edges {} Aff.id (Path.ofRoundedRect r radius)

private def moved (a b : DisplayList) (dx dy : Int) : Bool :=
  match a,b with
  | .container [.roundedRect r i (.solid c)], .container [.roundedRect s j (.solid d)] =>
    decide (c = d ∧ ¬ r.IsEmpty ∧ ¬ s.IsEmpty ∧
      Coverage.translateEdges (boundary r i) dx dy = boundary s j)
  | _,_ => false

private theorem coverage_move (es : Array Edge) (dx dy x y : Int) :
    coverage {} (Coverage.translateEdges es dx dy) .nonzero (x+dx,y+dy) =
      coverage {} es .nonzero (x,y) := by
  simp [coverage,Coverage.spec,pixelBox,GRect.contains,Coverage.area_translate]
  rw [Buf.ite_pos (by omega),Buf.ite_pos (by omega)]

private theorem moved_eq {a b : DisplayList} {dx dy : Int} (ok : moved a b dx dy)
    (x y : Int) (c : Rgba) : ⟦a⟧ (x,y) c = ⟦b⟧ (x+dx,y+dy) c := by
  unfold moved at ok
  split at ok
  · rename_i r i color s j paint
    obtain ⟨rfl,hr,hs,eq⟩ := of_decide_eq_true ok
    have cov := coverage_move (boundary r i) dx dy x y
    rw [eq] at cov
    unfold boundary at cov
    simp only [denote_cons,denote_empty]
    simp only [denote,eval,hr,hs,ite_false,draw,samplePaint,cov]
  · contradiction

/-- Packed pixels indexed relative to the original clipping rectangle. -/
structure Entry where
  box : IRect
  body : DisplayList
  image : Image
  width : image.w = box.width.toNat
  height : image.h = box.height.toNat
  correct : ∀ x y, box.contains ⟨x,y⟩ →
    image.get (x-box.x0) (y-box.y0) = ⟦body⟧ (x,y) .transparent

-- Compile S6's coverage mask once on a cold draw. Other subtree shapes
-- still have the full display-list interpreter for their first capture.
private def coverageOf (box : IRect) (body : DisplayList) : Option (Mask × Rgba) :=
  match body with
  | .container [.roundedRect r radius (.solid c)] =>
    if r.IsEmpty then none else some (Raster.fill (boundary r radius) .nonzero box, c)
  | _ => none

-- One sample. The mask is an argument, so the compiler cannot move its
-- construction under the binder of the pixel.
private def sampleAt (body : DisplayList) (mask : Option (Mask × Rgba)) (p : Px) : Rgba :=
  match mask with
  | some (m,c) => over₈ (c.modulate (m.get p.1 p.2)) .transparent
  | none => ⟦body⟧ p .transparent

private def source (box : IRect) (body : DisplayList) (p : Px) : Rgba :=
  sampleAt body (coverageOf box body) p

private theorem source_eq (box : IRect) (body : DisplayList) (x y : Int)
    (inside : box.contains ⟨x,y⟩) : source box body (x,y) = ⟦body⟧ (x,y) .transparent := by
  unfold source sampleAt coverageOf
  split
  · rename_i m c h
    split at h
    · split at h
      · contradiction
      · rename_i hr
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have px : (pixelBox (x,y)).contains ⟨x,y⟩ := by simp [pixelBox,GRect.contains]; omega
        simp only [denote_cons,denote_empty]
        simp only [denote,eval,hr,ite_false,draw,samplePaint,boundary,
          Raster.fill_eq_spec,coverage,Coverage.spec,inside,px,ite_true,Rgba.premulChan_opaque]
    · contradiction
  · rfl

private def capture (r : IRect) (body : DisplayList) : Entry :=
  let mask := coverageOf r body
  let image := Image.ofFn r.width.toNat r.height.toNat fun i j =>
    sampleAt body mask (r.x0+i,r.y0+j)
  ⟨r,body,image,rfl,rfl,by
    intro x y inside
    simp only [GRect.contains] at inside
    rw [Image.get_ofFn,Buf.ite_pos (by unfold GRect.width GRect.height; omega)]
    rw [show r.x0 + ((x-r.x0).toNat : Int) = x by omega,
      show r.y0 + ((y-r.y0).toNat : Int) = y by omega]
    exact source_eq _ _ _ _ inside⟩

/-- A hit can change the placement and opacity without recomputing any
interior pixels. The clip must move by the same amount as the contents. -/
def accepts (e : Entry) (r : IRect) (body : DisplayList) : Bool :=
  if e.box = r then same e.body body else
    decide (e.box.width = r.width ∧ e.box.height = r.height) &&
      moved e.body body (r.x0-e.box.x0) (r.y0-e.box.y0)

/-- A successful validation proves the complete pre-opacity source. -/
theorem accepts_eq (e : Entry) (r : IRect) (body : DisplayList) (ok : accepts e r body)
    (x y : Int) (inside : r.contains ⟨x,y⟩) :
    e.image.get (x-r.x0) (y-r.y0) = ⟦body⟧ (x,y) .transparent := by
  unfold accepts at ok
  split at ok
  · rename_i eq
    subst r
    exact (e.correct x y inside).trans (same_eq ok _ _)
  simp only [Bool.and_eq_true] at ok
  have size := of_decide_eq_true ok.1
  simp only [GRect.width,GRect.height] at size
  simp only [GRect.contains] at inside
  let i := x - (r.x0-e.box.x0)
  let j := y - (r.y0-e.box.y0)
  have hit := e.correct i j (by simp only [i,j,GRect.contains]; omega)
  have m := moved_eq ok.2 i j Rgba.transparent
  rw [show i-e.box.x0 = x-r.x0 by unfold i; omega,
    show j-e.box.y0 = y-r.y0 by unfold j; omega] at hit
  simp only [i,j,Int.sub_add_cancel] at m
  exact hit.trans m

private theorem clear (c : Rgba) : over₈ c .transparent = c := by
  have zero : div255 0 = 0 := by decide
  ext <;> simp [over₈,overChan,Rgba.transparent,zero]

-- At alpha 255 tree paint elides the group. A single rounded rectangle
-- still represents one source-over, so it can share the same layer.
private theorem atFullOpacity (r : IRect) (s : Rect) (radius : Len) (c : Rgba) :
    let body := container [roundedRect s radius (.solid c)]
    ⟦clip (.rect r) body⟧ = ⟦clip (.rect r) (.opacityGroup 255 body)⟧ := by
  intro body
  funext p bg
  simp only [denote_clip_rect,denote_opacityGroup,Rgba.modulate_full,body,denote_cons,denote_empty]
  by_cases h : s.IsEmpty
  · simp only [denote,eval,h,ite_true,over₈_transparent Rgba.transparent _ rfl]
  · simp only [denote,eval,h,ite_false,draw,clear]

/-- An accepted draw. Hits share the old packed storage at the new origin. -/
structure Prepared (d : DisplayList) where
  entry : Entry
  alpha : UInt8
  reused : Bool
  correct : ⟦d⟧ = ⟦clip (.rect entry.box) (.opacityGroup alpha entry.body)⟧

private def resolve (r : IRect) (a : UInt8) (body : DisplayList) (old : Option Entry)
    {d : DisplayList} (eq : ⟦d⟧ = ⟦clip (.rect r) (.opacityGroup a body)⟧) : Prepared d :=
  match old with
  | some e =>
    if ok : accepts e r body then
      have size : e.box.width = r.width ∧ e.box.height = r.height := by
        unfold accepts at ok
        split at ok
        · rename_i h; simp [h]
        · simp only [Bool.and_eq_true] at ok
          exact of_decide_eq_true ok.1
      ⟨⟨r,body,e.image,by rw [e.width,size.1],by rw [e.height,size.2],accepts_eq e r body ok⟩,
        a,true,eq⟩
    else ⟨capture r body,a,false,eq⟩
  | none => ⟨capture r body,a,false,eq⟩

private def fits (lim : Limits) (budget : Nat) (r : IRect) : Bool :=
  decide (r.width.toNat ≤ lim.side ∧ r.height.toNat ≤ lim.side ∧
    4*r.width.toNat*r.height.toNat ≤ budget)

/-- Validate the shape and remaining byte budget before touching the cache.
Unsupported draws and oversized groups delegate to the normal renderer. -/
def prepare? (lim : Limits) (budget : Nat) (old : Option Entry) (d : DisplayList) :
    Option (Prepared d) :=
  match d with
  | .clip (.rect r) (.opacityGroup a body) =>
    if fits lim budget r then some (resolve r a body old rfl) else none
  | .clip (.rect r) (.container [.roundedRect s radius (.solid c)]) =>
    if fits lim budget r then
      some (resolve r 255 (.container [.roundedRect s radius (.solid c)]) old (atFullOpacity r s radius c))
    else none
  | _ => none

/-! ## Rows of a cached layer -/

/-- One layer pixel at byte `u` of `src`, scaled by the group opacity and blended in place.
`stop` bounds the offsets with four bytes left. -/
@[inline] private def tint (src : ByteArray) (stop : USize)
    (hs : stop.toNat + 3 ≤ src.size ∧ src.size < USize.size) (a : UInt8) (u : UInt64)
    (b : ByteArray) (o : USize) (h : SolidRow.Fits b o) : {t : ByteArray // t.size = b.size} :=
  if hi : u.toUSize < stop then
    let c := SolidRow.read src u.toUSize
      (by have : u.toUSize.toNat < stop.toNat := hi; omega)
    if a == 255 then SolidRow.put b o c h else SolidRow.put b o (SolidRow.scale c a) h
  else SolidRow.clear b o h

private theorem tint_eq (src : ByteArray) (stop : USize) (hs) (a : UInt8) (u : UInt64)
    (b : ByteArray) (o : USize) (h : SolidRow.Fits b o) (inside : u.toNat < stop.toNat) :
    (tint src stop hs a u b o h).val = Buf.wr4 b o.toNat
      (over₈ ((SolidRow.pixel src u.toNat).modulate a) (SolidRow.pixel b o.toNat)) := by
  have e : u.toUSize.toNat = u.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
  have lt : u.toUSize < stop := by
    change u.toUSize.toNat < stop.toNat
    rw [e]; exact inside
  unfold tint
  rw [dite_eq_left lt]
  dsimp only
  split
  · rename_i k; rw [SolidRow.put_eq,SolidRow.read_eq,e,eq_of_beq k,Rgba.modulate_full]
  · rw [SolidRow.put_eq,SolidRow.scale_eq,SolidRow.read_eq,e]

/-- The reference fold of one row. A separate function, so that a fast row builds none of
its closures. -/
@[noinline] private def slowRow (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8) (lo hi : Nat)
    (s : Surface) (y : Nat) : Surface :=
  Fold.range lo hi s fun t x => Surface.mapPixel (.ofRect q)
    (fun p d => over₈ ((img.get (p.1-x0) (p.2-y0)).modulate a) d) x y t

/-- Blend row `y`, columns `lo … hi`, of a layer whose image starts at `(x0, y0)`. The tests on
the rectangle, the image and the address range run once per row. -/
private def layerRow (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8) (lo hi : Nat)
    (s : Surface) (y : Nat) : Surface :=
  if ok : (lo ≤ hi ∧ hi ≤ s.w ∧ y < s.h ∧ s.bytes.size < USize.size) ∧
      (q.x0 ≤ lo ∧ hi ≤ q.x1 ∧ q.y0 ≤ y ∧ y < q.y1) ∧
      (x0 ≤ lo ∧ hi ≤ x0+img.w ∧ y0 ≤ y ∧ y < y0+img.h) ∧
      3 ≤ img.bytes.size ∧ img.bytes.size < USize.size then
    have fits : SolidRow.InRow s.w s.h y lo hi s.bytes :=
      ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,s.size_eq,ok.1.2.2.2⟩
    have room : (img.bytes.size-3).toUSize.toNat + 3 ≤ img.bytes.size ∧
        img.bytes.size < USize.size := by
      rw [Nat.toUSize,USize.toNat_ofNat',
        Nat.mod_eq_of_lt (show _ < USize.size by have := ok.2.2.2.2; omega)]
      exact ⟨by omega,ok.2.2.2.2⟩
    ⟨s.w,s.h,SolidRow.span (tint img.bytes (img.bytes.size-3).toUSize room a)
        (UInt64.ofNat (Surface.off img.w (lo-x0).toNat (y-y0).toNat)) 4
        s.w s.h y lo hi s.bytes fits,(SolidRow.size_span ..).trans s.size_eq⟩
  else slowRow q x0 y0 img a lo hi s y

private theorem layerRow_eq (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8) (lo hi : Nat)
    (s : Surface) (y : Nat) :
    layerRow q x0 y0 img a lo hi s y = Fold.range lo hi s fun t x => Surface.mapPixel (.ofRect q)
      (fun p d => over₈ ((img.get (p.1-x0) (p.2-y0)).modulate a) d) x y t := by
  unfold layerRow
  split
  · rename_i ok
    obtain ⟨⟨le,hw,hh,cap⟩,⟨qx0,qx1,qy0,qy1⟩,⟨mx0,mx1,my0,my1⟩,_,icap⟩ := ok
    refine (SolidRow.span_eq ⟨le,hw,hh,s.size_eq,cap⟩
      (fun x => (img.get (x-x0) (y-y0)).modulate a)
      (fun x => UInt64.ofNat (Surface.off img.w (x-x0).toNat (y-y0).toNat)) ?_ ?_).trans ?_
    rotate_left 2
    · apply SolidRow.range_congr
      intro t x lx xh
      have inside : q.contains ⟨x,y⟩ := by simp only [GRect.contains]; omega
      rw [SolidRow.mapPixel_inside t inside]
    · intro j lj
      have e : Surface.off img.w ((j+1 : Nat)-x0).toNat (y-y0).toNat =
          Surface.off img.w (j-x0).toNat (y-y0).toNat + 4 := by unfold Surface.off; omega
      simp only [e,UInt64.ofNat_add]
      rfl
    · intro j lj jh b o hf
      have inside : img.InB (j-x0) (y-y0) := by unfold Surface.InB; omega
      have bound := Surface.off_add_le (w := img.w) (h := img.h) (x := (j-x0).toNat)
        (y := (y-y0).toNat) (n := 1) (by omega) (by omega)
      have size := img.size_eq
      have wide := USize.size_le
      have e : (UInt64.ofNat (Surface.off img.w (j-x0).toNat (y-y0).toNat)).toNat =
          Surface.off img.w (j-x0).toNat (y-y0).toNat :=
        UInt64.toNat_ofNat_of_lt' (show _ < 2^64 by omega)
      have es : (img.bytes.size-3).toUSize.toNat = img.bytes.size-3 := by
        rw [Nat.toUSize,USize.toNat_ofNat',Nat.mod_eq_of_lt (show _ < USize.size by omega)]
      rw [tint_eq _ _ _ _ _ _ _ _ (by rw [e,es]; omega),e,SolidRow.pixel_eq img _ _ inside]
  · rfl

/-- Blend a layer image with its corner at `(x0, y0)` and one opacity into the rectangle `q`,
in place when `s` is unshared. -/
def layerRows (s : Surface) (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8) : Surface :=
  let b := (GRegion.ofRect q).bounds
  Fold.range (Surface.clipLo b.y0 s.h) (Surface.clipHi b.y0 b.y1 s.h) s
    (layerRow q x0 y0 img a (Surface.clipLo b.x0 s.w) (Surface.clipHi b.x0 b.x1 s.w))

/-- P-1, R-6. The layer rows are the reference, for every surface, rectangle, corner, image and
opacity, also when image or destination bytes are not premultiplied. -/
theorem layerRows_eq (s : Surface) (q : IRect) (x0 y0 : Int) (img : Image) (a : UInt8) :
    layerRows s q x0 y0 img a = s.mapRegion (.ofRect q) fun p d =>
      over₈ ((img.get (p.1-x0) (p.2-y0)).modulate a) d := by
  unfold layerRows Surface.mapRegion
  dsimp only
  congr 1
  funext t y
  exact layerRow_eq ..

/-- Reference composite: modulate exactly once after reading the cached transparent layer. -/
def Prepared.compositeRef {d : DisplayList} (p : Prepared d) (region : IRegion) (dst : Surface) :
    Surface :=
  let r := p.entry.box
  Blend.rows dst (region ∩ .ofRect r) fun xy =>
    (p.entry.image.get (xy.1-r.x0) (xy.2-r.y0)).modulate p.alpha

/-- The composite, by rows when the clipped layer is one rectangle. -/
def Prepared.composite {d : DisplayList} (p : Prepared d) (region : IRegion) (dst : Surface) :
    Surface :=
  let r := p.entry.box
  match region ∩ .ofRect r with
  | ⟨[q]⟩ => layerRows dst q r.x0 r.y0 p.entry.image p.alpha
  | _ => p.compositeRef region dst

/-- The rows equal the reference composite for every destination, also one that is not
premultiplied. -/
theorem Prepared.composite_ref {d : DisplayList} (p : Prepared d) (region : IRegion)
    (dst : Surface) : p.composite region dst = p.compositeRef region dst := by
  unfold composite
  dsimp only
  split
  · rename_i q only
    unfold compositeRef
    dsimp only
    rw [only,layerRows_eq,Blend.rows_eq]
    rfl
  · rfl

/-- Premultiplied destinations need no normalization outside the layer. -/
theorem Prepared.composite_eq {d : DisplayList} (p : Prepared d) (region : IRegion)
    (dst : Surface) (hp : dst.Premul) : p.composite region dst = render d region dst := by
  rw [composite_ref,compositeRef,Blend.rows_eq,Blend.rowsRef]
  apply Surface.ext_get (by simp) (by simp)
    (Surface.mapRegion_premul hp _ _) (render_premul _ _ hp)
  intro x y
  rw [Surface.get_mapRegion,render_eq_denote _ _ _ (x,y),p.correct,denote_clip_rect,denote_opacityGroup]
  by_cases h : p.entry.box.contains ⟨x,y⟩
  · simp only [GRegion.contains_inter,GRegion.contains_ofRect,h,and_true,ite_true,
      p.entry.correct x y h]
  · simp only [GRegion.contains_inter,GRegion.contains_ofRect,h,and_false,false_and,ite_false,ite_self]

/-- One packed slot per command in the last successful batch. -/
abbrev Cache := List Entry

/-- The updated surface and replacement cache, including a count of hits. -/
structure Output where
  surface : Surface
  cache : Cache
  hits : Nat

/-- Total cached pixel bytes, including clipped edge pixels. -/
def bytes (entries : Cache) := (entries.map fun e => e.image.bytes.size).sum

private def run (lim : Limits) (region : IRegion) (remaining : Nat) (old rev : Cache)
    (hits : Nat) (s : Surface) (ds : List DisplayList) : Option Output :=
  match ds with
  | [] => some ⟨s,rev.reverse,hits⟩
  | d :: rest =>
    match prepare? lim remaining old.head? d with
    | none => none
    | some p =>
      let n := p.entry.image.bytes.size
      if n ≤ remaining then
        run lim region (remaining-n) old.tail (p.entry::rev) (hits + p.reused.toNat)
          (p.composite region s) rest
      else none

private theorem render_cons (d : DisplayList) (ds : List DisplayList)
    (r : IRegion) (s : Surface) (hp : s.Premul) :
    render (.container ds) r (render d r s) = render (.container (d::ds)) r s := by
  apply Surface.ext_get (by simp) (by simp)
    (render_premul _ _ (render_premul _ _ hp)) (render_premul _ _ hp)
  intro x y
  rw [render_eq_denote _ _ _ (x,y),render_eq_denote d _ _ (x,y),
    render_eq_denote (.container (d::ds)) _ _ (x,y),denote_cons]
  simp only [render_inB]
  split <;> rfl

private theorem run_eq (lim : Limits) (region : IRegion) (remaining : Nat) (old rev : Cache)
    (hits : Nat) (s : Surface) (ds : List DisplayList) (out : Output)
    (hp : s.Premul) (ok : run lim region remaining old rev hits s ds = some out) :
    out.surface = render (.container ds) region s ∧ bytes out.cache ≤ remaining + bytes rev ∧
      out.cache.length = rev.length + ds.length := by
  induction ds generalizing remaining old rev hits s with
  | nil =>
    simp only [run,Option.some.injEq] at ok
    subst out
    constructor
    · apply Surface.ext_get (by simp) (by simp) hp (render_premul _ _ hp)
      intro x y
      rw [render_eq_denote _ _ _ (x,y)]
      simp
    · simp [bytes]
  | cons d ds ih =>
    rw [run] at ok
    split at ok <;> try contradiction
    rename_i p _
    dsimp only at ok
    split at ok <;> try contradiction
    rw [Prepared.composite_eq p region s hp] at ok
    obtain ⟨eq,le,count⟩ := ih _ _ _ _ _ (render_premul _ _ hp) ok
    refine ⟨eq.trans (render_cons d ds region s hp),?_,?_⟩
    · simp only [bytes,List.map_cons,List.sum_cons] at le ⊢
      omega
    · simp only [List.length_cons] at count ⊢
      omega

/-- Compose a clipped list in order. A failed check returns no partial state.
A caller can pass an empty cache for the first frame, and keep the returned
cache for the next one. The budget counts retained pixel bytes. -/
def render? (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion) (s : Surface)
    (_ : s.Premul) (ds : List DisplayList) : Option Output :=
  if ds.length ≤ lim.nodes then run lim region budget old [] 0 s ds else none

/-- Each accepted batch reconstructs the reference, respects its memory budget and has few slots. -/
theorem render_eq (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion) (s : Surface)
    (hp : s.Premul) (ds : List DisplayList) (out : Output)
    (ok : render? lim budget old region s hp ds = some out) :
    out.surface = render (.container ds) region s ∧ bytes out.cache ≤ budget ∧
      out.cache.length ≤ lim.nodes := by
  unfold render? at ok
  split at ok <;> try contradiction
  rename_i few
  obtain ⟨eq,le,count⟩ := run_eq lim region budget old [] 0 s ds out hp ok
  exact ⟨eq,by simpa [bytes] using le,by simp only [List.length_nil] at count; omega⟩

/-- Entry point for a compiled tree with a rectangular root clip. Supply a
cleared premultiplied canvas and the outer damage region. A miss leaves
the original display list available for the ordinary renderer. -/
def paint? (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion)
    (s : Surface) (hp : s.Premul) (d : DisplayList) : Option Output :=
  match d with
  | .clip (.rect root) (.container ds) =>
    render? lim budget old (region ∩ .ofRect root) s hp ds
  | _ => none

/-- The moving root clip and the outer render region both constrain the result. -/
theorem paint_eq (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion)
    (s : Surface) (hp : s.Premul) (d : DisplayList) (out : Output)
    (ok : paint? lim budget old region s hp d = some out) :
    out.surface = render d region s ∧ bytes out.cache ≤ budget ∧ out.cache.length ≤ lim.nodes := by
  unfold paint? at ok
  split at ok
  · rename_i root ds
    obtain ⟨eq,le⟩ := render_eq _ _ _ _ _ _ _ _ ok
    refine ⟨eq.trans ?_,le⟩
    apply Surface.ext_get (by simp) (by simp) (render_premul _ _ hp) (render_premul _ _ hp)
    intro x y
    rw [render_eq_denote _ _ _ (x,y),render_eq_denote _ _ _ (x,y),denote_clip_rect]
    simp only [GRegion.contains_inter,GRegion.contains_ofRect]
    by_cases hit : root.contains ⟨x,y⟩ <;> simp [hit]
  · contradiction

end LeanGtk.Layers
