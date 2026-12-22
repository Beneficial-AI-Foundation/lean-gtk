import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.Fast.BlendRows

/-! # Retained opacity layers (Plan.md §4.3 R-6, R-7, §8.4 P-1, P-3)

Cache the clipped group on transparent black before opacity. For a
stationary subtree use the damage certificate. Moving solid rectangles
compare actual flattened edges after translation, including rounding
and coordinate limits. Cache slots follow paint order and are hints only.
-/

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
private def source (box : IRect) (body : DisplayList) : Px → Rgba :=
  match body with
  | .container [.roundedRect r radius (.solid c)] =>
    if r.IsEmpty then fun _ => .transparent else
    let m := Raster.fill (boundary r radius) .nonzero box
    fun p => over₈ (c.modulate (m.get p.1 p.2)) .transparent
  | d => fun p => ⟦d⟧ p .transparent

private theorem source_eq (box : IRect) (body : DisplayList) (x y : Int)
    (inside : box.contains ⟨x,y⟩) : source box body (x,y) = ⟦body⟧ (x,y) .transparent := by
  unfold source
  split
  · simp only [denote_cons,denote_empty]
    have px : (pixelBox (x,y)).contains ⟨x,y⟩ := by simp [pixelBox,GRect.contains]; omega
    split <;> rename_i h
    · simp only [denote,eval,h,ite_true]
    · simp only [denote,eval,h,ite_false,draw,samplePaint,boundary,Raster.fill_eq_spec,
        coverage,Coverage.spec,inside,px,ite_true,Rgba.premulChan_opaque]
  · rfl

private def capture (r : IRect) (body : DisplayList) : Entry :=
  let sample := source r body
  let image := Image.ofFn r.width.toNat r.height.toNat fun i j =>
    sample (r.x0+i,r.y0+j)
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

/-- Modulate exactly once after reading the cached transparent layer. -/
def Prepared.composite {d : DisplayList} (p : Prepared d) (region : IRegion) (dst : Surface) :
    Surface :=
  let r := p.entry.box
  Blend.rows dst (region ∩ .ofRect r) fun xy =>
    (p.entry.image.get (xy.1-r.x0) (xy.2-r.y0)).modulate p.alpha

/-- Premultiplied destinations need no normalization outside the layer. -/
theorem Prepared.composite_eq {d : DisplayList} (p : Prepared d) (region : IRegion)
    (dst : Surface) (hp : dst.Premul) : p.composite region dst = render d region dst := by
  rw [composite,Blend.rows_eq,Blend.rowsRef]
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
    out.surface = render (.container ds) region s ∧ bytes out.cache ≤ remaining + bytes rev := by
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
    obtain ⟨eq,le⟩ := ih _ _ _ _ _ (render_premul _ _ hp) ok
    refine ⟨eq.trans (render_cons d ds region s hp),?_⟩
    simp only [bytes,List.map_cons,List.sum_cons] at le ⊢
    omega

/-- Compose a clipped list in order. A failed check returns no partial state.
A caller can pass an empty cache for the first frame, and keep the returned
cache for the next one. The budget counts retained pixel bytes. -/
def render? (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion) (s : Surface)
    (_ : s.Premul) (ds : List DisplayList) : Option Output :=
  if ds.length ≤ lim.nodes then run lim region budget old [] 0 s ds else none

/-- Each accepted batch reconstructs the reference and respects its memory budget. -/
theorem render_eq (lim : Limits) (budget : Nat) (old : Cache) (region : IRegion) (s : Surface)
    (hp : s.Premul) (ds : List DisplayList) (out : Output)
    (ok : render? lim budget old region s hp ds = some out) :
    out.surface = render (.container ds) region s ∧ bytes out.cache ≤ budget := by
  unfold render? at ok
  split at ok <;> try contradiction
  simpa [bytes] using run_eq lim region budget old [] 0 s ds out hp ok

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
    out.surface = render d region s ∧ bytes out.cache ≤ budget := by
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
