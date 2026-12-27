import LeanGtk.Text.Paragraph
import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Render

/-! # Positioned glyph runs (Plan.md §4.3 R-9, §4.4 T-7)

Place each outline from its own face at the current pen, flipping font y to device y.
Advance by the already rounded and kerned amount from shaping. Ink bounds enclose the
actual flattened geometry, including overhangs outside the paragraph's layout box.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk

/-- A run of positioned outlines in device coordinates with a shared paint. -/
structure TextPaint where
  glyphs : Array OutlineGlyph
  paint : Paint

variable {lim : Limits}

/-- Map an upright TrueType outline to a top-down canvas. The baseline origin is
exact in 1/64 pixel units, and the scale is rational until rasterization. -/
def ShapedGlyph.placement (g : ShapedGlyph lim) (fontSize : Len) (pen : Point) : Aff :=
  let scale := fontSize.toRat / (g.face.unitsPerEm : Rat)
  match g.position with
  | none => ⟨scale, 0, 0, -scale, pen.x.toRat, pen.y.toRat⟩
  | some p =>
    let back : Len := ⟨GlyphPosition.scaled fontSize g.face.unitsPerEm p.back⟩
    ⟨scale, 0, 0, -scale, (pen.x - back).toRat + p.dx * scale, pen.y.toRat - p.dy * scale⟩

private def addGlyph (g : ShapedGlyph lim) (fontSize : Len) (pen : Point)
    (out : Array OutlineGlyph) : Result (Array OutlineGlyph) := do
  if !g.visible then return out
  let outline ← g.face.outline g.gid
  if outline.path.cmds.isEmpty then return out
  return out.push ⟨outline.path, g.placement fontSize pen⟩

private def placeGlyphs (fontSize y : Len) (gs : List (ShapedGlyph lim)) (x : Len)
    (out : Array OutlineGlyph) : Result (Len × Array OutlineGlyph) :=
  match gs with
  | [] => .ok (x,out)
  | g :: rest =>
    match addGlyph g fontSize ⟨x,y⟩ out with
    | .error e => .error e
    | .ok next => placeGlyphs fontSize y rest ⟨x.units + g.advance⟩ next

private theorem place_end (fontSize y : Len) (gs : List (ShapedGlyph lim)) (x : Len)
    (out : Array OutlineGlyph) {res : Len × Array OutlineGlyph}
    (ok : placeGlyphs fontSize y gs x out = .ok res) :
    res.1.units = x.units + ((gs.map ShapedGlyph.advance).sum : Nat) := by
  induction gs generalizing x out with
  | nil => simp [placeGlyphs] at ok; subst res; simp
  | cons g rest ih =>
    rw [placeGlyphs] at ok
    split at ok
    · contradiction
    · rw [ih _ _ ok]
      simp [Int.add_assoc]

/-- Append a shaped line at a paragraph origin. Return the final pen x even for
trailing whitespace and tabs that have no visible path. -/
def TextLine.placeGlyphs (line : TextLine lim) (fontSize : Len) (origin : Point)
    (out : Array OutlineGlyph := #[]) : Result (Len × Array OutlineGlyph) :=
  LeanGtk.placeGlyphs fontSize (origin.y + line.baseline) line.glyphs (origin.x + line.x) out

/-- A painted line consumes exactly the width assigned to it by measurement (T-7). -/
theorem TextLine.placeGlyphs_end (line : TextLine lim) (fontSize : Len) (origin : Point)
    (out : Array OutlineGlyph) {res : Len × Array OutlineGlyph}
    (ok : line.placeGlyphs fontSize origin out = .ok res) :
    res.1 = origin.x + line.x + line.width := by
  have h := place_end fontSize (origin.y + line.baseline) line.glyphs (origin.x + line.x) out ok
  rw [← line.advance_glyphs] at h
  exact Coord.key_inj _ _ h

/-- The ordinary retained command is the reference semantics for text. -/
def TextPaint.displayList (t : TextPaint) : DisplayList := .glyphRun t.glyphs t.paint

private def checkedRun (limits : Limits) (gs : Array OutlineGlyph) (paint : Paint) :
    Result TextPaint := do
  let t : TextPaint := ⟨gs,paint⟩
  t.displayList.validate limits
  return t

/-- Paint an unwrapped run with the first glyph's origin on the supplied baseline. -/
def ShapedRun.paint (r : ShapedRun lim) (paint : Paint) (baseline : Point) :
    Result TextPaint := do
  let (_, gs) ← placeGlyphs r.fontSize baseline.y r.glyphs baseline.x #[]
  checkedRun lim gs paint

/-- Place all paragraph lines in paint order relative to the top-left origin.
Outline and display-list validation errors propagate without dropping partial lines. -/
def Paragraph.paint (p : Paragraph lim) (paint : Paint) (origin : Point := ⟨0,0⟩) :
    Result TextPaint := do
  let gs ← p.lines.foldlM (init := #[]) fun out line => do
    return (← line.placeGlyphs p.run.fontSize origin out).2
  checkedRun lim gs paint

namespace TextPaint

open DisplayList

/-- A finite half-open device rectangle containing all possible ink. -/
def inkBounds (t : TextPaint) : IRect := t.displayList.bounds.getD .empty

/-- A glyph command always has finite bounds, including the empty run. -/
theorem bounds_eq (t : TextPaint) : t.displayList.bounds = some t.inkBounds := rfl

/-- Ink containment for every possible background, measured from the same glyph
placements that are used for painting (T-7, R-9). -/
theorem outside (t : TextPaint) (p : Px) (dst : Rgba)
    (h : ¬ t.inkBounds.contains ⟨p.1,p.2⟩) : ⟦t.displayList⟧ p dst = dst :=
  bounds_sound _ _ _ (by rw [t.bounds_eq]; exact h)

/-- Render by the ordinary display-list interpreter. Compiled code uses
`renderMasks` below, which preserves every byte of this reference result. -/
def render (t : TextPaint) (clip : IRegion) (s : Surface) : Surface :=
  LeanGtk.render t.displayList clip s

/-- Flatten and rasterize once within a device window. The filler allocates just
the intersection of the edge bounds and the window. -/
def glyphMask (g : OutlineGlyph) (window : IRect) : Mask :=
  Raster.fill (edges {} (g.placement * Aff.id) g.outline) .nonzero window {}

/-- Reusing the mask at any pixel in its window gives exactly the one-pixel coverage. -/
theorem glyphMask_eq (g : OutlineGlyph) (window : IRect) (p : Px)
    (h : window.contains ⟨p.1,p.2⟩) :
    (glyphMask g window).get p.1 p.2 =
      coverage {} (edges {} (g.placement * Aff.id) g.outline) .nonzero p := by
  have hp : (pixelBox p).contains ⟨p.1,p.2⟩ := by
    simp [pixelBox, GRect.contains]; omega
  simp only [glyphMask, Raster.fill_eq_spec, coverage, Raster.Coverage.spec,
    h, hp, ↓reduceIte]

private def blend (paint : Paint) (m : Mask) (p : Px) (dst : Rgba) : Rgba :=
  over₈ ((samplePaint Aff.id p paint).modulate (m.get p.1 p.2)) dst

private def stamp (paint : Paint) (clip : IRegion) (s : Surface) (g : OutlineGlyph) : Surface :=
  let m := glyphMask g (clip.bounds ∩ s.bounds)
  s.mapRegion (clip ∩ GRegion.ofRect m.bounds) (blend paint m)

/-- Apply masks in source order, with only one glyph mask live at a time.
The initial pass puts noncanonical destination bytes within the clip into the
same premultiplied form as the reference interpreter, even on an empty run. -/
def renderMasks (t : TextPaint) (clip : IRegion) (s : Surface) : Surface :=
  t.glyphs.foldl (stamp t.paint clip) (s.mapRegion clip fun _ c => c)

private def one (paint : Paint) (p : Px) (dst : Rgba) (g : OutlineGlyph) : Rgba :=
  draw {} p 255 dst (samplePaint Aff.id p paint)
    (edges {} (g.placement * Aff.id) g.outline) .nonzero

private theorem blend_eq (paint : Paint) (g : OutlineGlyph) (window : IRect) (p : Px)
    (dst : Rgba) (h : window.contains ⟨p.1,p.2⟩) :
    blend paint (glyphMask g window) p dst = one paint p dst g := by
  simp only [blend, glyphMask_eq _ _ _ h, one, draw, Rgba.premulChan_opaque]

private theorem stamp_eq (paint : Paint) (clip : IRegion) (s : Surface) (g : OutlineGlyph)
    (f : Px → Rgba → Rgba) :
    stamp paint clip (s.mapRegion clip f) g =
      s.mapRegion clip (fun p dst => one paint p (f p dst) g) := by
  apply Surface.ext_chanAt (by simp [stamp]) (by simp [stamp])
  intro x y k hk
  have hb : (s.mapRegion clip f).bounds = s.bounds := by simp [Surface.bounds]
  have hi : (s.mapRegion clip f).InB x y ↔ s.InB x y := by simp [Surface.InB]
  simp only [stamp, hb, Surface.chanAt_mapRegion _ _ _ _ _ hk, Surface.get_mapRegion,
    hi, GRegion.contains_inter, GRegion.contains_ofRect]
  by_cases h : clip.contains ⟨x,y⟩ ∧ s.InB x y
  · have hw : (clip.bounds ∩ s.bounds).contains ⟨x,y⟩ :=
      (GRect.contains_inter _ _ _).mpr ⟨GRegion.contains_bounds _ _ h.1, h.2⟩
    rw [← blend_eq paint g _ (x,y) _ hw]
    by_cases hm : (glyphMask g (clip.bounds ∩ s.bounds)).bounds.contains ⟨x,y⟩
    · simp only [h.1, h.2, hm, and_self, ↓reduceIte]
    · have hz := Mask.get_of_not_contains hm
      simp only [h.1, h.2, hm, and_self, and_false, false_and, ↓reduceIte,
        blend, hz, Rgba.modulate_zero]
      rw [over₈_transparent _ _ rfl]
  · rw [Buf.ite_neg (fun a => h ⟨a.1.1, a.2⟩), Buf.ite_neg h, Buf.ite_neg h]

private theorem stamps_eq (paint : Paint) (clip : IRegion) (s : Surface)
    (gs : List OutlineGlyph) (f : Px → Rgba → Rgba) :
    gs.foldl (stamp paint clip) (s.mapRegion clip f) =
    s.mapRegion clip (fun p dst => gs.foldl (one paint p) (f p dst)) := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons, stamp_eq, ih]; rfl

/-- One bounded mask per glyph gives the same surface bytes as the reference
display list for any clip and any background, even noncanonical input. -/
theorem renderMasks_eq (t : TextPaint) (clip : IRegion) (s : Surface) :
    t.renderMasks clip s = LeanGtk.render t.displayList clip s := by
  rw [renderMasks, ← Array.foldl_toList, stamps_eq, LeanGtk.render]
  congr 1
  funext p dst
  simp only [displayList, denote, eval, ← Array.foldl_toList]
  rfl

/-- Use the proved mask renderer in compiled text painting. -/
@[csimp] theorem render_eq_renderMasks : render = renderMasks := by
  funext t clip s
  exact (renderMasks_eq t clip s).symm

end TextPaint
end LeanGtk
