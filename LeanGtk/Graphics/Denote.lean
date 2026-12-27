import LeanGtk.Graphics.DisplayList
import LeanGtk.Graphics.Composite
import LeanGtk.Graphics.FillLemmas

/-!
# Per-pixel display-list semantics (Plan.md §4.0, §4.3 R-0, R-6 (d), R-7)

Vector paths and stroke pens are transformed *before* sampling. Paint, image pixels and
local raster masks are sampled by mapping the device pixel centre back into local space.
A singular transform produces no ink. A clip attenuates each draw in its scope. A group
resets the clip inside its transparent layer and clips the resulting source just once.
-/

namespace LeanGtk

/-- Device pixel coordinates, with the origin at the top left. -/
abbrev Px := Int × Int

namespace Rgba

private theorem scaled_le {c a : UInt8} (h : c.toNat ≤ a.toNat) (k : UInt8) :
    (premulChan c k).toNat ≤ (premulChan a k).toNat := by
  rw [premulChan_toNat, premulChan_toNat]
  exact div255_mono (Nat.mul_le_mul_right _ h)

/-- Apply coverage to all four premultiplied channels, with a single rounding per channel. -/
def modulate (c : Rgba) (k : UInt8) : Rgba :=
  ⟨premulChan c.r k, premulChan c.g k, premulChan c.b k, premulChan c.a k,
    scaled_le c.r_le k, scaled_le c.g_le k, scaled_le c.b_le k⟩

/-- Full coverage preserves the source exactly. -/
@[simp] theorem modulate_full (c : Rgba) : c.modulate 255 = c :=
  Rgba.ext (premulChan_opaque _) (premulChan_opaque _) (premulChan_opaque _) (premulChan_opaque _)

/-- Zero coverage produces a clear source. -/
@[simp] theorem modulate_zero (c : Rgba) : c.modulate 0 = transparent := by
  apply Rgba.ext <;> simp [modulate, premulChan, transparent, div255]

end Rgba

namespace DisplayList

open Raster

/-- The one-pixel window for sampling the scanline filler without allocating a frame. -/
def pixelBox (p : Px) : IRect := ⟨p.1, p.2, p.1 + 1, p.2 + 1⟩

/-- Reference coverage for a prepared path. -/
def coverage (cfg : Config) (es : Array Edge) (rule : FillRule) (p : Px) : UInt8 :=
  Coverage.spec es rule (pixelBox p) cfg p.1 p.2

/-- Use a one-pixel clipping rectangle to bound scanline storage. -/
def coverageFill (cfg : Config) (es : Array Edge) (rule : FillRule) (p : Px) : UInt8 :=
  (Raster.fill es rule (pixelBox p) cfg).get p.1 p.2

/-- A one-pixel scanline fill computes the reference coverage. -/
@[csimp] theorem coverage_eq_fill :
    coverage = coverageFill := by
  funext cfg es rule p
  exact (fill_eq_spec es rule (pixelBox p) cfg p.1 p.2).symm

/-- One fixed flattening domain for the whole path, independent of the pixel or repaint clip.
Device points are already clamped to `±coordLimit` subpixels. -/
def edges (cfg : Config) (t : Aff) (path : Path) : Array Edge :=
  let r : Int := cfg.coordLimit / 256 + 1
  flattenPath cfg ⟨-r, -r, r, r⟩ t path

/-- Build the two contours of an inward border for the even-odd fill rule. -/
def borderPath (r : Rect) (radius width : Len) : Path :=
  let outer := Path.ofRoundedRect r radius
  let inner := r.inset (.uniform width)
  if inner.IsEmpty then outer else outer.append (Path.ofRoundedRect inner (radius - width))

/-- Pull a device pixel centre back to the draw's local space. -/
def localPoint (t : Aff) (p : Px) : Pt :=
  t.inv.apply (Gradient.pixelCentre p.1 p.2)

/-- Sample the local paint, including its own gradient transformation. -/
def samplePaint (t : Aff) (p : Px) : Paint → Rgba
  | .solid c => c
  | .gradient g =>
    Gradient.ramp16 (Gradient.quantStops g.stops)
      (Gradient.param16 g.shape (g.toGrad.apply (localPoint t p)))

/-- Sample inside the half-open image rectangle. Bilinear taps clamp at its edges. -/
def sampleImage (t : Aff) (p : Px) (img : Image) (filter : ImageFilter) : Rgba :=
  let q := localPoint t p
  if img.bounds.contains ⟨q.x.floor, q.y.floor⟩ then
    match filter with
    | .nearest => img.get q.x.floor q.y.floor
    | .bilinear => Image.sampleBilinear img (toSub q.x) (toSub q.y)
  else Rgba.transparent

/-- Intersect an inherited clip byte with coverage in the local mask grid. -/
def clipByte (t : Aff) (p : Px) (k : UInt8) (c : Clip) : UInt8 :=
  let q := localPoint t p
  Rgba.premulChan k (UInt8.ofNat (c.cov q.x.floor q.y.floor))

/-- Blend a filled outline under an inherited clip. Combine shape and clip before rounding
the paint channels. -/
def draw (cfg : Config) (p : Px) (k : UInt8) (dst src : Rgba)
    (es : Array Edge) (rule : FillRule) : Rgba :=
  over₈ (src.modulate (Rgba.premulChan (coverage cfg es rule p) k)) dst

mutual

/-- Interpret one command under the accumulated local-to-device transform and clip byte. -/
def eval (cfg : Config) (t : Aff) (p : Px) (k : UInt8) (dst : Rgba) (d : DisplayList) : Rgba :=
  match d with
  | .fill path rule paint =>
    draw cfg p k dst (samplePaint t p paint) (edges cfg t path) rule
  | .stroke path style paint =>
    draw cfg p k dst (samplePaint t p paint) (Stroke.strokePath cfg t style path) .nonzero
  | .roundedRect r radius paint =>
    if r.IsEmpty then dst else
      draw cfg p k dst (samplePaint t p paint) (edges cfg t (Path.ofRoundedRect r radius)) .nonzero
  | .border r radius width paint =>
    if r.IsEmpty ∨ width ≤ 0 then dst else
      draw cfg p k dst (samplePaint t p paint) (edges cfg t (borderPath r radius width)) .evenOdd
  | .shadow m s =>
    let q := localPoint t p
    let cov := (Blur.blurR s.radius m).get (q.x.floor - s.dx) (q.y.floor - s.dy)
    over₈ (s.color.modulate (Rgba.premulChan cov k)) dst
  | .image img f => over₈ ((sampleImage t p img f).modulate k) dst
  | .glyphRun gs paint =>
    let src := samplePaint t p paint
    gs.foldl (fun bg g =>
      draw cfg p k bg src (edges cfg (g.placement * t) g.outline) .nonzero) dst
  | .clip c child =>
    let a := clipByte t p k c
    if a = 0 then dst else eval cfg t p a dst child
  | .transform m child =>
    if m.det = 0 then dst else eval cfg (m * t) p k dst child
  | .opacityGroup alpha child =>
    let layer := eval cfg t p 255 Rgba.transparent child
    over₈ ((layer.modulate alpha).modulate k) dst
  | .container cs => evalChildren cfg t p k dst cs
termination_by structural d

/-- Tail-recursive back-to-front composition of siblings. -/
def evalChildren (cfg : Config) (t : Aff) (p : Px) (k : UInt8) (dst : Rgba)
    (cs : List DisplayList) : Rgba :=
  match cs with
  | [] => dst
  | d :: rest => evalChildren cfg t p k (eval cfg t p k dst d) rest
termination_by structural cs
end

/-- A display list denotes a function from the underlying colour to the result at pixel
`p`, with no enclosing transform or clip. -/
def denote (d : DisplayList) (p : Px) (dst : Rgba) : Rgba :=
  eval {} Aff.id p 255 dst d

end DisplayList

-- Local: a file of the library that uses it repeats this line; Graphics/Notation.lean has it for programs.
local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace DisplayList

/-- The empty list leaves every pixel unchanged. -/
@[simp] theorem denote_empty (p : Px) (dst : Rgba) : ⟦container []⟧ p dst = dst := by
  simp [denote, eval, evalChildren]

/-- Painting a head node before the remaining siblings composes their colour functions. -/
theorem denote_cons (d : DisplayList) (ds : List DisplayList) (p : Px) (dst : Rgba) :
    ⟦container (d :: ds)⟧ p dst = ⟦container ds⟧ p (⟦d⟧ p dst) := by
  simp [denote, eval, evalChildren]

/-- Concatenation is composition, with the right-hand list painting last. -/
theorem denote_append (xs ys : List DisplayList) (p : Px) (dst : Rgba) :
    ⟦container (xs ++ ys)⟧ p dst = ⟦container ys⟧ p (⟦container xs⟧ p dst) := by
  induction xs generalizing dst with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, denote_cons, denote_cons x xs, ih]

/-- At the root, local clip coverage is sampled in the device grid. -/
theorem denote_clip (c : Clip) (d : DisplayList) (p : Px) (dst : Rgba) :
    ⟦clip c d⟧ p dst =
      let k := UInt8.ofNat (c.cov p.1 p.2)
      if k = 0 then dst else eval {} Aff.id p k dst d := by
  have hx : (Gradient.pixelCentre p.1 p.2).x.floor = p.1 := roundHalf_intCast _
  have hy : (Gradient.pixelCentre p.1 p.2).y.floor = p.2 := roundHalf_intCast _
  have hi : Aff.id.inv = Aff.id := by
    rw [← Aff.mul_id Aff.id.inv, Aff.inv_mul]
    change (Aff.translate 0 0).det ≠ 0
    rw [Aff.det_translate]
    decide
  have h : ∀ k : UInt8, Rgba.premulChan 255 k = k := by
    intro k
    rw [UInt8.toNat_inj.symm, Rgba.premulChan_toNat, Nat.mul_comm]
    exact div255_mul255 _
  simp only [denote, eval, clipByte, localPoint, hi, Aff.apply_id, hx, hy, h]

/-- A device-aligned rectangular clip is exactly a test for pixel membership. -/
theorem denote_clip_rect (r : IRect) (d : DisplayList) (p : Px) (dst : Rgba) :
    ⟦clip (.rect r) d⟧ p dst = if r.contains ⟨p.1, p.2⟩ then ⟦d⟧ p dst else dst := by
  rw [denote_clip, Clip.cov]
  split <;> rfl

/-- R-6 (d). Evaluate the subtree on a clear layer, then apply opacity once. -/
theorem denote_opacityGroup (a : UInt8) (d : DisplayList) (p : Px) (dst : Rgba) :
    ⟦opacityGroup a d⟧ p dst = over₈ ((⟦d⟧ p Rgba.transparent).modulate a) dst := by
  simp [denote, eval]

end DisplayList
end LeanGtk
