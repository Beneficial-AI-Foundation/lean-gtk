import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Fast.Bilinear

/-! # Prepared image draws (Plan.md §4.3 R-2, R-8, §8.4 P-1)

Invert one diagonal image transform per draw. Solve the source bounds
inequalities on each device axis before entering the pixel loop. The
upper bound is exclusive for both forward and reflected images. A device
rectangle clip intersects the prepared bounds, as in the S4 page scene.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.GridDraw
open DisplayList FastNearest

/-- Half-open device interval whose source floor is in [0,n) for a
nonconstant axis. Integer shifts before division implement strict ties. -/
def interval (a : Axis) (n : Nat) : Int × Int :=
  let top := (n : Int) * a.divisor
  if 0 < a.step then
    ((-a.start-1) / a.step + 1, (top-a.start-1) / a.step + 1)
  else
    ((a.start-top) / (-a.step) + 1, a.start / (-a.step) + 1)

/-- Interval membership tests the exact centre before any subpixel rounding. -/
theorem interval_iff (a : Axis) (n : Nat) (x : Int) (hz : a.step ≠ 0) :
    ((interval a n).1 ≤ x ∧ x < (interval a n).2) ↔
      (0 ≤ a.index x ∧ a.index x < n) := by
  have stride : a.numerator x = x * a.step + a.start := by
    unfold Axis.numerator
    split <;> simp_all [Int.mul_comm]
  rw [Axis.index, Int.le_ediv_iff_mul_le a.positive, Int.ediv_lt_iff_lt_mul a.positive,
    stride, Int.zero_mul]
  unfold interval
  dsimp only
  split
  · rename_i pos
    have lo := Int.ediv_lt_iff_lt_mul (a := -a.start-1) (b := x) pos
    have hi := Int.le_ediv_iff_mul_le (a := x) (b := (n : Int)*a.divisor-a.start-1) pos
    omega
  · have pos : 0 < -a.step := by omega
    have lo := Int.ediv_lt_iff_lt_mul (a := a.start-(n : Int)*a.divisor) (b := x) pos
    have hi := Int.le_ediv_iff_mul_le (a := x) (b := a.start) pos
    rw [Int.mul_neg] at lo hi
    omega

/-- Exact device bounds for a prepared image with nonzero axis strides. -/
def box (g : Grid) (img : Image) : IRect :=
  let x := interval g.x img.w
  let y := interval g.y img.h
  ⟨x.1,y.1,x.2,y.2⟩

/-- The device box and the image bounds select exactly the same samples. -/
theorem box_iff (g : Grid) (img : Image) (p : Px) (hx : g.x.step ≠ 0) (hy : g.y.step ≠ 0) :
    (box g img).contains ⟨p.1,p.2⟩ ↔
      img.bounds.contains ⟨g.x.index p.1, g.y.index p.2⟩ := by
  simp only [box, GRect.contains, Surface.bounds, ← and_assoc]
  have := interval_iff g.x img.w p.1 hx
  have := interval_iff g.y img.h p.2 hy
  omega

/-- A compiled colour operation and the pixels on which to run it.
Retain this record for the whole draw. A missing box means no culling. -/
structure Draw where
  bounds : Option IRect
  op : Px → Rgba → Rgba

/-- Apply device clipping before sampling or compositing. -/
def Draw.run (draw : Draw) (p : Px) (dst : Rgba) : Rgba :=
  if Bounds.contains draw.bounds p then draw.op p dst else dst

private def imageDraw (m : Aff) (img : Image) (f : ImageFilter) : Draw :=
  match prepare? m with
  | some g =>
    let bounds := if g.x.step ≠ 0 ∧ g.y.step ≠ 0 then some (box g img) else none
    ⟨bounds, fun p dst => over₈ (FastBilinear.sampleGrid g p img f) dst⟩
  | none => ⟨none, ⟦transform m (.image img f)⟧⟩

private theorem imageDraw_eq (m : Aff) (img : Image) (f : ImageFilter) (p : Px) (dst : Rgba) :
    (imageDraw m img f).run p dst = ⟦transform m (.image img f)⟧ p dst := by
  cases found : prepare? m with
  | none => simp [imageDraw, found, Draw.run, Bounds.contains]
  | some g =>
    have det : m.det ≠ 0 := by
      unfold prepare? at found
      split at found
      · exact (by assumption : m.b = 0 ∧ m.c = 0 ∧ m.det ≠ 0).2.2
      · contradiction
    simp only [imageDraw, found, Draw.run, FastBilinear.sampleGrid_eq found,
      denote, eval, det, ite_false, Aff.mul_id, Rgba.modulate_full]
    split
    · rename_i h
      simp only [Bounds.contains, box_iff g img p h.1 h.2, (indices_eq found p).1,
        (indices_eq found p).2]
      split
      · rfl
      · rename_i outside
        simp only [sampleImage, outside, ite_false]
        exact (over₈_transparent _ _ rfl).symm
    · simp [Bounds.contains]

/-- Intersect a device-space rectangle once, without wrapping the colour operation. -/
def Draw.clip (draw : Draw) (r : IRect) : Draw :=
  ⟨some (r ∩ draw.bounds.getD r), draw.op⟩

/-- Fusing a device clip has the same effect as clipping every evaluation. -/
theorem Draw.clip_run (draw : Draw) (r : IRect) (p : Px) (dst : Rgba) :
    (draw.clip r).run p dst =
      if r.contains ⟨p.1,p.2⟩ then draw.run p dst else dst := by
  obtain ⟨b,op⟩ := draw
  cases b <;> by_cases inside : r.contains ⟨p.1,p.2⟩ <;>
    simp [Draw.clip, Draw.run, Bounds.contains, GRect.contains_inter, inside]

/-- Prepare an image transform with or without a rectangular clip.
All other commands retain their original colour function. -/
def compile (d : DisplayList) : Draw :=
  match d with
  | .transform m (.image img f) => imageDraw m img f
  | .clip (.rect r) (.transform m (.image img f)) => (imageDraw m img f).clip r
  | _ => ⟨none, ⟦d⟧⟩

/-- Preparation and culling preserve the denotation at every pixel and background. -/
theorem compile_eq (d : DisplayList) : (compile d).run = ⟦d⟧ := by
  funext p dst
  unfold compile
  split
  · exact imageDraw_eq ..
  · rw [Draw.clip_run, denote_clip_rect, imageDraw_eq]
  · simp [Draw.run, Bounds.contains]

/-- Certified operation for a render program. Keep construction separate
from application so the compiler builds the grid once per command. -/
@[noinline] def prepare (d : DisplayList) : {op : Px → Rgba → Rgba // op = ⟦d⟧} :=
  ⟨(compile d).run, compile_eq d⟩

end LeanGtk.GridDraw
