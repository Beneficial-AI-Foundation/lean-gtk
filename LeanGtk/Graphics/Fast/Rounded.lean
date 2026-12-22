import LeanGtk.Graphics.Denote

/-! # Analytic coverage of rounded rectangles (Plan.md §4.3 R-7, §8.4 P-1)

The reference rounds corners with flattened cubics. Use their exact
subpixel intersections instead of replacing them by ideal circle arcs.
A sample line with two crossings contributes the length of one interval
inside each pixel. Keep the original scanline fill for unsupported rows.
-/

namespace LeanGtk.FastRounded
open Raster Coverage FillProof

/-- Inside interval of one horizontal sample, in subpixel units. -/
structure Span where
  left : Int
  right : Int
  deriving DecidableEq, Inhabited

/-- Length of the overlap with one pixel, without enumerating its 256 cells. -/
def Span.width (s : Span) (x : Int) : Nat :=
  let p := x * subUnit
  (min s.right (p + 256) - max s.left p).toNat

/-- Classify the exact crossings. A single interval suffices for a convex
outline. A rejected winding or an empty line contributes no coverage. -/
def line? (es : Array Edge) (rule : FillRule) (ys : Int) : Option Span :=
  match (crossings es ys).toList with
  | [] => some ⟨0,0⟩
  | [(a,da),(b,_)] => some (if inside rule da then ⟨a,b⟩ else ⟨0,0⟩)
  | _ => none

private theorem pair (rule : FillRule) (a b da db u : Int) (le : a ≤ b) :
    cellIn rule [(a,da),(b,db)] u = true ↔ inside rule da = true ∧ a ≤ u ∧ u < b := by
  by_cases ha : a ≤ u
  · by_cases hb : b ≤ u
    · simp [cellIn,ha,Int.not_lt.mpr ha,Int.not_lt.mpr hb]
    · simp [cellIn,wnL,ha,hb,Int.not_le.mp hb]
  · have hb : ¬ b ≤ u := by omega
    simp [cellIn,wnL,ha,hb,inside_zero]

private theorem cells (es : Array Edge) (rule : FillRule) (ys : Int) (s : Span)
    (ok : line? es rule ys = some s) (u : Int) :
    insideAt rule es ys u = true ↔ s.left ≤ u ∧ u < s.right := by
  rw [← cellIn_crossings rule es es ys u (List.Perm.refl _)]
  have sorted := (crossings_spec es ys).2
  unfold line? at ok
  generalize (crossings es ys).toList = cs at *
  split at ok
  · cases ok
    simp [cellIn]
  · rename_i a da b db
    have le : a ≤ b := by simpa [Sorted] using sorted
    cases ok
    rw [pair _ _ _ _ _ _ le]
    split <;> simp_all <;> omega
  · contradiction

/-- The analytic overlap is exactly the reference subpixel cell count. -/
theorem width_eq (es : Array Edge) (rule : FillRule) (ys : Int) (s : Span)
    (ok : line? es rule ys = some s) (x : Int) :
    s.width x = lineLen es rule ys x := by
  have eq : lineLen es rule ys x =
      natSum (fun k => if s.left ≤ x*subUnit+k ∧ x*subUnit+k < s.right then 1 else 0) 256 := by
    apply natSum_congr
    intros
    simp only [cells es rule ys s ok]
  rw [eq]
  have sum := natSum_interval s.left s.right (x*subUnit) 256
  dsimp only [Span.width]
  omega

/-- A compiled row. The constructor keeps intersection work out of the pixel loop. -/
structure Row where
  analytic : Bool
  sample : Int → UInt8

private def lines (es : Array Edge) (rule : FillRule) (cfg : Config) (y : Int) :
    Array (Option Span) :=
  Array.ofFn fun j : Fin cfg.samples => line? es rule (sampleY cfg.samples y j)

private def atLine (ls : Array (Option Span)) (j : Nat) : Option Span :=
  ls[j]?.join

private theorem atLine_eq (es : Array Edge) (rule : FillRule) (cfg : Config)
    (y : Int) (j : Nat) (h : j < cfg.samples) :
    atLine (lines es rule cfg y) j = line? es rule (sampleY cfg.samples y j) := by
  simp [atLine,lines,h]

-- A row whose sample lines agree needs just one intersection per column.
private def heightSum (ls : Array (Option Span)) (n : Nat) (x : Int) : Nat :=
  natSum (fun j => ((atLine ls j).getD default).width x) n

private def computed (ls : Array (Option Span)) (n : Nat) : Row :=
  let first := (atLine ls 0).getD default
  if ∀ j : Fin n, atLine ls j = some first then
    ⟨true,fun x => covByte n (n * first.width x : Nat)⟩
  else ⟨true,fun x => covByte n (heightSum ls n x)⟩

private theorem computed_eq (ls : Array (Option Span)) (n : Nat) (x : Int) :
    (computed ls n).sample x = covByte n (heightSum ls n x) := by
  unfold computed
  dsimp only
  split
  · rename_i same
    have eq : heightSum ls n x = n * ((atLine ls 0).getD default).width x := by
      rw [heightSum,← natSum_const]
      apply natSum_congr
      intro j hj
      rw [same ⟨j,hj⟩]
      rfl
    rw [eq]
  · rfl

/-- Prepare all sample heights once. If any line has a more complex
winding pattern, fall back to the reference filler for this single row. -/
@[noinline] def row (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (y : Int) :
    Row :=
  let ls := lines es rule cfg y
  if ∀ j : Fin cfg.samples, (atLine ls j).isSome then
    let op := computed ls cfg.samples
    ⟨true,fun x => if clip.contains ⟨x,y⟩ then op.sample x else 0⟩
  else
    let mask := Raster.fill es rule (clip ∩ ⟨clip.x0,y,clip.x1,y+1⟩) cfg
    ⟨false,fun x => mask.get x y⟩

/-- Sum interval lengths before rounding, with the reference clip and
sample heights. The fallback obeys the same equation. -/
theorem row_eq (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) (x y : Int) :
    (row es rule clip cfg y).sample x = spec es rule clip cfg x y := by
  unfold row
  dsimp only
  split
  · rename_i all
    have sum : heightSum (lines es rule cfg y) cfg.samples x = area es rule cfg x y := by
      apply natSum_congr
      intro j hj
      have some := all ⟨j,hj⟩
      obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp some
      rw [ok]
      rw [atLine_eq es rule cfg y j hj] at ok
      exact width_eq es rule _ s ok x
    simp only [computed_eq,sum,spec]
  · simp only [fill_eq_spec,spec,GRect.contains_inter]
    split <;> split <;> simp only [GRect.contains] at * <;> grind

private def build (x y : Int) (w h : Nat) (make : Int → Row) : ByteArray :=
  Fold.range 0 h (ByteArray.emptyWithCapacity (h*w)) fun b j =>
    let op := make (y+j)
    Fold.range 0 w b fun dst i => dst.push (op.sample (x+i))

private theorem build_eq (x y : Int) (w h : Nat) (make : Int → Row) :
    build x y w h make = Buf.buildRows h w (fun j i => (make (y+j)).sample (x+i)) := rfl

/-- Assemble the same cropped mask as the reference, with one compiled
row live at a time and no dense accumulator of per-pixel windings. -/
def fill (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config := {}) : Mask :=
  let rc := maskRect (sortEdges es) clip
  ⟨rc.1,rc.2.1,rc.2.2.1,rc.2.2.2,
    build rc.1 rc.2.1 rc.2.2.1 rc.2.2.2 (row es rule clip cfg),by
      rw [build_eq,(Buf.buildRows_spec ..).1,Nat.mul_comm]⟩

/-- Exact agreement includes the origin, size and raw coverage bytes. -/
theorem fill_eq (es : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) :
    fill es rule clip cfg = Raster.fill es rule clip cfg := by
  let m := Raster.fill es rule clip cfg
  have eq : fill es rule clip cfg =
      Mask.ofFn m.x0 m.y0 m.w m.h (fun x y => (row es rule clip cfg y).sample x) := rfl
  rw [eq]
  refine Blur.mask_ext (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro x y
  rw [Mask.get_ofFn,row_eq,← fill_eq_spec]
  split
  · rfl
  · rename_i h
    exact (Mask.get_of_not_contains (m := m) h).symm

/-- Prepare a device-aligned rounded rectangle using the reference cubic
construction, radius clamping and subpixel flattening. -/
def rounded (r : Rect) (radius : Len) (clip : IRect) (cfg : Config := {}) : Mask :=
  fill (DisplayList.edges cfg Aff.id (Path.ofRoundedRect r radius)) .nonzero clip cfg

/-- The specialized rounded mask equals the full scanline mask for every
radius, rectangle, sample configuration and window. -/
theorem rounded_eq (r : Rect) (radius : Len) (clip : IRect) (cfg : Config) :
    rounded r radius clip cfg =
      Raster.fill (DisplayList.edges cfg Aff.id (Path.ofRoundedRect r radius)) .nonzero clip cfg :=
  fill_eq ..

end LeanGtk.FastRounded
