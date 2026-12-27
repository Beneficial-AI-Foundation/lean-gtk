import LeanGtk.Graphics.Fast.Rounded

/-! # Analytic inward borders (Plan.md §4.3 R-7, §8.4 P-1)

Intersect both flattened contours with the same sample line. Where the
even-odd rule leaves two disjoint intervals, sum their exact subpixel
lengths before rounding. Lines with no inner crossing use the single
interval formula. Any unsupported row retains the reference filler.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.FastBorder
open Raster Coverage FillProof FastRounded

/-- The two painted parts of a sample line, possibly touching or empty. -/
structure Bands where
  first : Span
  second : Span
  deriving DecidableEq, Inhabited

/-- Combine lengths at subpixel resolution, before averaging sample lines. -/
def Bands.width (s : Bands) (x : Int) : Nat := s.first.width x + s.second.width x

/-- Compile only a checked even-odd winding pattern. Equal crossing positions
produce zero-length intervals and never duplicate a cell. -/
def line? (es : Array Edge) (ys : Int) : Option Bands :=
  match (crossings es ys).toList with
  | [(a,i),(b,j),(c,k),(d,_)] =>
    if inside .evenOdd i ∧ inside .evenOdd (i+j) = false ∧ inside .evenOdd (i+j+k) then
      some ⟨⟨a,b⟩,⟨c,d⟩⟩
    else none
  | [(a,i),(b,_)] =>
    some ⟨if inside .evenOdd i then ⟨a,b⟩ else ⟨0,0⟩,⟨0,0⟩⟩
  | [] => some ⟨⟨0,0⟩,⟨0,0⟩⟩
  | _ => none

private def cell (s : Span) (u : Int) : Nat :=
  if s.left ≤ u ∧ u < s.right then 1 else 0

private theorem four (a b c d i j k l u : Int) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ok : inside .evenOdd i ∧ inside .evenOdd (i+j) = false ∧ inside .evenOdd (i+j+k)) :
    (if cellIn .evenOdd [(a,i),(b,j),(c,k),(d,l)] u then 1 else 0) =
      cell ⟨a,b⟩ u + cell ⟨c,d⟩ u := by
  obtain ⟨h1,h2,h3⟩ := ok
  simp only [cellIn,wnL,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
    List.any_cons,List.any_nil,Bool.or_false,cell]
  by_cases ha : a ≤ u
  · by_cases hb : b ≤ u
    · by_cases hc : c ≤ u
      · by_cases hd : d ≤ u
        · simp [Int.not_lt.mpr ha,Int.not_lt.mpr hb,Int.not_lt.mpr hc,Int.not_lt.mpr hd]
        · simp [ha,hb,hc,hd,Int.not_lt.mpr hb,Int.not_le.mp hd,← Int.add_assoc,h3]
      · simp [ha,hb,hc,show ¬ d ≤ u by omega,Int.not_lt.mpr hb,h2]
    · simp [ha,hb,show ¬ c ≤ u by omega,show ¬ d ≤ u by omega,Int.not_le.mp hb,h1]
  · simp [ha,show ¬ b ≤ u by omega,show ¬ c ≤ u by omega,show ¬ d ≤ u by omega,inside_zero]

private theorem span_sum (s : Span) (x : Int) :
    natSum (fun k => cell s (x*subUnit + k)) 256 = s.width x := by
  have h := natSum_interval s.left s.right (x*subUnit) 256
  dsimp only [cell,Span.width]
  omega

private theorem single (es : Array Edge) (ys : Int) (span : Span)
    (found : FastRounded.line? es .evenOdd ys = some span) (x : Int) :
    Bands.width ⟨span,⟨0,0⟩⟩ x = lineLen es .evenOdd ys x := by
  rw [← FastRounded.width_eq _ _ _ _ found]
  simp [Bands.width,Span.width]
  omega

/-- The sum of the interval overlaps counts exactly the inside cells,
even when a pixel intersects both sides of a thin hole. -/
theorem width_eq (es : Array Edge) (ys : Int) (s : Bands) (ok : line? es ys = some s) (x : Int) :
    s.width x = lineLen es .evenOdd ys x := by
  unfold line? at ok
  split at ok
  · rename_i a i b j c k d l crossingsEq
    split at ok
    · rename_i winds
      cases ok
      have sorted := (crossings_spec es ys).2
      rw [crossingsEq] at sorted
      simp only [Sorted,List.pairwise_cons,List.mem_cons,List.not_mem_nil] at sorted
      have ab : a ≤ b := sorted.1 (b,j) (by simp)
      have bc : b ≤ c := sorted.2.1 (c,k) (by simp)
      have cd : c ≤ d := sorted.2.2.1 (d,l) (by simp)
      rw [Bands.width,← span_sum,← span_sum,← natSum_add]
      apply natSum_congr
      intro n _
      rw [← cellIn_crossings .evenOdd es es _ _ (List.Perm.refl _),crossingsEq]
      exact (four a b c d i j k l _ ab bc cd winds).symm
    · contradiction
  · rename_i eq
    cases ok
    exact single _ _ _ (by rw [FastRounded.line?,eq]) _
  · rename_i eq
    cases ok
    exact single _ _ _ (by rw [FastRounded.line?,eq]) _
  · contradiction

private def lengths (ls : Array (Option Bands)) (j : Nat) : Option Bands := ls[j]?.join

private def samples (es : Array Edge) (cfg : Config) (y : Int) : Array (Option Bands) :=
  Array.ofFn fun j : Fin cfg.samples => line? es (sampleY cfg.samples y j)

private theorem lengths_eq (es : Array Edge) (cfg : Config) (y : Int) (j : Nat)
    (h : j < cfg.samples) :
    lengths (samples es cfg y) j = line? es (sampleY cfg.samples y j) := by
  simp [samples,lengths,h]

-- Along the straight sides, every sample in a row usually agrees.
private def constantRow (clip : IRect) (y : Int) (n : Nat) (bands : Bands) : Row :=
  ⟨true,fun x => if clip.contains ⟨x,y⟩ then covByte n (n * bands.width x : Nat) else 0⟩

private def varyingRow (clip : IRect) (y : Int) (n : Nat) (ls : Array (Option Bands)) : Row :=
  ⟨true,fun x => if clip.contains ⟨x,y⟩ then
    covByte n (natSum (fun j => ((lengths ls j).getD default).width x) n) else 0⟩

/-- Share the intersected contours across a row. Where any vertical sample
needs a more general sweep, use the original fill for that row alone. -/
@[noinline] def row (es : Array Edge) (clip : IRect) (cfg : Config) (y : Int) : Row :=
  let ls := samples es cfg y
  let first := (lengths ls 0).getD default
  if ∀ j : Fin cfg.samples, lengths ls j = some first then
    constantRow clip y cfg.samples first
  else if ∀ j : Fin cfg.samples, (lengths ls j).isSome then
    varyingRow clip y cfg.samples ls
  else
    let mask := Raster.fill es .evenOdd (clip ∩ ⟨clip.x0,y,clip.x1,y+1⟩) cfg
    ⟨false,fun x => mask.get x y⟩

/-- Each row preserves the full even-odd area with a single final rounding. -/
theorem row_eq (es : Array Edge) (clip : IRect) (cfg : Config) (x y : Int) :
    (row es clip cfg y).sample x = spec es .evenOdd clip cfg x y := by
  unfold row
  dsimp only
  split
  · rename_i uniform
    let b := (lengths (samples es cfg y) 0).getD default
    have sum : area es .evenOdd cfg x y = cfg.samples * b.width x := by
      rw [area,← natSum_const]
      apply natSum_congr
      intro j hj
      have ok := uniform ⟨j,hj⟩
      rw [lengths_eq es cfg y j hj] at ok
      exact (width_eq es _ b ok x).symm
    simp only [spec,sum,b,constantRow]
  split
  · rename_i all
    have sum : area es .evenOdd cfg x y =
        natSum (fun j => ((lengths (samples es cfg y) j).getD default).width x) cfg.samples := by
      apply natSum_congr
      intro j hj
      obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp (all ⟨j,hj⟩)
      rw [ok]
      rw [lengths_eq es cfg y j hj] at ok
      exact (width_eq es _ s ok x).symm
    simp only [spec,sum,varyingRow]
  · simp only [fill_eq_spec,spec,GRect.contains_inter]
    split <;> split <;> simp only [GRect.contains] at * <;> grind

private def build (x y : Int) (w h : Nat) (make : Int → Row) : ByteArray :=
  Fold.range 0 h (ByteArray.emptyWithCapacity (h*w)) fun b j =>
    let op := make (y+j)
    Fold.range 0 w b fun dst i => dst.push (op.sample (x+i))

private theorem build_eq (x y : Int) (w h : Nat) (make : Int → Row) :
    build x y w h make = Buf.buildRows h w (fun j i => (make (y+j)).sample (x+i)) := rfl

/-- Assemble the clipped border mask directly from sample intervals. -/
def fill (es : Array Edge) (clip : IRect) (cfg : Config := {}) : Mask :=
  let rc := maskRect (sortEdges es) clip
  ⟨rc.1,rc.2.1,rc.2.2.1,rc.2.2.2,
    build rc.1 rc.2.1 rc.2.2.1 rc.2.2.2 (row es clip cfg),by
      rw [build_eq,(Buf.buildRows_spec ..).1,Nat.mul_comm]⟩

/-- Whole-mask equality for all contours, including coincident or missing edges. -/
theorem fill_eq (es : Array Edge) (clip : IRect) (cfg : Config) :
    fill es clip cfg = Raster.fill es .evenOdd clip cfg := by
  let m := Raster.fill es .evenOdd clip cfg
  have eq : fill es clip cfg =
      Mask.ofFn m.x0 m.y0 m.w m.h (fun x y => (row es clip cfg y).sample x) := rfl
  rw [eq]
  refine Blur.mask_ext (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro x y
  rw [Mask.get_ofFn,row_eq,← fill_eq_spec]
  split
  · rfl
  · rename_i h
    exact (Mask.get_of_not_contains (m := m) h).symm

/-- Respect the display-list no-op guards before constructing the contours.
An inset with empty interior contributes just the outer rounded shape. -/
def border (r : Rect) (radius width : Len) (clip : IRect) (cfg : Config := {}) : Mask :=
  if r.IsEmpty ∨ width ≤ 0 then Mask.empty else
    fill (DisplayList.edges cfg Aff.id (DisplayList.borderPath r radius width)) clip cfg

/-- The guarded mask is identical to the display-list border's reference fill. -/
theorem border_eq (r : Rect) (radius width : Len) (clip : IRect) (cfg : Config) :
    border r radius width clip cfg =
      if r.IsEmpty ∨ width ≤ 0 then Mask.empty else
        Raster.fill (DisplayList.edges cfg Aff.id (DisplayList.borderPath r radius width))
          .evenOdd clip cfg := by
  simp only [border,fill_eq]

open DisplayList

/-- The mask can be used directly by the prepared renderer at any pixel
inside its window, for any paint and destination colour. -/
theorem draw_eq (r : Rect) (radius width : Len) (paint : Paint) (clip : IRect)
    (p : Px) (dst : Rgba) (h : clip.contains ⟨p.1,p.2⟩) :
    over₈ ((samplePaint Aff.id p paint).modulate
      ((border r radius width clip).get p.1 p.2)) dst =
      ⟦DisplayList.border r radius width paint⟧ p dst := by
  rw [border_eq]
  simp only [denote,eval]
  split
  · have empty : Mask.empty.get p.1 p.2 = 0 :=
      Mask.get_of_not_contains (by simp [Mask.empty,Mask.bounds,GRect.contains])
    rw [empty,Rgba.modulate_zero,over₈_transparent _ _ rfl]
  · have hp : (pixelBox p).contains ⟨p.1,p.2⟩ := by simp [pixelBox,GRect.contains]; omega
    simp only [Raster.fill_eq_spec,draw,coverage,spec,h,hp,↓reduceIte,Rgba.premulChan_opaque]

end LeanGtk.FastBorder
