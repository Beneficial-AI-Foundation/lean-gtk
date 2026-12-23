import LeanGtk.Text.Fast.Segments
import LeanGtk.Text.Shape
import LeanGtk.Text.Break
import LeanGtk.Core.Geom

/-!
# Text measurements (Plan.md §4.4 T-4, T-7)

Advances remain in unsigned 1/64 pixel units until a logical length is needed.
A single vertical rhythm covers all faces in the fallback chain, so line positions
are stable when a previously missing character appears.
-/

namespace LeanGtk

attribute [local csimp] LeanGtk.LineBreak.segmentsBy_eq_fast

variable {lim : Limits}

/-- Shaped width including kerning, trailing spaces and fixed tabs, in 1/64 pixels. -/
def ShapedRun.advance (r : ShapedRun lim) : Nat :=
  LineBreak.width ShapedCluster.advance r.clusters

/-- The measured width of any sequence of graphemes is the sum over its glyphs. -/
theorem ShapedCluster.width_glyphs (cs : List (ShapedCluster lim)) :
    LineBreak.width ShapedCluster.advance cs =
      ((cs.flatMap ShapedCluster.glyphs).map ShapedGlyph.advance).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ← ih]
    rfl

/-- Before wrapping, the same glyph advances drive measurement and glyph placement. -/
theorem ShapedRun.advance_glyphs (r : ShapedRun lim) :
    r.advance = (r.glyphs.map ShapedGlyph.advance).sum :=
  ShapedCluster.width_glyphs _

/-- Projection for the Unicode line-break predicates. -/
def ShapedCluster.measured (c : ShapedCluster lim) : LineBreak.Cluster :=
  ⟨c.text, c.advance⟩

/-- Does this grapheme end a line even when there is space left? -/
def ShapedCluster.hardBreak (c : ShapedCluster lim) : Bool :=
  LineBreak.mandatory [c.measured] []

/-- Split at every permissible break, retaining all shaped glyph data. -/
def ShapedRun.segments (r : ShapedRun lim) : List (List (ShapedCluster lim)) :=
  LineBreak.segmentsBy ShapedCluster.text r.clusters

/-- All shaped boundaries are permitted and there is no unused internal
opportunity within a segment. The decision includes the full paragraph. -/
theorem ShapedRun.segments_spec (r : ShapedRun lim) :
    LineBreak.SegmentedBy ShapedCluster.text r.clusters r.segments :=
  LineBreak.segmentsBy_spec _ _

/-- Segmentation only inserts boundaries. -/
theorem ShapedRun.segments_flatten (r : ShapedRun lim) : r.segments.flatten = r.clusters :=
  LineBreak.segmentsBy_flatten _ _

/-- Width of the longest indivisible segment, the minimum for avoiding horizontal overflow. -/
def ShapedRun.minWidth (r : ShapedRun lim) : Len :=
  ⟨r.segments.foldl (fun w seg => max w (LineBreak.width ShapedCluster.advance seg)) (0 : Nat)⟩

/-- A common line height and top-to-baseline offset in logical lengths. -/
structure TextMetrics where
  height : Len
  baseline : Len
  deriving DecidableEq, Repr

private structure Extents where
  up : Nat := 0
  down : Nat := 0
  gap : Nat := 0

private def Extents.includeFace (size : Len) (e : Extents) (f : Face lim) : Extents :=
  let ceilUnits := fun (n : Int) =>
    (n.toNat * size.units.toNat + f.unitsPerEm - 1) / f.unitsPerEm
  ⟨max e.up (ceilUnits f.line.ascender), max e.down (ceilUnits (-f.line.descender)),
    max e.gap (ceilUnits f.line.lineGap)⟩

/-- Scale ascents, descents and positive line gaps outwards to 1/64 px. Split the gap
and any extra requested height evenly, putting a spare unit below the baseline.
Even degenerate metrics reserve one unit for the line. -/
def ShapedRun.metrics (r : ShapedRun lim) (minHeight : Len := 0) : TextMetrics :=
  let add := Extents.includeFace r.fontSize
  let e := r.fonts.others.foldl add (add {} r.fonts.primary)
  let extra := max e.gap (max 1 minHeight.units.toNat - (e.up + e.down))
  ⟨⟨(e.up + e.down + extra : Nat)⟩, ⟨(e.up + extra / 2 : Nat)⟩⟩

/-- The line has positive height, meets the requested minimum and contains its baseline. -/
theorem ShapedRun.metrics_bounds (r : ShapedRun lim) (h : Len) :
    0 < (r.metrics h).height ∧ h ≤ (r.metrics h).height ∧
    0 ≤ (r.metrics h).baseline ∧ (r.metrics h).baseline ≤ (r.metrics h).height := by
  change 0 < (r.metrics h).height.units ∧ h.units ≤ (r.metrics h).height.units ∧
    0 ≤ (r.metrics h).baseline.units ∧ (r.metrics h).baseline.units ≤ (r.metrics h).height.units
  simp only [metrics]
  omega

end LeanGtk
