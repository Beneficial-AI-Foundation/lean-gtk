import LeanGtk.Text.Measure

/-!
# Left-to-right paragraphs (Plan.md §4.4 T-4, T-6, T-7)

The two passes of the greedy line breaker operate on the original shaped clusters.
A hard separator stays in the preceding line. A terminal separator creates a final
empty line, so even the last caret after a newline has a baseline.
-/

namespace LeanGtk

/-- Horizontal alignment inside each line box, in LTR order. -/
inductive TextAlignment where
  | leading
  | center
  | trailing
  deriving DecidableEq, Repr, Inhabited

/-- The width fixes the line box and wrap limit. Without a width, only compulsory
breaks apply and the longest line determines the box. Negative widths become zero.
The line height is a minimum, including leading. -/
structure ParagraphStyle where
  width : Option Len := none
  alignment : TextAlignment := .leading
  lineHeight : Len := 0
  deriving DecidableEq, Repr, Inhabited

/-- A line in paragraph coordinates. The start index counts extended graphemes,
including separators, before this line. -/
structure TextLine (lim : Limits) where
  start : Nat
  clusters : List (ShapedCluster lim)
  x : Len
  baseline : Len

variable {lim : Limits}

/-- All glyph records on this line in painting order. -/
def TextLine.glyphs (l : TextLine lim) : List (ShapedGlyph lim) :=
  l.clusters.flatMap ShapedCluster.glyphs

/-- Measured advance including trailing whitespace in 1/64 logical pixels. -/
def TextLine.advance (l : TextLine lim) : Nat :=
  LineBreak.width ShapedCluster.advance l.clusters

/-- Measured line width as a logical length. -/
def TextLine.width (l : TextLine lim) : Len := ⟨l.advance⟩

/-- T-7 for a placed line, including lines with zero advance. -/
theorem TextLine.advance_glyphs (l : TextLine lim) :
    l.advance = (l.glyphs.map ShapedGlyph.advance).sum := ShapedCluster.width_glyphs _

/-- A paragraph retains the original run, sufficient to reflow at another width. -/
structure Paragraph (lim : Limits) where
  run : ShapedRun lim
  style : ParagraphStyle
  metrics : TextMetrics
  lines : List (TextLine lim)
  size : Size

namespace Paragraph

private abbrev Row (lim : Limits) := List (ShapedCluster lim)

/-- A line must end after a segment containing a hard separator at its end. -/
def mandatory (a : List (ShapedCluster lim)) (_ : List (ShapedCluster lim)) : Bool :=
  a.getLast?.any ShapedCluster.hardBreak

/-- Line limit in 1/64 pixels. The whole run's advance permits any contiguous portion. -/
def limit (r : ShapedRun lim) (width : Option Len) : Nat :=
  match width with
    | some w => w.units.toNat
    | none => r.advance

private def wrap (r : ShapedRun lim) (width : Option Len) : List (Row lim) :=
  let rows := LineBreak.pack mandatory (LineBreak.width ShapedCluster.advance)
    (limit r width) r.segments
  let lines := rows.map List.flatten
  if lines.isEmpty || r.clusters.getLast?.any ShapedCluster.hardBreak then lines ++ [[]]
  else lines

private theorem wrap_spec (r : ShapedRun lim) (w : Option Len) :
    (wrap r w).flatten = r.clusters ∧ wrap r w ≠ [] := by
  unfold wrap
  dsimp only
  generalize h : LineBreak.pack mandatory _ _ _ = rows
  have hf : (rows.map List.flatten).flatten = r.clusters := by
    rw [← List.flatten_flatten, ← h, (LineBreak.pack_spec _ _ _ _).flatten, r.segments_flatten]
  split
  · simp [hf]
  · rename_i hn
    exact ⟨hf, fun he => hn (by simp [he])⟩

private def longest (rows : List (Row lim)) : Nat :=
  rows.foldl (fun w cs => max w (LineBreak.width ShapedCluster.advance cs)) 0

/-- The widest actual line, which can exceed the box for an unbreakable word. -/
def contentWidth (p : Paragraph lim) : Len :=
  ⟨longest (p.lines.map TextLine.clusters)⟩

/-- An overwide line starts at zero. Centering leaves a spare 1/64 px on the right. -/
def offset (align : TextAlignment) (boxWidth advance : Nat) : Len :=
  let room := boxWidth - advance
  match align with
  | .leading => 0
  | .center => ⟨(room / 2 : Nat)⟩
  | .trailing => ⟨room⟩

/-- Position rows after an already placed prefix stored in reverse order. -/
def place (align : TextAlignment) (width : Nat) (height : Len)
    (rows : List (Row lim)) (start : Nat) (base : Len) (rev : List (TextLine lim)) :
    List (TextLine lim) :=
  match rows with
  | [] => rev.reverse
  | cs :: rest =>
    let x := offset align width (LineBreak.width ShapedCluster.advance cs)
    place align width height rest (start + cs.length) (base + height)
      (⟨start, cs, x, base⟩ :: rev)

/-- Wrap and align a shaped run. Empty text occupies a single empty line. -/
def layout (r : ShapedRun lim) (style : ParagraphStyle := {}) : Paragraph lim :=
  let rows := wrap r style.width
  let width := match style.width with
    | none => longest rows
    | some w => w.units.toNat
  let m := r.metrics style.lineHeight
  let lines := place style.alignment width m.height rows 0 m.baseline []
  ⟨r, style, m, lines, ⟨⟨width⟩, (lines.length : Int) * m.height⟩⟩

/-- Successive lines consume contiguous graphemes, advance one baseline and use
the specified horizontal alignment, even when a line has zero width. -/
inductive Positioned (align : TextAlignment) (width : Nat) (height : Len) :
    Nat → Len → List (ShapedCluster lim) → List (TextLine lim) → Prop where
  | nil (i : Nat) (y : Len) : Positioned align width height i y [] []
  | cons (l : TextLine lim) {cs : List (ShapedCluster lim)} {ls : List (TextLine lim)} :
    l.x = offset align width l.advance →
    Positioned align width height (l.start + l.clusters.length) (l.baseline + height) cs ls →
    Positioned align width height l.start l.baseline (l.clusters ++ cs) (l :: ls)

private theorem place_spec (a : TextAlignment) (w : Nat) (h : Len)
    (rows : List (Row lim)) (i : Nat) (y : Len) (rev : List (TextLine lim)) :
    ∃ ls, place a w h rows i y rev = rev.reverse ++ ls ∧
      Positioned a w h i y rows.flatten ls ∧ ls.map TextLine.clusters = rows := by
  induction rows generalizing i y rev with
  | nil => exact ⟨[], by simp [place], .nil _ _, rfl⟩
  | cons cs rest ih =>
    let l : TextLine lim := ⟨i, cs, offset a w (LineBreak.width ShapedCluster.advance cs), y⟩
    obtain ⟨ls, he, hp, hn⟩ := ih (i + cs.length) (y + h) (l :: rev)
    refine ⟨l :: ls, ?_, .cons l rfl hp, by simp [hn, l]⟩
    rw [place, he]
    simp

/-- Every layout has at least one line, starting at grapheme zero on the first
baseline. The positioning relation tracks every following index and baseline. -/
theorem positioned (r : ShapedRun lim) (s : ParagraphStyle) :
    let p := layout r s
    p.lines ≠ [] ∧ Positioned s.alignment p.size.w.units.toNat p.metrics.height
      0 p.metrics.baseline r.clusters p.lines := by
  let rows := wrap r s.width
  let w := match s.width with
    | none => longest rows
    | some width => width.units.toNat
  let m := r.metrics s.lineHeight
  obtain ⟨ls, he, hp, hn⟩ := place_spec s.alignment w m.height rows 0 m.baseline []
  obtain ⟨hf, hne⟩ := wrap_spec r s.width
  change rows.flatten = r.clusters at hf
  rw [hf] at hp
  change place _ _ _ _ _ _ _ = ls at he
  have hnls : ls ≠ [] := by
    intro hempty
    rw [hempty, List.map_nil] at hn
    exact hne hn.symm
  change place s.alignment w m.height rows 0 m.baseline [] ≠ [] ∧
    Positioned s.alignment (w : Int).toNat m.height 0 m.baseline r.clusters
      (place s.alignment w m.height rows 0 m.baseline [])
  rw [he, Int.toNat_natCast]
  exact ⟨hnls, hp⟩

private theorem layout_rows (r : ShapedRun lim) (s : ParagraphStyle) :
    (layout r s).lines.map TextLine.clusters = wrap r s.width := by
  unfold layout
  dsimp only
  generalize wrap r s.width = rows
  generalize (match s.width with | none => longest rows | some w => w.units.toNat) = w
  let m := r.metrics s.lineHeight
  obtain ⟨ls, he, _, hm⟩ := place_spec s.alignment w m.height rows 0 m.baseline []
  rw [he]
  exact hm

/-- The placed lines are a greedy packing of complete segments with compulsory
cuts. Append a blank line for an empty paragraph or a terminal separator. -/
theorem wrapped (r : ShapedRun lim) (s : ParagraphStyle) :
    ∃ rows, LineBreak.Packed mandatory (LineBreak.width ShapedCluster.advance)
        (limit r s.width) r.segments rows ∧
      (layout r s).lines.map TextLine.clusters = rows.map List.flatten ++
        (if rows.isEmpty || r.clusters.getLast?.any ShapedCluster.hardBreak then [[]] else []) := by
  refine ⟨_, LineBreak.pack_spec _ _ _ _, ?_⟩
  rw [layout_rows]
  unfold wrap
  simp only [List.isEmpty_map]
  split <;> simp

/-- Empty input has exactly one line with no glyphs. -/
theorem empty (r : ShapedRun lim) (s : ParagraphStyle) (h : r.clusters = []) :
    (layout r s).lines.map TextLine.clusters = [[]] := by
  rw [layout_rows]
  simp [wrap, ShapedRun.segments, h, LineBreak.pack]

/-- Flattening the positioned lines returns the same shaped objects in source order. -/
theorem partition (r : ShapedRun lim) (s : ParagraphStyle) :
    (layout r s).lines.flatMap TextLine.clusters = r.clusters := by
  change ((layout r s).lines.map TextLine.clusters).flatten = _
  rw [layout_rows, (wrap_spec _ _).1]

/-- Summing measured line advances counts each glyph of the run exactly once. -/
theorem advance (r : ShapedRun lim) (s : ParagraphStyle) :
    ((layout r s).lines.map TextLine.advance).sum = r.advance := by
  have aux (ls : List (TextLine lim)) :
      (ls.map TextLine.advance).sum =
        LineBreak.width ShapedCluster.advance (ls.flatMap TextLine.clusters) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, LineBreak.width_append]
      rfl
  rw [aux, partition]
  rfl

end Paragraph
end LeanGtk
