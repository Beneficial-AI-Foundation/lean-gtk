import LeanGtk.Text.ParagraphSize
import LeanGtk.Core.Fast.EdgeInt
import LeanGtk.Layout.Lawful
import LeanGtk.Text.Paragraph

/-!
# Height-for-width text leaves (Plan.md §4.5 L-1, L-2, L-8, §5.4)

The input is shaped once. A change of text scale recomputes advances from the retained
design metrics, with the same rounding and kerning as the simple shaper. Wrapping and
painting use the same paragraph. Natural size includes every hard-separated line.
-/

namespace LeanGtk

/-- A label and its typesetting options at environment scale one. -/
structure TextLeaf (lim : Limits) where
  run : ShapedRun lim
  alignment : TextAlignment := .leading
  lineHeight : Len := 0

namespace TextLeaf

variable {lim : Limits}

/-- Shape a label once, reporting invalid size, input limits and font errors to the caller. -/
def ofString (fonts : Fallback lim) (size : Len) (text : String) : Result (TextLeaf lim) := do
  return { run := ← shape fonts size text }

private def factor (e : LayoutEnv) : Rat := if e.textScale > 0 then e.textScale else 1

private def scaledGlyph (size : Len) (g : ShapedGlyph lim) : ShapedGlyph lim :=
  if let some p := g.position then
    { g with advance := p.advanceAt size g.face.unitsPerEm }
  else if !g.visible && g.char != '\t' then g else
  match g.face.advanceOfGlyph g.gid with
  | none => g
  | some w =>
    let units : Int := (if g.char == '\t' then 4 else 1) * (w : Int) + g.kern
    let advance := roundHalf ((units * size.units : Int) / (g.face.unitsPerEm : Rat))
    { g with advance := advance.toNat }

/-- Reuse the parsed faces and all glyph choices. Nonpositive environment factors
fall back to one. The scaled em has a minimum of one layout unit (1/64 px). -/
def scaled (t : TextLeaf lim) (e : LayoutEnv) : ShapedRun lim :=
  let size := max (⟨1⟩ : Len) (Len.ofRat (t.run.fontSize.toRat * factor e))
  if size = t.run.fontSize then t.run else
    { t.run with fontSize := size, clusters := t.run.clusters.map fun c =>
        ⟨c.glyphs.map (scaledGlyph size)⟩ }

/-- Mirror leading and trailing alignment in an RTL container. The glyph order
itself is the LTR order of the simple shaper. -/
def style (t : TextLeaf lim) (e : LayoutEnv) : ParagraphStyle :=
  let align := match t.alignment, e.rtl with
    | .leading, true => .trailing
    | .trailing, true => .leading
    | a, _ => a
  { alignment := align, lineHeight := Len.ofRat (t.lineHeight.toRat * factor e) }

/-- The full label, with no soft wrapping. -/
def natural (t : TextLeaf lim) (e : LayoutEnv) : Paragraph lim :=
  Paragraph.layout (t.scaled e) (t.style e)

/-- The narrowest unbroken segment bound and the size of the entire unwrapped label. -/
def summary (t : TextLeaf lim) (e : LayoutEnv) : Intrinsics :=
  let p := t.natural e
  { minimum := ⟨p.run.minWidth, p.size.h⟩, natural := ⟨p.contentWidth, p.size.h⟩ }

private def reflow (p : Paragraph lim) (naturalW w : Len) : Paragraph lim :=
  if w = naturalW then p else Paragraph.layout p.run { p.style with width := some w }

/-- Choose the width first, then reflow the same run for both layout and painting. -/
def resolve (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) : Len × Paragraph lim :=
  let p := t.natural e
  let naturalW := p.contentWidth
  let w := c.maxW.clamp c.minW naturalW
  (w, reflow p naturalW w)

/-- Recover the paragraph to paint from the final box width alone. -/
def paragraph (t : TextLeaf lim) (e : LayoutEnv) (width : Len) : Paragraph lim :=
  let p := t.natural e
  reflow p p.contentWidth width

/-- Record any unbreakable horizontal excess or vertical shortage and clip it.
The layout driver clamps the final height and first baseline to the proposal. -/
def measure (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) : Box :=
  let (w, p) := t.resolve e c
  let over := decide (w < p.contentWidth ∨ ¬c.maxH.admits p.size.h)
  { size := ⟨w,p.size.h⟩, baseline := some p.metrics.baseline, overflow := over, clip := over }

/-- A measured layout leaf with no children. -/
def node (t : TextLeaf lim) : LayoutNode := .measured t.summary t.measure

private theorem scaled_char (size : Len) (g : ShapedGlyph lim) :
    (scaledGlyph size g).char = g.char := by
  unfold scaledGlyph
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Scaling preserves the entire original grapheme sequence. -/
theorem scaled_text (t : TextLeaf lim) (e : LayoutEnv) :
    (t.scaled e).clusters.map ShapedCluster.text = t.run.clusters.map ShapedCluster.text := by
  unfold scaled
  dsimp only
  split
  · rfl
  · simp [ShapedCluster.text, List.map_map, Function.comp_def, scaled_char]

/-- Reflow at any scale or proposal retains every grapheme, even on overflow. -/
theorem resolve_text (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) :
    ((t.resolve e c).2.lines.flatMap TextLine.clusters).map ShapedCluster.text =
      t.run.clusters.map ShapedCluster.text := by
  unfold resolve reflow
  dsimp only
  split
  · rw [natural, Paragraph.partition, scaled_text]
  · rw [Paragraph.partition]
    exact scaled_text t e

/-- The checked driver uses exactly the proposed size and baseline, clamped once. -/
theorem layout_eq (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) :
    layout t.node e c = (t.measure e c).constrain c := by
  simp only [node, LayoutNode.measured, layout, layoutPass, LayoutNode.prepare,
    LayoutRule.prepare, LayoutPlan.checked]
  rfl

/-- The intrinsic summary is independent of the eventual layout proposal. -/
theorem intrinsic_eq (t : TextLeaf lim) (e : LayoutEnv) :
    t.node.intrinsic e = t.summary e := by
  simp [node, LayoutNode.measured, LayoutNode.intrinsic, LayoutNode.prepare, LayoutRule.prepare]

/-- If the proposal admits the natural size the leaf uses the full unwrapped
paragraph, with no clipping, overflow, or change of size. -/
theorem fits_natural (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints)
    (h : c.Fits (t.summary e).natural) :
    (t.resolve e c).2 = t.natural e ∧
    (layout t.node e c).size = (t.summary e).natural ∧
    (layout t.node e c).overflow = false ∧ (layout t.node e c).clip = false := by
  have hw : c.maxW.clamp c.minW (t.natural e).contentWidth = (t.natural e).contentWidth :=
    MaxLen.clamp_eq h.1 h.2.1
  have hs : c.constrain ⟨(t.natural e).contentWidth, (t.natural e).size.h⟩ =
      (t.summary e).natural := Constraints.constrain_eq h
  have hh : c.maxH.admits (t.natural e).size.h := h.2.2.2
  have hn : ¬ (t.natural e).contentWidth < (t.natural e).contentWidth := by coord_omega Len
  simp [layout_eq, measure, resolve, reflow, hw, hn, hh, Box.constrain, Box.childrenFit, hs]

/-- The actual height is obtained by constraining the height of the paragraph
reflowed for this width. The same paragraph supplies the first baseline. -/
theorem height_for_width (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) :
    let b := layout t.node e c
    let p := (t.resolve e c).2
    b.w = (t.resolve e c).1 ∧ b.h = c.maxH.clamp c.minH p.size.h ∧
    b.baseline = some (min b.h (max 0 p.metrics.baseline)) := by
  have hw := c.maxW.clamp_fits c.minW (t.natural e).contentWidth c.wValid
  rw [layout_eq]
  exact ⟨MaxLen.clamp_eq hw.1 hw.2, rfl, rfl⟩

/-- The painter receives exactly the paragraph used for height and baseline. -/
theorem paragraph_eq (t : TextLeaf lim) (e : LayoutEnv) (c : Constraints) :
    t.paragraph e (layout t.node e c).w = (t.resolve e c).2 := by
  rw [(height_for_width t e c).1]
  rfl

/-- The natural size itself is a legal nonnegative proposal. -/
theorem natural_nonneg (t : TextLeaf lim) (e : LayoutEnv) :
    0 ≤ (t.summary e).natural.w ∧ 0 ≤ (t.summary e).natural.h := by
  constructor
  · unfold summary Paragraph.contentWidth
    change (0 : Int) ≤ (↑(_ : Nat) : Int)
    exact Int.natCast_nonneg _
  · let m := (t.scaled e).metrics (t.style e).lineHeight
    have hm : 0 < m.height.units := ((t.scaled e).metrics_bounds (t.style e).lineHeight).1
    change (0 : Int) ≤ ((t.natural e).lines.length : Int) * m.height.units
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hm)

/-- The natural size returned by the intrinsic query fits its own tight proposal. -/
theorem tight_natural (t : TextLeaf lim) (e : LayoutEnv) :
    (Constraints.tight (t.node.intrinsic e).natural).Fits (t.summary e).natural := by
  rw [intrinsic_eq]
  have h := natural_nonneg t e
  simp only [Constraints.tight, Constraints.Fits, MaxLen.admits]
  coord_omega Len

/-- Another scale has the same records. -/
theorem scaled_few {t : TextLeaf lim} (h : t.run.Few) (e : LayoutEnv) : (t.scaled e).Few := by
  unfold scaled
  dsimp only
  split
  · exact h
  · exact h.of_le (by simp)

/-- The paragraph that is painted. -/
theorem paragraph_few {t : TextLeaf lim} (h : t.run.Few) (e : LayoutEnv) (w : Len) : (t.paragraph e w).Few := by
  have natural : (t.natural e).Few := Paragraph.layout_few (scaled_few h e) _
  unfold paragraph
  dsimp only
  unfold reflow
  split
  · exact natural
  · exact Paragraph.layout_few natural.run _

end TextLeaf
end LeanGtk
