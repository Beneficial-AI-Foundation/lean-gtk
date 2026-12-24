import LeanGtk.Text.Buffer
import LeanGtk.Text.Caret

/-! # Multiline editor geometry (Plan.md §4.4 T-3, T-4, T-6)

Source positions count grapheme boundaries. Rectangles are logical and local to the
viewport. Soft line ends have two positions, but the boundary after a hard separator
always belongs to the next line. Keep the previous scroll between edits for minimal
movement, including when a single unbreakable word exceeds the wrap width.
-/

namespace LeanGtk

/-- A reflowed buffer with a visible active endpoint. Retain the paragraph for
navigation, search highlights and painting without another shaping pass. -/
structure EditorLayout (lim : Limits) where
  /-- The text and its selection. -/
  buffer : TextBuffer lim
  /-- The wrapped lines. -/
  paragraph : Paragraph lim
  /-- Size of the visible part, in logical pixels. -/
  viewport : Size
  /-- At a line wrap, whether the caret is at the end of the upper line (`upstream`) or at the start
  of the lower one. -/
  affinity : Affinity
  /-- Distance from the top left corner of the text to that of the viewport. Chosen so that the
  caret is visible. -/
  scroll : Point
  /-- The caret, 1 logical pixel wide, relative to the viewport. -/
  caret : Rect

namespace EditorLayout

variable {lim : Limits}

/-- Slide only enough to reveal the given interval, staying within the content.
For an interval taller than the window, keep its start visible. -/
def reveal (previous extent window start stop : Len) : Len :=
  ⟨max 0 (min (extent.units - window.units)
    (min start.units (max previous.units (stop.units - window.units))))⟩

/-- A sufficiently large window contains the whole requested interval. -/
theorem reveal_contains (previous extent window start stop : Len)
    (lo : 0 ≤ start) (hi : stop ≤ extent) (fits : stop - start ≤ window) :
    reveal previous extent window start stop ≤ start ∧
    stop ≤ reveal previous extent window start stop + window := by
  change 0 ≤ start.units at lo
  change stop.units ≤ extent.units at hi
  change stop.units - start.units ≤ window.units at fits
  change (reveal ..).units ≤ start.units ∧ stop.units ≤ (reveal ..).units + window.units
  simp only [reveal]
  omega

private def flow (run : ShapedRun lim) (b : TextBuffer lim) (size : Size)
    (previous : Point) (affinity : Affinity) (lineHeight : Len) : EditorLayout lim :=
  let viewport : Size := ⟨max 0 size.w, max 0 size.h⟩
  let p := Paragraph.layout run {width := some viewport.w, lineHeight}
  let side := if (run.clusters[b.caret - 1]?).any ShapedCluster.hardBreak && b.caret > 0
    then Affinity.downstream else affinity
  let point := ((p.caretAt b.caret side).map Caret.point).getD ⟨0,p.metrics.baseline⟩
  let y := point.y - p.metrics.baseline
  let width := ((p.lines.find? (·.baseline == point.y)).map TextLine.width).getD 0
  let x := min point.x (max 0 (max viewport.w width - 1))
  let scroll : Point := ⟨reveal previous.x (max width 1) viewport.w x (x + 1),
    reveal previous.y p.size.h viewport.h y (y + p.metrics.height)⟩
  let caret : Rect := .ofOriginSize (⟨x,y⟩ - scroll) ⟨1,p.metrics.height⟩
  ⟨b,p,viewport,side,scroll,caret⟩

/-- Wrap at allowed break opportunities, retaining a line for an empty buffer
and after a terminal separator. The window excludes any surrounding padding. -/
def make (fonts : Fallback lim) (buffer : TextBuffer lim) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) : Result (EditorLayout lim) := do
  return flow (← shape fonts fontSize buffer.text) buffer viewport previous affinity lineHeight

/-- Resize without reshaping and keep the current scroll where possible. -/
def resize (e : EditorLayout lim) (viewport : Size) : EditorLayout lim :=
  if viewport == e.viewport then e else
    flow e.paragraph.run e.buffer viewport e.scroll e.affinity e.paragraph.style.lineHeight

/-- Place the moving endpoint at a requested boundary, optionally extending
from the original anchor. The buffer clamps out-of-range positions. -/
def move (e : EditorLayout lim) (index : Nat) (affinity : Affinity := .downstream)
    (extend : Bool := false) : EditorLayout lim :=
  let b := e.buffer.select (if extend then e.buffer.anchor else index) index
  flow e.paragraph.run b e.viewport e.scroll affinity e.paragraph.style.lineHeight

/-- Hit in local coordinates. Preserve the chosen side at a soft wrap. -/
def hit (e : EditorLayout lim) (point : Point) : Option (Nat × Affinity) := do
  let c ← e.paragraph.nearestCaret (point + e.scroll)
  return (← e.paragraph.indexOfCaret c, c.affinity)

private def edge (line : TextLine lim) (i : Nat) : Len :=
  line.x + ⟨LineBreak.width ShapedCluster.advance (line.clusters.take (i - line.start))⟩

/-- Clipped, scrolled highlights for an arbitrary grapheme range in either
direction. A selected hard separator occupies a short visible cell, even
on a blank line. A soft wrap adds no synthetic cell. -/
def spans (e : EditorLayout lim) (a b : Nat) : List Rect := Id.run do
  let mut rects := []
  let clip : Rect := .ofOriginSize ⟨0,0⟩ e.viewport
  for line in e.paragraph.lines do
    let y := line.baseline - e.paragraph.metrics.baseline - e.scroll.y
    let bottom := y + e.paragraph.metrics.height
    if y ≥ e.viewport.h then break
    if bottom ≤ 0 then continue
    let last := line.start + line.clusters.length
    let start := max line.start (min a b)
    let stop := min last (max a b)
    if start ≥ stop then continue
    let x := edge line start - e.scroll.x
    let right := edge line stop - e.scroll.x
    let newline := stop == last && line.clusters.getLast?.any ShapedCluster.hardBreak
    let extra := if newline then max 1 (⟨e.paragraph.run.fontSize.units / 3⟩ : Len) else 0
    let left := if newline && x == e.viewport.w then x - 1 else x
    let r := clip.inter ⟨left,y,max (left + 1) (right + extra),bottom⟩
    if !decide r.IsEmpty then rects := r :: rects
  return rects.reverse

/-- Visible selection rectangles in visual line order, empty for a caret. -/
def selection (e : EditorLayout lim) : List Rect :=
  e.spans e.buffer.anchor e.buffer.caret

end EditorLayout
end LeanGtk
