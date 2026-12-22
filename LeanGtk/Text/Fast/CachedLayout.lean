import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Fast.ParagraphCache

/-!
# Cached editor geometry (Plan.md §4.4 T-3, T-4, T-6, §4.12 P-3, §8.3 S5)

Only the shaped, wrapped paragraph is reusable across selection changes.
Compute the active endpoint, affinity, scroll and caret from the current
buffer and viewport on each request. A change to width may reuse shaping.
A new string needs whole-text segmentation and may require fresh shaping.

For a string-valued editor, use `CachedLayout.ofString` at initialization
and on changes with the previous model's cache. A pure scene can then read
`result` for each publication without rerunning layout. Call `make` directly
when the application already manages a buffer with a selection.
-/

namespace LeanGtk

variable {lim : Limits}

/-- A prepared editor model. The input text survives even if preparation fails. -/
structure CachedLayout (fonts : Fallback lim) (slots maxBytes : Nat) where
  text : String
  result : Result (EditorLayout lim)
  cache : ParagraphCache fonts slots maxBytes

namespace CachedLayout
variable {fonts : Fallback lim} {slots maxBytes : Nat}

-- The part of EditorLayout.flow following Paragraph.layout. The equality
-- with EditorLayout.make checks this against the private reference code.
private def finish (b : TextBuffer lim) (viewport : Size) (previous : Point)
    (affinity : Affinity) (p : Paragraph lim) : EditorLayout lim :=
  let side := if (p.run.clusters[b.caret - 1]?).any ShapedCluster.hardBreak && b.caret > 0
    then Affinity.downstream else affinity
  let point := ((p.caretAt b.caret side).map Caret.point).getD ⟨0,p.metrics.baseline⟩
  let y := point.y - p.metrics.baseline
  let width := ((p.lines.find? (·.baseline == point.y)).map TextLine.width).getD 0
  let x := min point.x (max 0 (max viewport.w width - 1))
  let scroll : Point := ⟨EditorLayout.reveal previous.x (max width 1) viewport.w x (x + 1),
    EditorLayout.reveal previous.y p.size.h viewport.h y (y + p.metrics.height)⟩
  let caret : Rect := .ofOriginSize (⟨x,y⟩ - scroll) ⟨1,p.metrics.height⟩
  ⟨b,p,viewport,side,scroll,caret⟩

/-- Lay out the current selection and return the cache to carry to the next request. -/
def make (cache : ParagraphCache fonts slots maxBytes) (buffer : TextBuffer lim) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) :
    Result (EditorLayout lim) × ParagraphCache fonts slots maxBytes :=
  let size : Size := ⟨max 0 viewport.w, max 0 viewport.h⟩
  let entry := cache.get fontSize buffer.text {width := some size.w, lineHeight}
  (entry.1.map (finish buffer size previous affinity), entry.2)

/-- Prepare a string change with the caret at the end. Invalid text keeps the
previous cache and returns the buffer error without displaying stale layout. -/
def ofString (cache : ParagraphCache fonts slots maxBytes) (text : String) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) : CachedLayout fonts slots maxBytes :=
  match TextBuffer.ofString lim text with
  | .error e => ⟨text, .error e, cache⟩
  | .ok b =>
    let next := make cache b viewport fontSize lineHeight previous affinity
    ⟨text, next.1, next.2⟩

end CachedLayout
end LeanGtk
