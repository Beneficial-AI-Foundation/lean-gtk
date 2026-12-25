import LeanGtk.Layout.Snap
import LeanGtk.Layout.TextLeaf
import LeanGtk.Style.Theme
import LeanGtk.Text.Caret
import LeanGtk.Text.Render

/-! # Single-line field geometry and painting (Plan.md §4.4 T-6, §5.5)

Both pointer placement and paint use the paragraph's grapheme boundaries.
Only the active endpoint scrolls the text. No private copy of the input
buffer is needed to reproduce the translation.
-/

namespace LeanGtk.Field

variable {lim : Limits}

/-- Replace each mandatory line separator with a space, treating CRLF as one. -/
def singleLine (text : String) : String :=
  String.join ((LineBreak.measureText (fun _ => 0) text).map fun c =>
    if LineBreak.mandatory [c] [] then " " else c.text)

/-- Shape single-line content at its full width even under a narrow proposal.
A wider proposal still permits alignment within the available space. -/
def paragraph (t : TextLeaf lim) (e : LayoutEnv) (width : Len) : Paragraph lim :=
  let p := t.natural e
  if width ≤ p.contentWidth then p
  else Paragraph.layout p.run { p.style with width := some width }

private def content (r : Rect) : Rect := r.inset ⟨4,8,4,8⟩

private def boundary (p : Paragraph lim) (i : Nat) : Len :=
  ((p.caretAt i).map fun c => c.point.x).getD p.contentWidth

/-- Horizontal displacement shared by hit testing and glyph placement. -/
def textOrigin (p : Paragraph lim) (frame : Rect) (origin : Point)
    (selection : Option (Nat × Nat)) : Point :=
  match selection with
  | none => origin
  | some (_, i) =>
    let excess := origin.x + boundary p i - (content frame).x1
    ⟨origin.x - max 0 excess, origin.y⟩

/-- Where the caret of a field stands, one logical pixel wide, in the coordinates of its frame. -/
def caret (p : Paragraph lim) (frame : Rect) (origin : Point) (selection : Nat × Nat) : Rect :=
  let o := textOrigin p frame origin (some selection)
  .ofOriginSize ⟨o.x + boundary p selection.2, o.y⟩ ⟨1, p.metrics.height⟩

/-- The nearest grapheme boundary in the displayed coordinate system.
For a placeholder the caller clamps the result to the empty buffer. -/
def hit (p : Paragraph lim) (frame : Rect) (origin : Point)
    (selection : Option (Nat × Nat)) (point : Point) : Nat :=
  let o := textOrigin p frame origin selection
  ((p.nearestCaret (point - o)).bind p.indexOfCaret).getD 0

private def fill (r : IRect) (ink : Rgba) : DisplayList :=
  .roundedRect ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩ 0 (.solid ink)

/-- Draw the field's glyphs and optional directed selection inside its padding.
Selection uses the accent palette, with selected glyphs repainted in onAccent.
A collapsed selection draws a snapped caret at least one device pixel wide. -/
def paint (p : Paragraph lim) (frame : Rect) (origin : Point) (s : Scale)
    (theme : Theme) (ink : Rgba) (selection : Option (Nat × Nat)) : Result DisplayList := do
  let o := textOrigin p frame origin selection
  let viewport := s.snapRectAt ⟨0,0⟩ (content frame)
  if viewport.IsEmpty then return .container []
  let text ← p.paint (.solid ink) o
  let m := Aff.scale s.factor s.factor
  let glyphs := text.glyphs.map fun g => { g with placement := g.placement * m }
  let base := DisplayList.glyphRun glyphs (.solid ink)
  let some (a,b) := selection | return .clip (.rect viewport) base
  let x := s.edge (o.x + boundary p a)
  let y := s.edge (o.x + boundary p b)
  let top := s.edge o.y
  let bottom := s.edge (o.y + p.metrics.height)
  let extra := if x == y then
      let width := max 1 (s.edge 1)
      let left := min y (viewport.x1 - width)
      fill ⟨left,top,left + width,bottom⟩ (theme.color .primary)
    else
      let region : IRect := ⟨min x y,top,max x y,bottom⟩
      DisplayList.clip (.rect region) (.container [fill region (theme.color .accent),
        .glyphRun glyphs (.solid (theme.color .onAccent))])
  return .clip (.rect viewport) (.container [base,extra])

end LeanGtk.Field
