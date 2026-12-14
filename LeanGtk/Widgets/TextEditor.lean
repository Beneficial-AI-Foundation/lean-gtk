import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Render
import LeanGtk.View.Primitives

/-! # Multiline editor display and pointing (Plan.md §4.4 T-3, T-6, T-7)

The model owns the buffer, scroll and focus. A retained custom leaf handles
multiline layout without passing through the single-line field normalizer.
-/

namespace LeanGtk
namespace TextEditor

variable {lim : Limits}

/-- Selection tint lies behind the inherited text ink. Hide the caret when
unfocused or during the off part of a blink cycle. -/
structure Style where
  selection : Rgba := .ofStraight ⟨55,126,240,84⟩
  showCaret : Bool := true

private def fill (r : IRect) (color : Rgba) : DisplayList :=
  .roundedRect ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩ 0 (.solid color)

private def deviceBox (s : Scale) (frame : IRect) (r : Rect) : IRect :=
  let x := frame.x0 + s.edge r.x0
  let y := frame.y0 + s.edge r.y0
  let right := frame.x0 + s.edge r.x1
  let bottom := frame.y0 + s.edge r.y1
  ⟨min x (frame.x1 - 1),y,max right (min x (frame.x1 - 1) + 1),bottom⟩

private def dimension (s : Scale) (logical : Len) (pixels : Int) : Len :=
  if s.edge logical == pixels then logical else .ofRat ((pixels : Rat) / s.factor)

/-- Paint at the assigned device frame. Reflow on resize, using the original
logical size when snapping already matches. Only visible rows need outlines.
Glyphs and rectangles receive the same translation, scale and device clip. -/
def paint (layout : EditorLayout lim) (frame : IRect) (s : Scale) (ink : Rgba)
    (style : Style := {}) : Result DisplayList := do
  if frame.IsEmpty then return .container []
  let e := layout.resize ⟨dimension s layout.viewport.w frame.width,
    dimension s layout.viewport.h frame.height⟩
  let p := e.paragraph
  let origin : Point := ⟨0,0⟩ - e.scroll
  let mut gs := #[]
  for line in p.lines do
    let y := origin.y + line.baseline - p.metrics.baseline
    if y ≥ e.viewport.h then break
    if y + p.metrics.height > 0 then
      gs := (← line.placeGlyphs p.run.fontSize origin gs).2
  let m := Aff.scale s.factor s.factor * Aff.translate frame.x0 frame.y0
  let glyphs := gs.map fun g => {g with placement := g.placement * m}
  let highlights := e.selection.map fun r => fill (deviceBox s frame r) style.selection
  let caret := if style.showCaret && e.buffer.anchor == e.buffer.caret then
      [fill (deviceBox s frame e.caret) ink]
    else []
  let result := DisplayList.clip (.rect frame)
    (.container (highlights ++ [.glyphRun glyphs (.solid ink)] ++ caret))
  result.validate lim
  return result

/-- Primary pointing, including captured motion, reports an exact boundary
and wrap affinity. The caller controls whether to extend the selection. -/
def point {μ : Type} (e : EditorLayout lim) (send : Nat → Affinity → μ) :
    Adjustment → Option μ
  | .point position size => ((e.resize size).hit position).map fun (i,a) => send i a
  | _ => none

/-- A retained drawing callback cannot return an error. Mark failed outline or
display validation with a red bar. Use `paint` directly for detailed errors. -/
def draw (layout : EditorLayout lim) (style : Style) (frame : IRect) (s : Scale)
    (ink : Rgba) : DisplayList :=
  match paint layout frame s ink style with
  | .ok list => list
  | .error _ => fill {frame with y1 := min frame.y1 (frame.y0 + 2)} (.ofRgb 204 32 32)

end TextEditor

/-- Present an editor prepared with `EditorLayout.make`. Forward point samples
to the model for selection and rebuild with the previous scroll after edits.
Pass the actual logical viewport when available for exact fractional scaling. -/
def TextEditor {μ : Type} {lim : Limits} (label : String) (layout : EditorLayout lim)
    (onPoint : Option (Nat → Affinity → μ) := none) (style : TextEditor.Style := {}) : View μ :=
  .emit {
    kind := .custom "TextEditor"
    props := {
      minimum := layout.viewport, clipped := true, accessibilityLabel := some label
      accessibilityRole := some .textField, accessibilityValue := some layout.buffer.text
      draw := some (TextEditor.draw layout style) }
    handlers := {onAdjust := onPoint.map (TextEditor.point layout)} }

end LeanGtk
