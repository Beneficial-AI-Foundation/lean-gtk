import LeanGtk.Text.BidiPaint
import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Render
import LeanGtk.View.Primitives

/-! # Multiline editor display and pointing (Plan.md §4.4 T-3, T-6, T-7)

The display-only TextEditor keeps selection in the model. TextEditor.editable
binds committed text to the model and keeps interaction state in the runtime.
Both reflow without passing through the single-line field normalizer.

Opt into visual editing with TextEditor.editable label layout onChange
(bidi := some .auto). Use .ltr or .rtl to fix the paragraph base direction.
UAX #9 visual ordering and mirrored glyphs use the existing simple shaper.
Contextual shaping across cells and visual word commands are outside this
mode. Edits, callbacks and accessibility still report logical source text.
-/

namespace LeanGtk
namespace TextEditor

variable {lim : Limits}

/-- Selection tint lies behind the inherited text ink. Hide the caret when
unfocused or during the off part of a blink cycle. -/
structure Style where
  /-- Fill behind the selected text. -/
  selection : Rgba := .ofStraight ⟨55,126,240,84⟩
  /-- Draw the caret when nothing is selected. `TextEditor.editable` draws it only while it has the
  focus. -/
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

private def glyphsAt (e : EditorLayout lim) (visual : Option (BidiLayout lim))
    (ink : Rgba) : Result (Array OutlineGlyph) := do
  let p := e.paragraph
  if let some b := visual then
    -- Restrict outline work to visible rows. Keep their original positions
    -- and levels, including when the top and bottom rows are clipped.
    let rows := b.rows.filter fun row =>
      let y := row.source.baseline - p.metrics.baseline - b.scroll.y
      y < e.viewport.h && y + p.metrics.height > 0
    let visible := {b with rows}
    return (← visible.paintMirrored (.solid ink)).glyphs
  let origin : Point := ⟨0,0⟩ - e.scroll
  let mut gs := #[]
  for line in p.lines do
    let y := origin.y + line.baseline - p.metrics.baseline
    if y ≥ e.viewport.h then break
    if y + p.metrics.height > 0 then
      gs := (← line.placeGlyphs p.run.fontSize origin gs).2
  return gs

-- The glyphs, caret, selection and IME underline share one visual layout.
private def paintAt (e : EditorLayout lim) (frame : IRect) (s : Scale) (ink : Rgba)
    (style : Style) (marked : Option (Nat × Nat) := none)
    (bidi : Option Bidi.Direction := none) (prior : Option Point := none) :
    Result DisplayList := do
  if frame.IsEmpty then return .container []
  let visual ← bidi.mapM fun dir => BidiLayout.ofEditor {e with scroll := prior.getD e.scroll} dir
  let gs ← glyphsAt e visual ink
  let spans := fun a z => match visual with
    | some b => (b.spans a z).toList
    | none => e.spans a z
  let box := match visual with
    | some b => b.caret
    | none => some e.caret
  let m := Aff.scale s.factor s.factor * Aff.translate frame.x0 frame.y0
  let glyphs := gs.map fun g => {g with placement := g.placement * m}
  let highlights := (spans e.buffer.anchor e.buffer.caret).map fun r => fill (deviceBox s frame r) style.selection
  let caret := if style.showCaret && e.buffer.anchor == e.buffer.caret then
      box.toList.map fun r => fill (deviceBox s frame r) ink
    else []
  let marks := marked.toList.flatMap fun (a,b) =>
    (spans a b).map fun r =>
      let box := deviceBox s frame r
      fill {box with y0 := max box.y0 (box.y1 - 1)} ink
  let result := DisplayList.clip (.rect frame)
    (.container (highlights ++ [.glyphRun glyphs (.solid ink)] ++ marks ++ caret))
  result.validate lim
  return result

/-- Reflow a display-only editor to the assigned pixel extent. -/
def paint (layout : EditorLayout lim) (frame : IRect) (s : Scale) (ink : Rgba)
    (style : Style := {}) : Result DisplayList :=
  let e := layout.resize ⟨dimension s layout.viewport.w frame.width,
    dimension s layout.viewport.h frame.height⟩
  paintAt e frame s ink style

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

-- IME cursors count scalars. Paint at a grapheme boundary even when a
-- composing accent joins an existing base character at the splice.
private def boundary (b : TextBuffer lim) (cursor : Nat) (up : Bool) : Nat := Id.run do
  let mut n := 0
  let mut i := 0
  for g in b.clusters do
    if n == cursor then return i
    n := n + g.length
    if cursor < n then return if up then i+1 else i
    i := i+1
  return i

private def overlay (e : EditorLayout lim) (value : String) (cursor : Nat) :
    Result (EditorLayout lim × Nat × Nat) := do
  let b := e.buffer
  let first := (b.slice 0 b.start).length
  let temporary ← b.apply (.insert value)
  let caret := boundary temporary (first + min value.length cursor) true
  let run := e.paragraph.run
  let preview ← EditorLayout.make run.fonts (temporary.select caret caret) e.viewport
    run.fontSize e.paragraph.style.lineHeight e.scroll
  return (preview,boundary temporary first false,boundary temporary (first + value.length) true)

/-- Paint the committed position or a temporary underlined IME replacement.
If the combined preview exceeds the paragraph budget, keep the committed
geometry. Neither insertion nor history mutation occurs during paint. -/
def retainedWith (binding : EditorBinding lim) (style : Style) (visual : Option EditorVisual)
    (focused : Bool) (size : Size) (frame : IRect) (s : Scale) (ink : Rgba)
    (bidi : Option Bidi.Direction := none) : DisplayList :=
  let visual := visual.filter (·.text == binding.base.buffer.text)
  let prior := visual.map (·.scroll)
  let e := binding.reflow visual size
  let style := {style with showCaret := focused && style.showCaret}
  let preview := do
    let v ← visual
    guard focused
    let (text,cursor) ← v.preedit
    guard (!text.isEmpty)
    (overlay e text cursor).toOption
  let result := match preview with
    | some (tmp,marked) => paintAt tmp frame s ink style (some marked) bidi prior
    | none => paintAt e frame s ink style none bidi prior
  result.toOption.getD (fill {frame with y1 := min frame.y1 (frame.y0 + 2)} (.ofRgb 204 32 32))

/-- Paint an ordinary controlled editor with reference reflow. -/
def retained (base : EditorLayout lim) (style : Style) (visual : Option EditorVisual)
    (focused : Bool) (size : Size) (frame : IRect) (s : Scale) (ink : Rgba)
    (bidi : Option Bidi.Direction := none) : DisplayList :=
  retainedWith (.ofLayout base) style visual focused size frame s ink bidi

/-- Install a certified selector for both live input and retained painting. -/
def editableWith {μ : Type} (label : String) (binding : EditorBinding lim) (onChange : String → μ)
    (style : Style := {}) (bidi : Option Bidi.Direction := none) : View μ :=
  let layout := binding.base
  let control : EditorControl := {
    bidi := bidi
    layout := fun other => if h : lim = other then some (h ▸ layout) else none
    route := fun other =>
      ⟨if h : lim = other then some (h ▸ binding) else none, by
        by_cases h : lim = other
        · subst other; simp [layout]
        · simp [h]⟩
    paint := fun v focus size frame scale ink => retainedWith binding style v focus size frame scale ink bidi }
  .emit {
    kind := .custom "EditableTextEditor"
    props := {
      minimum := layout.viewport, clipped := true, accessibilityLabel := some label
      accessibilityRole := some .textField, accessibilityValue := some layout.buffer.text
      pointer := some fun _ => some .text
      text := layout.buffer.text, editor := some control
      draw := some (fun frame scale ink =>
        let viewport : Size := ⟨dimension scale layout.viewport.w frame.width,
                                dimension scale layout.viewport.h frame.height⟩
        control.paint none false viewport frame scale ink) }
    handlers.onChange := some onChange }

/-- Controlled multiline editor. Rebuild the layout from each accepted
onChange string under the same limits as the runtime. Keep the owner stable
to retain undo, selection and scroll. Plain Tab inserts a tab, Control+Tab
and Shift+Tab leave the editor. Use a new key for a different document.
Set bidi to some .auto, some .ltr or some .rtl for visual movement and hits,
disjoint selection rectangles and mirrored paint. None keeps logical order. -/
def editable {μ : Type} (label : String) (layout : EditorLayout lim) (onChange : String → μ)
    (style : Style := {}) (bidi : Option Bidi.Direction := none) : View μ :=
  editableWith label (.ofLayout layout) onChange style bidi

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
      pointer := some fun _ => some .text
      draw := some (TextEditor.draw layout style) }
    handlers := {onAdjust := onPoint.map (TextEditor.point layout)} }

end LeanGtk
