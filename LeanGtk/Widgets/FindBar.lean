import LeanGtk.Text.Search
import LeanGtk.Widgets.TextEditor
import LeanGtk.Widgets.TextField
import LeanGtk.Widgets.Toggle
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers

/-!
# Find bar and editor highlights (Plan.md §4.4 T-3, T-6, §5.5, R-PDF-6)

Store one State per document. Reuse it for navigation. Apply actions against
the current buffer and refresh after edits. Geometry is in the same scrolled
logical viewport as EditorLayout.spans. A single sweep handles all hits.
-/

namespace LeanGtk
namespace FindBar
variable {lim : Limits} {μ : Type}

/-- Pure requests from the field, navigation controls and document shortcuts. -/
inductive Action where
  /-- Search for another text. -/
  | change (query : String)
  /-- Switch between exact search and search that ignores ASCII letter case. -/
  | matchCase (enabled : Bool)
  /-- Go to the next match, from the last one to the first. -/
  | next
  /-- Go to the match before, from the first one to the last. -/
  | previous
  /-- Hide the bar and the highlights, and keep the query. -/
  | close
  /-- Show the bar again. -/
  | «open»
  /-- Search again if the text has changed. The bar stays shown or hidden. -/
  | refresh
  deriving DecidableEq, Repr

/-- Cached matches for one text snapshot. The index is zero-based. -/
structure State (lim : Limits) where
  /-- The matches, with the text and the query that they belong to. -/
  results : TextSearch.Results lim
  /-- Position of the current match in `results.hits`. Zero if there are no matches. -/
  index : Nat := 0
  /-- Whether the bar and the highlights are shown. -/
  visible : Bool := true

/-- Build a new find session. With a nonempty result the first hit is active. -/
def start (b : TextBuffer lim) (query : String := "") (mode : TextSearch.Mode := .exact) :
    Result (State lim) := do
  return {results := ← TextSearch.find b query mode}

/-- Active hit for navigation or placement in a document-specific view. -/
def State.current (s : State lim) : Option TextSearch.Range :=
  if s.visible then s.results.hits[s.index]? else none

/-- Empty field, no results and an active result have distinct status labels. -/
def State.status (s : State lim) : String :=
  if s.results.query.isEmpty then ""
  else if s.current.isNone then "No matches"
  else s!"{s.index+1} of {s.results.hits.size}"

/-- Recompute on text or query changes. Otherwise wrap in either direction
without shaping or rescanning. Closing hides highlights and retains the query. -/
def State.update (s : State lim) (b : TextBuffer lim) (a : Action) : Result (State lim) := do
  let query := match a with | .change q => q | _ => s.results.query
  let mode := match a with
    | .matchCase enabled => if enabled then TextSearch.Mode.exact else .ignoreAsciiCase
    | _ => s.results.mode
  let t ← if s.results.source.text != b.text || query != s.results.query || mode != s.results.mode
    then start b query mode else pure s
  let n := t.results.hits.size
  let index := if n == 0 then 0 else match a with
    | .next => (t.index+1) % n
    | .previous => (t.index+n-1) % n
    | _ => t.index % n
  let visible := match a with
    | .close => false
    | .refresh => s.visible
    | _ => true
  return {t with index,visible}

/-- Select the active hit and scroll its trailing endpoint into view.
Upstream affinity keeps an end at a soft wrap on the matched line. -/
def State.reveal (s : State lim) (e : EditorLayout lim) : Result (EditorLayout lim) := do
  let some h := s.current | return e
  if s.results.source.text != e.buffer.text then throw (.invalidArgument "stale search results")
  return (e.move h.start).move h.stop .upstream true

/-- A clipped logical line fragment, tagged with its zero-based match number. -/
structure Highlight where
  hit : Nat
  box : Rect
  deriving Repr, DecidableEq

/-- All visible fragments. Walk hits and clusters in order, without walking
every line for every hit. A hard separator contributes a short visible cell.
A soft wrap splits a hit but contributes no extra advance. -/
def State.highlights (s : State lim) (e : EditorLayout lim) : Result (Array Highlight) := do
  if !s.visible then return #[]
  if s.results.source.text != e.buffer.text then throw (.invalidArgument "stale search results")
  let hits := s.results.hits
  let clip : Rect := .ofOriginSize ⟨0,0⟩ e.viewport
  let mut out := #[]
  let mut k := 0
  for line in e.paragraph.lines do
    let y := line.baseline - e.paragraph.metrics.baseline - e.scroll.y
    let bottom := y + e.paragraph.metrics.height
    if y ≥ e.viewport.h || k ≥ hits.size then break
    if bottom ≤ 0 then continue
    for j in [k:hits.size] do
      if hits[j]?.any (·.stop > line.start) then break
      k := k+1
    let last := line.start + line.clusters.length
    if !hits[k]?.any (·.start < last) then continue
    let mut x := line.x - e.scroll.x
    let mut left := x
    let mut i := line.start
    for g in line.clusters do
      let some hit := hits[k]? | break
      if hit.start ≥ last then break
      if i == hit.start then left := x
      x := x + (⟨g.advance⟩ : Len)
      i := i+1
      if i == hit.stop || i == last then
        let newline := i == last && g.hardBreak
        let extra := if newline then max 1 (⟨e.paragraph.run.fontSize.units / 3⟩ : Len) else 0
        let x0 := if newline && left == e.viewport.w then left - 1 else left
        let box := clip.inter ⟨x0,y,max (x0+1) (x+extra),bottom⟩
        if !decide box.IsEmpty then
          lim.check .children (out.size+1)
          out := out.push ⟨k,box⟩
        if i == hit.stop then k := k+1
  return out

/-- Translucent fills for inactive and active results, below editor ink. -/
structure Style where
  other : Rgba := .ofStraight ⟨255,207,26,108⟩
  current : Rgba := .ofStraight ⟨246,125,30,168⟩

/-- Standalone clipped layer for document or editor views. Supply the
logical viewport-local boxes with their corresponding hit numbers. -/
def overlay (lim : Limits) (highlights : Array Highlight) (active : Nat)
    (frame : IRect) (scale : Scale) (style : Style := {}) : Result DisplayList := do
  lim.check .children highlights.size
  let mut rev := []
  for h in highlights do
    if h.box.IsEmpty || h.box.x1 ≤ 0 || h.box.x0.toRat * scale.factor ≥ frame.width then continue
    let x := min (frame.x1-1) (frame.x0 + scale.edge h.box.x0)
    let right := max (x+1) (frame.x0 + scale.edge h.box.x1)
    let rect : Rect := ⟨.ofPx x,.ofPx (frame.y0 + scale.edge h.box.y0),
      .ofPx right,.ofPx (frame.y0 + scale.edge h.box.y1)⟩
    let color := if h.hit == active then style.current else style.other
    rev := DisplayList.roundedRect rect 0 (.solid color) :: rev
  let layer := DisplayList.clip (.rect frame) (.container rev.reverse)
  layer.validate lim
  return layer


private def dimension (scale : Scale) (logical : Len) (pixels : Int) : Len :=
  if scale.edge logical == pixels then logical else .ofRat ((pixels : Rat) / scale.factor)

/-- Reflow at the actual frame before placing hits. Selection and text ink
are painted above the search fills, sharing the same device clip and scale. -/
def State.paint (s : State lim) (layout : EditorLayout lim) (frame : IRect) (scale : Scale)
    (ink : Rgba) (style : Style := {}) (editorStyle : TextEditor.Style := {}) :
    Result DisplayList := do
  if frame.IsEmpty || !s.visible || s.results.hits.isEmpty then
    return ← TextEditor.paint layout frame scale ink editorStyle
  let e := layout.resize ⟨dimension scale layout.viewport.w frame.width,
    dimension scale layout.viewport.h frame.height⟩
  let marks ← overlay lim (← s.highlights e) s.index frame scale style
  let text ← TextEditor.paint e frame scale ink editorStyle
  let result := DisplayList.container [marks,text]
  result.validate lim
  return result

/-- The ordinary editor leaf with its point handler and accessible content
intact. Stale or over-budget highlights fall back to an unmarked editor.
Use `State.paint` directly for detailed errors. -/
def State.editor (s : State lim) (label : String) (e : EditorLayout lim)
    (onPoint : Option (Nat → Affinity → μ) := none) (style : Style := {})
    (editorStyle : TextEditor.Style := {}) : View μ :=
  let draw := fun frame scale ink =>
    match s.paint e frame scale ink style editorStyle with
    | .ok d => d
    | .error _ => TextEditor.draw e editorStyle frame scale ink
  (TextEditor label e onPoint editorStyle).mapNodes fun node =>
    {node with props.draw := some draw}

end FindBar

/-- Single-line query field, result count, case setting and navigation.
Route emitted actions through `FindBar.State.update`. Closing removes the
bar from the tree until the host sends `.open`. -/
def FindBar {lim : Limits} {μ : Type} (s : FindBar.State lim) (send : FindBar.Action → μ) :
    ViewM μ PUnit := do
  if !s.visible then return ⟨⟩
  HStack (spacing := 6) do
    TextField.singleLine "Find" ⟨s.results.query,fun q => send (.change q)⟩
      |>.accessibilityLabel "Find in document"
    Text s.status |>.monospacedDigits
    Checkbox "Match case" ⟨s.results.mode == .exact,fun on => send (.matchCase on)⟩
    Button "Previous" (send .previous) |>.disabled s.results.hits.isEmpty
    Button "Next" (send .next) |>.disabled s.results.hits.isEmpty
    Button "Close" (send .close) |>.accessibilityLabel "Close find bar"

end LeanGtk
