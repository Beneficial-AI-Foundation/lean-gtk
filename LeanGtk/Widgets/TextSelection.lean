import LeanGtk.Event.Dispatch
import LeanGtk.Event.Gesture.Press
import LeanGtk.Event.Shortcut
import LeanGtk.Text.Navigate
import LeanGtk.Widgets.TextEditor

/-! # Selectable text, captured pointer gestures and navigation (Plan.md §4.4 T-3, §4.6 H-4, H-7)

Keep one State per live text owner. Install handler and bindings in the route
configuration for that presentation. EventDispatch carries pointer phases and
the scoped shortcut table arbitrates keys. Supply monotonic host nanoseconds.
Reset on owner loss or external edits. A selection never changes buffer text.
-/

namespace LeanGtk

namespace TextSelection

open Gesture.Press
variable {lim : Limits} {μ : Type}

/-- Selection expands by whole units when a double or triple press becomes a drag. -/
inductive UnitKind where
  | boundary | word | line
  deriving DecidableEq, Repr

/-- Remember the original range across reversal, even when scrolling. -/
structure Drag where
  stroke : Stroke
  unit : UnitKind
  first : Nat
  last : Nat
  shifted : Bool

/-- A selection model. Supply a fresh layout after text edits. -/
structure State (lim : Limits) where
  layout : EditorLayout lim
  column : Option Len := none
  drag : Option Drag := none
  previous : Option (Stroke × UnitKind) := none

/-- Pointer samples are local to the widget, including captured samples
outside its frame. The size comes from the presented box. -/
inductive Input where
  | pointer (now : Nat) (sample : PointerEvent) (size : Size)
  | navigate (motion : Navigate.Motion) (extend : Bool := false)
  | cancel
  deriving DecidableEq, Repr

/-- Clear capture and click history, retaining the current selected text. -/
def State.reset (s : State lim) : State lim := {layout := s.layout}

private def range (e : EditorLayout lim) (unit : UnitKind) (p : Point) :
    Nat × Nat × Affinity :=
  match unit with
  | .boundary =>
    let (i,a) := (e.hit p).getD (e.buffer.caret,e.affinity)
    (i,i,a)
  | .word =>
    let (i,j) := Navigate.wordRange e p
    (i,j,.upstream)
  | .line =>
    let (i,j) := Navigate.lineRange e p
    (i,j,.upstream)

private def start (s : State lim) (stroke : Stroke) (shift : Bool) (cfg : Config) :
    State lim :=
  let unit := match s.previous with
    | some (prev,u) =>
      if !shift && decide (TapOK cfg prev) && decide (Close cfg prev stroke) then
        match u with
        | .boundary => UnitKind.word
        | .word => .line
        | .line => .boundary
      else .boundary
    | none => .boundary
  let (i,j,a) := range s.layout unit stroke.start.pos
  let anchor := if shift then s.layout.buffer.anchor else i
  let drag : Drag := ⟨stroke,unit,anchor,if shift then anchor else j,shift⟩
  {layout := Navigate.select s.layout ⟨anchor,j,a,none⟩,drag := some drag}

private def track (s : State lim) (drag : Drag) (sample : Sample) (release : Bool)
    (cfg : Config) : State lim := Id.run do
  let stroke := record drag.stroke sample
  if sample.time < drag.stroke.last.time then return s.reset
  let mut layout := s.layout
  -- A down can reveal a distant endpoint. Do not hit-test a stationary
  -- release against the newly scrolled text.
  if sample.pos != drag.stroke.last.pos then
    let (i,j,a) := range layout drag.unit sample.pos
    let pos : Navigate.ResultPosition :=
      if drag.unit == .boundary then ⟨drag.first,j,a,none⟩
      else if i < drag.first then ⟨drag.last,i,.downstream,none⟩
      else ⟨drag.first,max drag.last j,.upstream,none⟩
    layout := Navigate.select layout pos
  if !release then return {layout,drag := some {drag with stroke}}
  let tap := !drag.shifted && decide (TapOK cfg stroke)
  return {layout,previous := if tap then some (stroke,drag.unit) else none}

/-- Single presses place or extend the caret. Subsequent nearby presses
select a word then a row. Use the press policy's duration, gap and slop.
Only a matching primary release finishes capture. -/
def State.step (s : State lim) (input : Input) (cfg : Config := {kind := .doubleTap}) :
    State lim :=
  match input with
  | .cancel => s.reset
  | .navigate command extend =>
    let target := Navigate.target s.layout command extend s.column
    {layout := Navigate.select s.layout target,column := target.column}
  | .pointer now p size =>
    let resized := {s with layout := s.layout.resize size}
    let sample : Sample := ⟨now,p.position⟩
    match p.action,s.drag with
    | .down 1,none => start resized (beginStroke sample) p.modifiers.shift cfg
    | .move,some drag => track resized drag sample false cfg
    | .up 1,some drag => track resized drag sample true cfg
    | _,_ => s

/-- Translate only navigation keys, leaving editing, clipboard, focus and
other shortcuts to their own consumers. Control or Meta is the word/document
modifier and Shift extends. -/
def key (k : KeyEvent) : Option Input := do
  let m := k.modifiers
  guard (k.down && !m.alt && !(m.control && m.meta))
  let primary := m.control || m.meta
  let command ← match k.logical with
    | .left => some (if primary then Navigate.Motion.word .backward else .cluster .backward)
    | .right => some (if primary then .word .forward else .cluster .forward)
    | .home => some (if primary then .document .backward else .lineEdge .backward)
    | .end => some (if primary then .document .forward else .lineEdge .forward)
    | .up => if primary then none else some (.vertical .backward)
    | .down => if primary then none else some (.vertical .forward)
    | .pageUp => if primary then none else some (.page .backward)
    | .pageDown => if primary then none else some (.page .forward)
    | .character c =>
      if primary && !m.shift && !k.repeat && c.toLower == 'a' then some .selectAll else none
    | _ => none
  return .navigate command m.shift

/-- Adapt validated events for a focused editor or its captured pointer.
A reset or repaired release cancels without applying a fabricated position. -/
def event (now : Nat) (origin : Point) (size : Size) (e : Event) : Option Input :=
  if e.raw.resets then some .cancel else
    match e.raw with
    | .pointer p =>
      if e.synthetic then
        if p.action == .up 1 then some .cancel else none
      else
        match p.action with
        | .down 1 | .move | .up 1 =>
          some (.pointer now {p with position := p.position - origin} size)
        | _ => none
    | .key k => if e.synthetic then none else key k
    | _ => none

private def enabled (n : LaidOut μ lim) : Bool :=
  !n.style.disabled && !n.style.hidden && !n.source.props.disabled && !n.source.props.hidden &&
    n.source.props.opacity != 0 && !decide n.visibleFrame.IsEmpty

private def eligible (n : LaidOut μ lim) : Bool :=
  n.source.kind == .custom "SelectableText" || n.source.kind == .custom "TextEditor"

/-- Install in Route.Config.handler. Supply a sender only for participating
owners. The ordinary controls handler still handles all unrelated signals.
Use a TextEditor without a separate onPoint to avoid a second motion callback. -/
def handler (now : Nat) (resolve : NodeId → Option (Input → μ))
    (fallback : EventDispatch.Handler μ lim := EventDispatch.controls) :
    EventDispatch.Handler μ lim := fun target signal slot => Id.run do
  let n := slot.node
  let other := fun _ : Unit => fallback target signal slot
  if slot.phase != .bubble || n.id != target || !eligible n then return other ()
  let some send := resolve target | return other ()
  let translate := fun e => event now n.origin n.box.size e
  let input := match signal with
    | .down 1 p | .up 1 p _ => translate ⟨.pointer p,false⟩
    | .cancel 1 => some Input.cancel
    | .input e => translate e
    | _ => none
  let some i := input | return other ()
  if !enabled n && i != .cancel then return {}
  return {message := some (send i),consumed := true}

/-- Add these to the current presentation's shortcut table. Subtree scope
keeps navigation local to the focused text leaf. -/
def bindings (n : LaidOut μ lim) (send : Input → μ) : List (Shortcut.Binding μ) := Id.run do
  if !eligible n || !enabled n then return []
  let mut out := []
  for logical in [LogicalKey.left,.right,.up,.down,.home,.end,.pageUp,.pageDown,.character 'a'] do
    for shift in [false,true] do
      for mods in [Modifiers.mk shift false false false false false,
          {shift,control := true},{shift,«meta» := true}] do
        let k : KeyEvent := {physical := 0,logical,down := true,modifiers := mods}
        if let some input := key k then
          let b : Shortcut.Binding μ := {
            chord := .ofKey k, scope := .subtree n.id, message := send input
            allowRepeat := (key {k with «repeat» := true}).isSome }
          out := b :: out
  return out.reverse

end TextSelection

/-- Turn a matching Text leaf into a read-only, focusable selection surface.
Prepare the desired type size and viewport with EditorLayout.make. The same
layout paints the glyphs and highlights. A stale layout leaves Text untouched.
Install TextSelection.handler and TextSelection.bindings for input. -/
def ViewM.selectable {μ : Type} {lim : Limits} (v : ViewM μ PUnit) (layout : EditorLayout lim)
    (tint : Rgba := ({} : TextEditor.Style).selection) : View μ :=
  v.mapNodes fun n =>
    if n.kind != .text || n.props.text != layout.buffer.text then n else
    {n with
      kind := .custom "SelectableText"
      props := {n.props with
        minimum := layout.viewport, clipped := true, accessibilityRole := some .staticText
        accessibilityLabel := some (n.props.accessibilityLabel.getD n.props.text)
        draw := some (TextEditor.draw layout {selection := tint,showCaret := false})}
      handlers.onAdjust := some fun _ => none}

end LeanGtk
