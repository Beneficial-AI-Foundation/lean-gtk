import LeanGtk.Event.Gesture.Press
import LeanGtk.Text.Navigate

/-! # Pointer and keyboard selection (Plan.md §4.4 T-3, §4.6 H-4, H-7)

Maintain one selection state per editor lifetime. Supply monotone host
nanoseconds for repeated clicks. Reset on owner loss or external edits.
-/

namespace LeanGtk.TextSelection

open Gesture.Press
variable {lim : Limits}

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

/-- A presentation-specific lookup into logical source graphemes. -/
abbrev RangeAt (lim : Limits) :=
  EditorLayout lim → UnitKind → Point → Nat × Nat × Affinity

private def start (range : RangeAt lim) (s : State lim) (stroke : Stroke) (shift : Bool) (cfg : Config) :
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

private def track (range : RangeAt lim) (s : State lim) (drag : Drag) (sample : Sample) (release : Bool)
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
def State.stepWith (s : State lim) (input : Input) (range : RangeAt lim)
    (cfg : Config := {kind := .doubleTap}) :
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
    | .down 1,none => start range resized (beginStroke sample) p.modifiers.shift cfg
    | .move,some drag => track range resized drag sample false cfg
    | .up 1,some drag => track range resized drag sample true cfg
    | _,_ => s

/-- Use logical layout geometry for ordinary selectable text. -/
def State.step (s : State lim) (input : Input) (cfg : Config := {kind := .doubleTap}) :
    State lim :=
  s.stepWith input range cfg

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

end LeanGtk.TextSelection
