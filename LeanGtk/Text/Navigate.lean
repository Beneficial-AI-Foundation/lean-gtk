import LeanGtk.Text.Edit
import LeanGtk.Text.EditorLayout

/-! # Grapheme and visual-line navigation (Plan.md §4.4 T-3, T-6)

Offsets count extended graphemes. Horizontal movement uses the buffer's logical
order. Vertical movement follows the editor's wrapped rows, retaining the desired
horizontal position in paragraph coordinates across shorter rows and scrolling.
-/

namespace LeanGtk.Navigate

variable {lim : Limits}

/-- Movement independent of platform key names. A page is at least one line. -/
inductive Motion where
  | cluster (direction : EditDirection)
  | word (direction : EditDirection)
  | lineEdge (direction : EditDirection)
  | vertical (direction : EditDirection)
  | page (direction : EditDirection)
  | document (direction : EditDirection)
  | selectAll
  deriving DecidableEq, Repr

/-- Selection endpoints plus desired vertical-motion column. -/
structure ResultPosition where
  anchor : Nat
  caret : Nat
  affinity : Affinity := .downstream
  column : Option Len := none
  deriving DecidableEq, Repr

/-- Feed the edit history a range command without changing text. -/
def ResultPosition.edit (r : ResultPosition) : Edit := .select r.anchor r.caret

/-- Keep the same shaping and reveal only the moving end. In particular,
a distant anchor must not cause an intermediate scroll to the other end. -/
def select (e : EditorLayout lim) (r : ResultPosition) : EditorLayout lim :=
  let next := {e with buffer := e.buffer.select r.anchor r.caret}
  next.move r.caret r.affinity true

/-- Even a caller-supplied position cannot change text or split a grapheme. -/
theorem select_valid (e : EditorLayout lim) (r : ResultPosition) :
    (select e r).buffer.text = e.buffer.text ∧ (select e r).buffer.Valid :=
  ⟨rfl,TextBuffer.valid _⟩

/-- Find the visual line under a local point. Captured pointers above or below
the document resolve to the first or last row. -/
def lineAt (e : EditorLayout lim) (point : Point) : Option (TextLine lim) :=
  let lines := e.paragraph.lines
  let index := ((point.y + e.scroll.y).units / e.paragraph.metrics.height.units).toNat
  lines[min index (lines.length - 1)]?

private def contentEnd (l : TextLine lim) : Nat :=
  l.start + l.clusters.length - (if l.clusters.getLast?.any ShapedCluster.hardBreak then 1 else 0)

/-- A triple click includes the terminating separator of a hard line. -/
def lineRange (e : EditorLayout lim) (point : Point) : Nat × Nat :=
  match lineAt e point with
  | none => (0,0)
  | some l => (l.start,l.start + l.clusters.length)

private inductive Group where
  | word | space | single
  deriving DecidableEq

-- Same word characters as TextBuffer.move. Punctuation and non-word
-- symbols select one grapheme rather than joining unrelated emoji.
private def group (g : String) : Group :=
  let cat := Unicode.generalCategory g.front.toNat
  if cat.startsWith "L" || cat.startsWith "M" || cat.startsWith "N" || cat == "Pc" then .word
  else if cat == "Zs" || g == "\t" then .space else .single

private def firstOf (gs : Array String) (kind : Group) : Nat → Nat
  | 0 => 0
  | i+1 => if gs[i]?.any (group · == kind) then firstOf gs kind i else i+1

private def after (gs : Array String) (kind : Group) (i : Nat) : Nat :=
  if h : i < gs.size then
    if group gs[i] == kind then after gs kind (i+1) else i
  else i
termination_by gs.size - i

-- Use the glyph cell, including its right half. The nearest insertion
-- position alone could select the next word or an adjacent space.
private def cell (l : TextLine lim) (x : Len) : Nat := Id.run do
  let mut edge := l.x
  let mut i := l.start
  for c in l.clusters do
    edge := edge + ⟨c.advance⟩
    if x < edge then return i
    i := i + 1
  return max l.start (contentEnd l - 1)

/-- Expand a logical grapheme index to its word, space run or single symbol.
The caller can obtain the index from a reordered visual cell. -/
def wordRangeAt (b : TextBuffer lim) (i : Nat) : Nat × Nat := Id.run do
  let gs := b.clusters
  let some g := gs[i]? | return (gs.size,gs.size)
  let kind := group g
  if kind == .single then return (i,i+1)
  return (firstOf gs kind i,after gs kind (i+1))

/-- Double-click word, space run, single symbol or blank line separator. -/
def wordRange (e : EditorLayout lim) (point : Point) : Nat × Nat :=
  match lineAt e point with
  | none => (0,0)
  | some l => wordRangeAt e.buffer (cell l (point.x + e.scroll.x))

private def vertical (e : EditorLayout lim) (dir : EditDirection) (rows : Nat)
    (preferred : Option Len) : Nat × Affinity × Option Len := Id.run do
  let p := e.paragraph
  let some current := p.caretAt e.buffer.caret e.affinity
    | return (e.buffer.caret,e.affinity,preferred)
  let x := preferred.getD current.point.x
  let dy := (rows : Int) * p.metrics.height
  let center := e.caret.y0 + ⟨p.metrics.height.units / 2⟩
  let y := if dir == .forward then center + dy else center - dy
  if y + e.scroll.y < 0 then return (0,.downstream,some x)
  if y + e.scroll.y ≥ p.size.h then return (e.buffer.length,.downstream,some x)
  let some (i,a) := e.hit ⟨x - e.scroll.x,y⟩ | return (e.buffer.caret,e.affinity,some x)
  return (i,a,some x)

private def horizontal (e : EditorLayout lim) (unit : MoveUnit) (d : EditDirection)
    (extend : Bool) : Nat × Affinity × Option Len :=
  let b := (e.buffer.apply (.move unit d extend)).toOption.getD e.buffer
  (b.caret,if d == EditDirection.backward then .upstream else .downstream,none)

/-- Compute a movement for navigation or editing. Home and End stay on the
current visual line. End excludes hard breaks and uses upstream affinity at
a soft wrap. Only repeated vertical movements retain the column. -/
def target (e : EditorLayout lim) (motion : Motion) (extend : Bool := false)
    (preferred : Option Len := none) : ResultPosition :=
  let (i,a,column) := match motion with
    | .cluster d => horizontal e .cluster d extend
    | .word d => horizontal e .word d extend
    | .vertical d => vertical e d 1 preferred
    | .page d =>
      let rows := e.viewport.h.units.toNat / e.paragraph.metrics.height.units.toNat
      vertical e d (max 1 rows) preferred
    | .lineEdge d =>
      match lineAt e e.caret.origin with
      | none => (0,.downstream,none)
      | some line =>
        if d == EditDirection.backward then (line.start,.downstream,none)
        else (contentEnd line,if contentEnd line == line.start then .downstream else .upstream,none)
    | .document d => (if d == EditDirection.backward then 0 else e.buffer.length,.downstream,none)
    | .selectAll => (e.buffer.length,.downstream,none)
  let anchor := if motion == Motion.selectAll then 0 else if extend then e.buffer.anchor else i
  ⟨anchor,i,a,column⟩

end LeanGtk.Navigate
