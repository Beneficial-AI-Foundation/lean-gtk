import LeanGtk.Text.Unicode.Bidi
import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Render
import LeanGtk.Text.Edit

/-! # Visual grapheme layout and caret movement (Plan.md §4.4 T-3, T-8)

Run P1–I2 on the full document, L1 on each wrapped paragraph fragment and
L2 on whole shaped graphemes. The first retained scalar sets a grapheme's
level. Formatting-only X9 cells remain editable at zero width and inherit
the preceding level or the paragraph base. Glyphs inside a grapheme keep
their shaping order. The simple shaper has no contextual substitutions,
mark positioning or glyph mirroring. The scalar conformance API is Bidi.Line.

Positions count absolute grapheme boundaries in the source. Cells and stops
are in physical left-to-right order within each line. At a directional seam
both logical positions can share a point and a logical position can have
two points. Keep affinity when moving the selection through such a seam.
-/

namespace LeanGtk
namespace BidiLayout

variable {lim : Limits}

/-- A logical wrapped line with post-L1 levels parallel to its clusters. -/
structure Row (lim : Limits) where
  source : TextLine lim
  levels : Array Bidi.FinalLevel
  rtl : Bool

/-- Effective level at a row-local grapheme offset. -/
def Row.level (r : Row lim) (i : Nat) : Bidi.FinalLevel := r.levels[i]?.getD 0

-- Even when the line breaker does not wrap at a paragraph separator
-- (for example U+001C), L2 must never reverse across that boundary.
private def Row.runs (r : Row lim) : List (List Nat) :=
  let cs := r.source.clusters.toArray
  let cut := fun i _ => cs[i]?.any fun c => c.glyphs.any fun g => Bidi.Class.ofChar g.char == .B
  LineBreak.pack cut (fun _ => 0) 0 (List.range cs.size)

/-- Row-local logical indices in painting order. -/
def Row.order (r : Row lim) : List Nat := r.runs.flatMap (Bidi.reorder r.level)

/-- Every cluster occurs once, including separators, controls and marks. -/
theorem Row.order_perm (r : Row lim) :
    r.order.Perm (List.range r.source.clusters.length) := by
  have aux (runs : List (List Nat)) :
      (runs.flatMap (Bidi.reorder r.level)).Perm runs.flatten := by
    induction runs with
    | nil => exact .nil
    | cons run rest ih =>
      rw [List.flatMap_cons,List.flatten_cons]
      exact (Bidi.reorder_perm _ _).append ih
  have h := aux r.runs
  unfold runs at h
  rw [(LineBreak.pack_spec _ _ _ _).flatten,List.size_toArray] at h
  exact h

/-- The line passed to the glyph painter. Its start still counts logical
clusters. Use the row's cells for all visual hit and caret geometry. -/
def Row.visual (r : Row lim) : TextLine lim :=
  let cs := r.source.clusters.toArray
  {r.source with clusters := r.order.filterMap fun i => cs[i]?}

private theorem indices {α : Type} (xs : List α) :
    (List.range xs.length).filterMap (fun i => xs.toArray[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simpa [Function.comp_def] using congrArg (List.cons x) ih

/-- Reordering for painting preserves the actual shaped clusters. -/
theorem Row.visual_perm (r : Row lim) : r.visual.clusters.Perm r.source.clusters := by
  have h := r.order_perm.filterMap (fun i => r.source.clusters.toArray[i]?)
  rw [indices] at h
  exact h

/-- An edge in unscrolled paragraph coordinates, on the line baseline. -/
structure Stop where
  index : Nat
  affinity : Affinity
  point : Point
  deriving DecidableEq, Repr

/-- An indivisible visual cell with an absolute logical grapheme index. -/
structure Cell where
  index : Nat
  left : Len
  right : Len
  rtl : Bool
  hard : Bool
  deriving DecidableEq, Repr

/-- The advance of each cell is exactly the advance consumed by painting. -/
def Row.cells (r : Row lim) : Array Cell := Id.run do
  let mut out := #[]
  let mut x := r.source.x
  let cs := r.source.clusters.toArray
  for i in r.order do
    let some c := cs[i]? | continue
    let right := x + (⟨c.advance⟩ : Len)
    out := out.push (Cell.mk (r.source.start+i) x right ((r.level i).val % 2 == 1) c.hardBreak)
    x := right
  return out

private def push (out : Array Stop) (s : Stop) : Array Stop :=
  if out.back?.any (fun x => x.index == s.index && x.point == s.point) then out else out.push s

/-- Keep both sides of a directional seam. Coalesce adjacent copies of the
same boundary at the same point. After a hard break use the next row. -/
def Row.stops (r : Row lim) : Array Stop := Id.run do
  let y := r.source.baseline
  let mut out := #[]
  for c in r.cells do
    let before : Stop := ⟨c.index,.downstream,⟨if c.rtl then c.right else c.left,y⟩⟩
    let after : Stop := ⟨c.index+1,.upstream,⟨if c.rtl then c.left else c.right,y⟩⟩
    if c.hard then out := push out before
    else if c.rtl then out := push (push out after) before
    else out := push (push out before) after
  if out.isEmpty then return #[⟨r.source.start,.downstream,⟨r.source.x,y⟩⟩]
  return out

-- Walk the shaped records and the resolved scalar paragraphs together.
-- Cache one L1 slice per intersection. CRLF is one grapheme but two B
-- scalars, so even that boundary must advance the paragraph cursor twice.
private def makeRows (p : Paragraph lim) (resolved : Array Bidi.Resolved) :
    Array (Row lim) := Id.run do
  let mut out := #[]
  let mut paragraph := 0
  let mut scalar := 0
  for line in p.lines do
    let stop := line.clusters.foldl (fun n c => n + c.glyphs.length) scalar
    let rtl := resolved[paragraph]?.any (·.source.base.val == 1)
    let x := if rtl then max 0 (p.size.w - line.width) else line.x
    let mut levels := #[]
    let mut previous : Bidi.FinalLevel := 0
    let mut slice : Option Bidi.Line := none
    for c in line.clusters do
      let mut level := none
      for _ in c.glyphs do
        let some part := resolved[paragraph]? | break
        let i := scalar - part.source.start
        if slice.isNone then
          slice := some (part.line i (stop - part.source.start))
          previous := if part.source.base.val == 1 then 1 else 0
        if level.isNone then level := slice.bind (·.levelAt i)
        scalar := scalar + 1
        if i+1 == part.source.items.size then
          paragraph := paragraph+1
          slice := none
      previous := level.getD previous
      levels := levels.push previous
    out := out.push (Row.mk {line with x} levels rtl)
  return out

end BidiLayout

/-- Visual geometry for an editable buffer. Retain the logical editor layout
for reflow, and use the visual rows for painting, hit testing and movement. -/
structure BidiLayout (lim : Limits) where
  buffer : TextBuffer lim
  source : Paragraph lim
  viewport : Size
  paragraphs : Array Bidi.Resolved
  rows : Array (BidiLayout.Row lim)
  row : Nat
  slot : Nat
  scroll : Point

namespace BidiLayout

variable {lim : Limits}

/-- The selected edge, before viewport scrolling. -/
def current (b : BidiLayout lim) : Option Stop :=
  b.rows[b.row]?.bind (fun r => r.stops[b.slot]?)

private def geometry (b : BidiLayout lim) (r : Row lim) (stop : Stop) : Rect :=
  let x := min stop.point.x (max 0 (max b.viewport.w r.source.width - 1))
  let y := stop.point.y - b.source.metrics.baseline
  .ofOriginSize ⟨x,y⟩ ⟨1,b.source.metrics.height⟩

/-- A one-pixel caret rectangle in viewport coordinates. -/
def caret (b : BidiLayout lim) : Option Rect := do
  let r ← b.rows[b.row]?
  let rect := b.geometry r (← b.current)
  return ⟨rect.x0-b.scroll.x,rect.y0-b.scroll.y,rect.x1-b.scroll.x,rect.y1-b.scroll.y⟩

private def choose (b : BidiLayout lim) (row slot : Nat) (extend : Bool) :
    BidiLayout lim := Id.run do
  let some r := b.rows[row]? | return b
  let some s := r.stops[slot]? | return b
  let buffer := b.buffer.select (if extend then b.buffer.anchor else s.index) s.index
  let box := b.geometry r s
  let scroll : Point :=
    ⟨EditorLayout.reveal b.scroll.x (max 1 r.source.width) b.viewport.w box.x0 box.x1,
     EditorLayout.reveal b.scroll.y b.source.size.h b.viewport.h box.y0 box.y1⟩
  return {b with buffer,row,slot,scroll}

/-- Choose a logical boundary and side. A coincident upstream/downstream
pair has only one slot. Out-of-range requests clamp at the buffer end. -/
def place (b : BidiLayout lim) (index : Nat) (affinity : Affinity := .downstream)
    (extend := false) : BidiLayout lim := Id.run do
  let target := min index b.buffer.length
  let mut fallback := none
  for r in b.rows, i in [:b.rows.size] do
    let stops := r.stops
    for s in stops, j in [:stops.size] do
      if s.index != target then continue
      if s.affinity == affinity then return choose b i j extend
      fallback := some (i,j)
  let some (i,j) := fallback | return b
  return choose b i j extend

/-- Reuse the editor's shaping and wrap choices. The editor must describe
its own buffer, as supplied by EditorLayout.make and EditorLayout.resize. -/
def ofEditor (e : EditorLayout lim) (direction : Bidi.Direction := .auto) :
    Result (BidiLayout lim) := do
  let paragraphs ← Bidi.resolveString lim e.buffer.text direction
  let b : BidiLayout lim :=
    ⟨e.buffer,e.paragraph,e.viewport,paragraphs,makeRows e.paragraph paragraphs,0,0,e.scroll⟩
  return b.place e.buffer.caret e.affinity true

/-- Reflow a buffer and resolve all hard paragraphs independently. -/
def make (fonts : Fallback lim) (buffer : TextBuffer lim) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) (direction : Bidi.Direction := .auto) :
    Result (BidiLayout lim) := do
  ofEditor (← EditorLayout.make fonts buffer viewport fontSize lineHeight previous affinity) direction

/-- Reuse P1–I2 and shaping on resize. New wrap intervals require fresh L1–L2. -/
def resize (b : BidiLayout lim) (size : Size) : BidiLayout lim :=
  let viewport : Size := ⟨max 0 size.w,max 0 size.h⟩
  let source := Paragraph.layout b.source.run {b.source.style with width := some viewport.w}
  let affinity := (b.current.map Stop.affinity).getD .downstream
  let next := {b with source,viewport,rows := makeRows source b.paragraphs}
  next.place b.buffer.caret affinity true

/-- Move physically left (backward) or right (forward). Enter the next
row at its leading edge when passing the trailing edge, and vice versa.
At seams, coincident stops with different logical indices remain reachable. -/
def move (b : BidiLayout lim) (dir : EditDirection) (extend := false) :
    BidiLayout lim := Id.run do
  let some r := b.rows[b.row]? | return b
  let right := dir == .forward
  if right && b.slot+1 < r.stops.size then return choose b b.row (b.slot+1) extend
  if !right && b.slot > 0 then return choose b b.row (b.slot-1) extend
  let next := right != r.rtl
  if !next && b.row == 0 then return b
  let i := if next then b.row+1 else b.row-1
  let some dest := b.rows[i]? | return b
  let j := if next == dest.rtl then dest.stops.size-1 else 0
  return choose b i j extend

/-- Closest visual boundary on the pointed row, clamping captured pointers
outside the viewport. Equal distances prefer the physical left edge. -/
def hit (b : BidiLayout lim) (point : Point) : Option Stop := do
  let p := point + b.scroll
  let i := (p.y.units / b.source.metrics.height.units).toNat
  let r ← b.rows[min i (b.rows.size-1)]?
  let stops := r.stops
  let mut best ← stops[0]?
  for s in stops do
    if (p.x.units-s.point.x.units).natAbs < (p.x.units-best.point.x.units).natAbs then best := s
  return best

/-- Visible selected cells. Discontiguous visual regions never include
intervening unselected text. A hard separator receives a narrow highlight. -/
def spans (b : BidiLayout lim) (a z : Nat) : Array Rect := Id.run do
  let mut out := #[]
  let clip : Rect := .ofOriginSize ⟨0,0⟩ b.viewport
  for r in b.rows do
    let y := r.source.baseline - b.source.metrics.baseline - b.scroll.y
    if y ≥ b.viewport.h then break
    if y+b.source.metrics.height ≤ 0 then continue
    for c in r.cells do
      if c.index < min a z || c.index ≥ max a z then continue
      let extra := if c.hard then max 1 (⟨b.source.run.fontSize.units / 3⟩ : Len) else 0
      let x := c.left - b.scroll.x
      let right := c.right - b.scroll.x
      let rect := clip.inter ⟨if c.rtl then x-extra else x,y,
        if c.rtl then right else right+extra,y+b.source.metrics.height⟩
      if !decide rect.IsEmpty then out := out.push rect
  return out

/-- Paint with the very same rows used by visual hit testing. Supply the
viewport's upper left corner and apply the viewport clip at composition. -/
def paint (b : BidiLayout lim) (ink : Paint) (origin : Point := ⟨0,0⟩) : Result TextPaint :=
  let visual := {b.source with lines := b.rows.toList.map Row.visual}
  visual.paint ink (origin - b.scroll)

/-- Visual arrows only select whole graphemes in the original text. -/
theorem move_valid (b : BidiLayout lim) (dir : EditDirection) (extend : Bool) :
    (b.move dir extend).buffer.text = b.buffer.text ∧ (b.move dir extend).buffer.Valid := by
  refine ⟨?_,TextBuffer.valid _⟩
  have keep (i j : Nat) : (b.choose i j extend).buffer.text = b.buffer.text := by
    simp only [choose,Id.run,pure]
    split <;> try rfl
    split <;> rfl
  simp only [move,Id.run,pure]
  split <;> try rfl
  split <;> try apply keep
  split <;> try apply keep
  split <;> try rfl
  split <;> first | rfl | apply keep

end BidiLayout
end LeanGtk
