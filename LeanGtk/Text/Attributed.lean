import LeanGtk.Text.Render
import LeanGtk.Text.Caret

/-!
# Attributed paragraphs (Plan.md §3.7, §4.4 T-2, T-4, T-6, T-7)

Spans are half-open extended-grapheme ranges over the displayed text. A single
line breaker runs across all styles. Shaping groups adjacent spans with the
same font, so a change of colour or link does not interrupt pair kerning.
-/

namespace LeanGtk
namespace Attributed

private def hostChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.'

private def webTarget (s : String) (skip : Nat) : Bool :=
  let host := ((s.drop skip).takeWhile (fun c => c != '/' && c != '?' && c != '#')).toString
  !host.isEmpty && host.length ≤ 253 && (host.splitOn ".").all fun part =>
    !part.isEmpty && part.length ≤ 63 && !part.startsWith "-" && !part.endsWith "-" &&
      part.toList.all hostChar

/-- Conservative metadata syntax. Accept printable ASCII HTTP(S) with a simple
host and no credentials or port, or a nonempty local fragment. Displaying a
target never opens it. An application must still apply its own navigation policy. -/
def allowedTarget (s : String) : Bool :=
  s.toList.all (fun c => c.toNat > 32 && c.toNat < 127 &&
    !['\\','<','>','"', '\''].contains c) &&
  ((s.startsWith "#" && s.length > 1) ||
   (s.startsWith "https://" && webTarget s 8) || (s.startsWith "http://" && webTarget s 7))

/-- A validated, inert link destination, retaining its original spelling. -/
structure Link where
  private mk ::
  target : String
  allowed : allowedTarget target = true
  deriving Repr, DecidableEq

/-- Check byte length before examining the destination syntax. -/
def Link.parse (lim : Limits) (s : String) : Result Link := do
  lim.check .paragraphBytes s.utf8ByteSize
  if h : allowedTarget s then return ⟨s,h⟩
  throw (.invalidArgument "unsupported link destination")

/-- Families resolve through the caller's parsed face catalog. -/
inductive Family where
  | sans | serif | monospaced
  deriving Repr, DecidableEq

/-- Weight is part of the font selection, independent of decorations. -/
inductive Weight where
  | regular | medium | semibold | bold
  deriving Repr, DecidableEq

/-- Each face request shares the paragraph's logical em size. -/
structure Font where
  family : Family := .sans
  weight : Weight := .regular
  italic : Bool := false
  deriving Repr, DecidableEq

/-- A missing color inherits the foreground supplied at paint time. -/
structure Style where
  font : Font := {}
  color : Option Rgba := none
  link : Option Link := none
  underline : Bool := false
  strike : Bool := false
  deriving Repr, DecidableEq

/-- Half-open range of extended grapheme indices. -/
structure Span where
  start : Nat
  stop : Nat
  style : Style := {}
  deriving Repr, DecidableEq

/-- One fragment of visible text and its style before indexing. -/
structure Piece where
  text : String
  style : Style := {}
  deriving Repr, DecidableEq

end Attributed

/-- A checked paragraph with contiguous style coverage, byte and fan-out limits.
Each link occurrence contributes its destination bytes to the aggregate budget. -/
structure Attributed (lim : Limits) where
  private mk ::
  text : String
  clusters : Array String
  spans : Array Attributed.Span
  partition : clusters = Grapheme.clusters text
  bytes : text.utf8ByteSize ≤ lim.paragraphBytes
  count : spans.size ≤ lim.children
  bounded : ∀ s ∈ spans, s.start < s.stop ∧ s.stop ≤ clusters.size

namespace Attributed
variable {lim : Limits}

private def checked (lim : Limits) (text : String) (cs : Array String)
    (eq : cs = Grapheme.clusters text) (spans : Array Span) : Result (Attributed lim) := do
  let mut n := text.utf8ByteSize
  for s in spans do
    if let some link := s.style.link then
      n := n + link.target.utf8ByteSize
      lim.check .paragraphBytes n
  if h : text.utf8ByteSize ≤ lim.paragraphBytes then
    if c : spans.size ≤ lim.children then
      if b : spans.all (fun s => s.start < s.stop && s.stop ≤ cs.size) then
        return ⟨text,cs,spans,eq,h,c,by simpa using Array.all_eq_true_iff_forall_mem.mp b⟩
      throw (.invalidArgument "invalid grapheme span")
    throw (.limitExceeded .children spans.size lim.children)
  throw (.limitExceeded .paragraphBytes text.utf8ByteSize lim.paragraphBytes)

/-- Check sorted, disjoint, nonempty ranges. Fill any gaps with the base style. -/
def ofSpans (lim : Limits) (text : String) (ranges : Array Span := #[]) (base : Style := {}) :
    Result (Attributed lim) := do
  lim.check .paragraphBytes text.utf8ByteSize
  lim.check .children ranges.size
  let cs := Grapheme.clusters text
  let mut spans := #[]
  let mut i := 0
  for s in ranges do
    if s.start < i || s.stop ≤ s.start || cs.size < s.stop then
      throw (.invalidArgument "overlapping or invalid grapheme span")
    if i < s.start then spans := spans.push (Span.mk i s.start base)
    spans := spans.push s
    lim.check .children spans.size
    i := s.stop
  if i < cs.size then spans := spans.push ⟨i,cs.size,base⟩
  checked lim text cs rfl spans

/-- Check the full string after joining. A boundary inside a combined
character, emoji sequence, flag or CRLF is rejected. -/
def ofPieces (lim : Limits) (pieces : Array Piece) : Result (Attributed lim) := do
  lim.check .children pieces.size
  let mut text := ""
  let mut spans := #[]
  let mut cs := #[]
  for p in pieces do
    lim.check .paragraphBytes (text.utf8ByteSize + p.text.utf8ByteSize)
    if !p.text.isEmpty then
      let start := cs.size
      text := text ++ p.text
      cs := cs ++ Grapheme.clusters p.text
      spans := spans.push (Span.mk start cs.size p.style)
  if h : cs = Grapheme.clusters text then return ← checked lim text cs h spans
  throw (.invalidArgument "style boundary splits an extended grapheme")

/-- Look up semantic metadata at a grapheme. The terminal caret has no style. -/
def styleAt (a : Attributed lim) (index : Nat) : Option Style :=
  (a.spans.find? (fun s => s.start ≤ index && index < s.stop)).map (·.style)


/-- A paragraph with a checked correspondence to its original style ranges.
Use `paragraph` for caret geometry and `paint` for attributed output. -/
structure Layout (lim : Limits) where
  private mk ::
  source : Attributed lim
  paragraph : Paragraph lim
  ordered : (paragraph.lines.flatMap TextLine.clusters).map ShapedCluster.text =
    source.clusters.toList

/-- Even across wrapping and font changes, recovering all displayed graphemes
from the placed lines yields the original string, including hard separators. -/
theorem Layout.text_eq (l : Layout lim) :
    String.join ((l.paragraph.lines.flatMap TextLine.clusters).map ShapedCluster.text) =
      l.source.text := by
  rw [l.ordered,l.source.partition]
  exact (Grapheme.partition _).1

private def groups (a : Attributed lim) : Array Span := Id.run do
  let mut out : Array Span := #[]
  for s in a.spans do
    if let some prior := out.back? then
      if prior.style.font == s.style.font then
        out := out.pop.push {prior with stop := s.stop}
        continue
    out := out.push s
  return out

/-- Shape contiguous font runs, then wrap the complete text. Baselines use
the combined metrics of all distinct font requests. Empty text uses the
default font. The resolver may substitute the closest available face. -/
def layout (a : Attributed lim) (resolve : Font → Fallback lim) (size : Len)
    (style : ParagraphStyle := {}) : Result (Layout lim) := do
  let mut fonts : Array (Face lim) := #[]
  let mut seen : List Font := []
  let mut rev := []
  if a.spans.isEmpty then
    let empty ← shape (resolve {}) size ""
    fonts := #[empty.fonts.primary] ++ empty.fonts.others
  for g in groups a do
    let chain := resolve g.style.font
    if !seen.contains g.style.font then
      lim.check .children (fonts.size + 1 + chain.others.size)
      fonts := fonts.push chain.primary ++ chain.others
      seen := g.style.font :: seen
    let r ← shape chain size (String.join (a.clusters.extract g.start g.stop).toList)
    rev := r.clusters.reverse ++ rev
  let some primary := fonts[0]? | throw (.notFound "attributed paragraph font")
  let r : ShapedRun lim := ⟨⟨primary,fonts.extract 1 fonts.size⟩,size,rev.reverse⟩
  if h : r.clusters.map ShapedCluster.text = a.clusters.toList then
    return ⟨a,Paragraph.layout r style,by rw [Paragraph.partition]; exact h⟩
  throw (.invalidArgument "font run changed grapheme boundaries")

/-- One span clipped to a line. The box covers the logical advance, including
spaces. The clipped line contains only the glyphs of this fragment. -/
structure Fragment (lim : Limits) where
  range : Span
  box : Rect
  line : TextLine lim

/-- Split the ordered spans at actual line breaks, in paragraph-local
coordinates. The span cursor advances monotonically across all lines. -/
def Layout.fragments (l : Layout lim) : Array (Fragment lim) := Id.run do
  let mut result := #[]
  let mut k := 0
  let m := l.paragraph.metrics
  for line in l.paragraph.lines do
    let cs := line.clusters.toArray
    let mut x := line.x
    let top := line.baseline - m.baseline
    let mut start := line.start
    for j in [:cs.size] do
      if line.start + j < start then continue
      let some s := l.source.spans[k]? | break
      let stop := min s.stop (line.start + cs.size)
      let segment : TextLine lim :=
        ⟨start,(cs.extract j (stop-line.start)).toList,x,line.baseline⟩
      let x' := x + segment.width
      result := result.push ⟨⟨start,stop,s.style⟩,⟨x,top,x',top+m.height⟩,segment⟩
      if stop == s.stop then k := k+1
      start := stop
      x := x'
  return result

/-- Hit-test the actual half-open line boxes, excluding the empty space
after a line. The point is relative to the paragraph's paint origin. -/
def Layout.linkAt (l : Layout lim) (point : Point) : Option Link := do
  let f ← l.fragments.find? (fun f => decide (f.box.contains point))
  f.range.style.link

/-- Place and validate attributed glyphs and decorations. The origin is
the paragraph's top left. A missing span colour inherits `foreground`. -/
def Layout.paint (l : Layout lim) (foreground : Rgba) (origin : Point := ⟨0,0⟩) :
    Result DisplayList := do
  let mut rev := []
  let size := l.paragraph.run.fontSize
  let thickness : Len := ⟨max 1 (size.units / 16)⟩
  for f in l.fragments do
    let s := f.range.style
    let paint := Paint.solid (s.color.getD foreground)
    let (_,gs) ← f.line.placeGlyphs size origin
    if !gs.isEmpty then rev := DisplayList.glyphRun gs paint :: rev
    let rule := fun (offset : Len) =>
      let y := origin.y + f.line.baseline + offset
      DisplayList.roundedRect ⟨origin.x+f.box.x0,y,origin.x+f.box.x1,y+thickness⟩ 0 paint
    if f.box.x0 < f.box.x1 then
      if s.underline then rev := rule ⟨size.units / 12⟩ :: rev
      if s.strike then rev := rule ⟨-(size.units / 3)⟩ :: rev
  let out := DisplayList.container rev.reverse
  out.validate lim
  return out

end Attributed
end LeanGtk
