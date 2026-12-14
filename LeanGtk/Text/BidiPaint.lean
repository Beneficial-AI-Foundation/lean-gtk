import LeanGtk.Text.BidiLayout
import LeanGtk.Text.Unicode.Mirroring

/-!
# Mirrored visual glyphs (Plan.md §4.4 T-8)

Apply [UAX #9 L4](https://www.unicode.org/reports/tr9/#L4) to the post-L1
levels used by BidiLayout. As in Row.cells, the first retained scalar gives
the direction of the entire grapheme. This targets BidiLayout.make's simple
scalar shaping. Contextual shaping across reordered cells is out of scope.

Only the painted form changes. Use the source face's own counterpart when
possible, preserving e.g. italic slant. If the partner has no cmap entry or
Unicode lists no partner, reflect about the middle of the original advance.
Never turn a missing-glyph box into a different character.
-/

namespace LeanGtk.BidiLayout

variable {lim : Limits}

/-- A paint-only choice, retaining all source and metric information. -/
structure MirrorGlyph (lim : Limits) where
  source : ShapedGlyph lim
  gid : Nat
  reflect : Bool

/-- Select a counterpart only for a present, visible glyph at an odd level. -/
def mirrorGlyph (level : Bidi.FinalLevel) (g : ShapedGlyph lim) : MirrorGlyph lim :=
  let keep : MirrorGlyph lim := ⟨g,g.gid,false⟩
  if level.val % 2 == 0 || !g.visible || g.missing then keep else
  match Bidi.mirror g.char.toNat with
  | none => keep
  | some .reflect => ⟨g,g.gid,true⟩
  | some (.partner cp) =>
    match g.face.glyphOfUnicode cp with
    | some gid => ⟨g,gid,false⟩
    | none => ⟨g,g.gid,true⟩

/-- A mirror lookup never modifies the underlying scalar, advance or face. -/
theorem mirrorGlyph_source (level : Bidi.FinalLevel) (g : ShapedGlyph lim) :
    (mirrorGlyph level g).source = g := by
  unfold mirrorGlyph
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rfl
    · split <;> rfl

/-- Visual paint order, using each cell's logical index for its level. -/
def Row.mirrorPlan (r : Row lim) : List (MirrorGlyph lim) :=
  let cs := r.source.clusters.toArray
  r.order.flatMap fun i =>
    match cs[i]? with
    | none => []
    | some c => c.glyphs.map (mirrorGlyph (r.level i))

/-- All visual records, including controls and zero-width marks, still occur
in exactly the order and with exactly the widths used by hit testing. -/
theorem Row.mirrorPlan_source (r : Row lim) :
    r.mirrorPlan.map MirrorGlyph.source = r.visual.glyphs := by
  simp only [mirrorPlan, TextLine.glyphs, visual]
  generalize r.order = order
  induction order with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.filterMap_cons]
    cases r.source.clusters.toArray[i]? <;> simp [List.map_map, Function.comp_def, mirrorGlyph_source]

/-- Map the glyph outline about the source cell's vertical midline when
a reflected fallback is needed. The font's y direction stays unchanged. -/
def MirrorGlyph.placement (g : MirrorGlyph lim) (size : Len) (pen : Point) : Aff :=
  let t := g.source.placement size pen
  if !g.reflect then t else
  let width : Len := ⟨g.source.advance⟩
  { t with a := -t.a, b := -t.b, e := 2 * pen.x.toRat + width.toRat - t.e }

private def add (g : MirrorGlyph lim) (size : Len) (pen : Point) (out : Array OutlineGlyph) :
    Result (Array OutlineGlyph) := do
  if !g.source.visible then return out
  let outline ← g.source.face.outline g.gid
  if outline.path.cmds.isEmpty then return out
  return out.push ⟨outline.path, g.placement size pen⟩

private def draw (size y : Len) (gs : List (MirrorGlyph lim)) (x : Len)
    (out : Array OutlineGlyph) : Result (Len × Array OutlineGlyph) :=
  match gs with
  | [] => .ok (x,out)
  | g :: rest =>
    match add g size ⟨x,y⟩ out with
    | .error e => .error e
    | .ok next => draw size y rest ⟨x.units + g.source.advance⟩ next

private theorem draw_end (size y : Len) (gs : List (MirrorGlyph lim)) (x : Len)
    (out : Array OutlineGlyph) {res : Len × Array OutlineGlyph}
    (h : draw size y gs x out = .ok res) :
    res.1.units = x.units + (((gs.map MirrorGlyph.source).map ShapedGlyph.advance).sum : Nat) := by
  induction gs generalizing x out with
  | nil => simp [draw] at h; subst res; simp
  | cons g rest ih =>
    rw [draw] at h
    split at h
    · contradiction
    · rw [ih _ _ h]
      simp [Int.add_assoc]

/-- Place a visual row from the same baseline and x origin as Row.cells. -/
def Row.placeMirrored (r : Row lim) (size : Len) (origin : Point)
    (out : Array OutlineGlyph := #[]) : Result (Len × Array OutlineGlyph) :=
  draw size (origin.y + r.source.baseline) r.mirrorPlan (origin.x + r.source.x) out

/-- Even if the partner has different font metrics, the final pen consumes
the exact width of the original visual line. -/
theorem Row.placeMirrored_end (r : Row lim) (size : Len) (origin : Point)
    (out : Array OutlineGlyph) {res : Len × Array OutlineGlyph}
    (h : r.placeMirrored size origin out = .ok res) :
    res.1 = origin.x + r.source.x + r.visual.width := by
  have e := draw_end size (origin.y + r.source.baseline) r.mirrorPlan (origin.x + r.source.x) out h
  rw [r.mirrorPlan_source, ← r.visual.advance_glyphs] at e
  exact Coord.key_inj _ _ e

/-- Paint L4 forms without replacing the editor's logical text or layout.
As with BidiLayout.paint, clip the returned paint to the viewport. -/
def paintMirrored (b : BidiLayout lim) (ink : Paint) (origin : Point := ⟨0,0⟩) :
    Result TextPaint := do
  let mut glyphs := #[]
  for row in b.rows do
    let (_,next) ← row.placeMirrored b.source.run.fontSize (origin - b.scroll) glyphs
    glyphs := next
  let t : TextPaint := ⟨glyphs,ink⟩
  t.displayList.validate lim
  return t

end LeanGtk.BidiLayout
