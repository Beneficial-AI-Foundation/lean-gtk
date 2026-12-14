import LeanGtk.Text.Measure
import LeanGtk.Text.Font.Gsub
import LeanGtk.Text.Font.GposMarks

/-!
# Opt-in LTR OpenType shaping (Plan.md §4.4 T-6)

Keep the scalar records from the simple shaper. GSUB replaces a span by one
painted glyph, dividing its advance across all source slots for caret movement.
GPOS anchors are relative to the preceding base or positioned mark in the same
grapheme. Controls, missing glyphs and face changes terminate lookup context.
We kern adjacent output glyphs within a span, without skipping intervening marks.

Paragraph mode splits context at every possible line break before substitution.
Paragraph.layout packs these same indivisible segments, including when overfull.
Single-line mode allows ligatures across soft breaks. Only use that mode for a
complete unwrapped line. Shape again after truncation or arbitrary slicing.
Neither mode handles bidirectional reordering or script-specific reordering.
-/

namespace LeanGtk
namespace Shape2

open Sfnt

variable {lim : Limits}

/-- Select features for each face's script. Budget counts GSUB lookup work
and GPOS subtable probes across all spans, capped at the font byte limit.
Font parsing and plan compilation are independently bounded per face. -/
structure Options where
  features : List String := ["liga","calt"]
  language : Option String := none
  marks : Bool := true
  singleLine : Bool := false
  budget : Option Nat := none

private structure Plan (lim : Limits) where
  face : Face lim
  sub : Option (Σ d : OpenTypeLayout.Directory lim face.tables.numGlyphs, OpenTypeLayout.Selection d)
  marks : Option (GposMarks.Plan lim face.tables.numGlyphs)

private def compile (o : Options) (face : Face lim) : Result (Plan lim) := do
  let selector : OpenTypeLayout.Selector :=
    { script := face.script, language := o.language, features := o.features }
  let sub ← match ← OpenTypeLayout.load lim .gsub face.tables with
    | none => pure none
    | some d => pure (some (Sigma.mk d (← d.select selector)))
  let marks ← if o.marks then
      some <$> GposMarks.load lim face.tables { selector with features := ["mark","mkmk"] }
    else pure none
  return ⟨face,sub,marks⟩

private structure Seed (lim : Limits) where
  g : ShapedGlyph lim
  cluster : Nat

private structure Piece where
  gid : Nat
  first : Nat
  stop : Nat

private def substitute (p : Plan lim) (xs : Array (Seed lim)) (left : Nat) :
    Result (Array Piece × Nat) := do
  if let some ⟨_,plan⟩ := p.sub then
    let (out,rest) ← Gsub.applyBudget plan (xs.map (·.g.gid)) left
    return (out.glyphs.map (fun g => ⟨g.gid,g.first,g.stop⟩), rest)
  return (xs.mapIdx (fun i x => ⟨x.g.gid,i,i+1⟩),left)

private structure Mark where
  gid : Nat
  dx : Int
  dy : Int

private structure Base where
  gid : Nat
  cluster : Nat
  width : Nat
  parts : Nat
  last : Option Mark := none

private def isMark (x : Seed lim) : Bool :=
  let cat := Unicode.generalCategory x.g.char.toNat
  cat == "Mn" || cat == "Mc" || cat == "Me"

private def attach {n : Nat} (plan : GposMarks.Plan lim n) (base : Base) (gid left : Nat) :
    Result (Option Mark × Nat) := do
  let mut rest := left
  if let some prev := base.last then
    if rest < plan.size then throw (.unsupported "GPOS work budget exceeded")
    rest := rest - plan.size
    if let some a ← plan.attach .mark prev.gid gid then
      return (some ⟨gid,prev.dx + a.dx,prev.dy + a.dy⟩,rest)
  if rest < plan.size then throw (.unsupported "GPOS work budget exceeded")
  let parent := if base.parts == 1 then .base else GposMarks.Parent.ligature (base.parts-1)
  let a ← plan.attach parent base.gid gid
  return (a.map (fun v => ⟨gid,v.dx,v.dy⟩), rest-plan.size)

private structure Output (lim : Limits) where
  left : Nat
  glyphs : Array (ShapedGlyph lim) := #[]

private def atSeed (xs : Array (Seed lim)) (i : Nat) : Result (Seed lim) :=
  match xs[i]? with
  | some x => .ok x
  | none => .error (.invalidArgument "shaping source interval")

private def flush (plans : Array (Plan lim)) (size : Len) (xs : Array (Seed lim))
    (out : Output lim) : Result (Output lim) := do
  let some head := xs[0]? | return out
  let some p := plans[head.g.faceIndex]? | throw (.notFound "face plan")
  let (pieces,remaining) ← substitute p xs out.left
  let mut left := remaining
  let mut glyphs := out.glyphs
  let mut base : Option Base := none
  for h : j in [:pieces.size] do
    let v := pieces[j]
    let x ← atSeed xs v.first
    let parts := v.stop - v.first
    let mark := parts == 1 && isMark x
    if mark then
      if let some b := base then
        if let some plan := p.marks then
          if b.cluster == x.cluster then
            let (a,rest) ← attach plan b v.gid left
            left := rest
            if let some m := a then
              let pos : GlyphPosition := {width := 0, back := b.width, dx := m.dx, dy := m.dy}
              glyphs := glyphs.push { x.g with gid := v.gid, advance := 0, kern := 0, position := some pos }
              base := some { b with last := some m }
              continue
    let some width := p.face.advanceOfGlyph v.gid | throw (.notFound "substituted advance")
    let mut k := 0
    if !mark then
      if let some next := pieces[j+1]? then
        if !isMark (← atSeed xs next.first) then k ← p.face.kern v.gid next.gid
    let w := ((width : Int) + k).toNat
    let last ← atSeed xs (v.stop-1)
    base := if mark then none else some ⟨v.gid,last.cluster,w,parts,none⟩
    for i in [v.first:v.stop] do
      let src ← atSeed xs i
      let pos : GlyphPosition := {width := w, part := i-v.first, parts}
      glyphs := glyphs.push { src.g with
        gid := v.gid, visible := i == v.first,
        advance := pos.advanceAt size p.face.unitsPerEm, kern := if i == v.first then k else 0,
        position := some pos }
  return ⟨left,glyphs⟩

private def process (r : ShapedRun lim) (o : Options) : Result (Array (ShapedGlyph lim)) := do
  let plans ← (#[r.fonts.primary] ++ r.fonts.others).mapM (compile o)
  let mut out : Output lim := { left := min lim.fontBytes (o.budget.getD lim.fontBytes) }
  for segment in (if o.singleLine then [r.clusters] else r.segments) do
    let mut pending : Array (Seed lim) := #[]
    for (c,i) in segment.zipIdx do
      for g in c.glyphs do
        let skip := !g.visible || g.missing
        if skip || pending[0]?.any (·.g.faceIndex != g.faceIndex) then
          out ← flush plans r.fontSize pending out
          pending := #[]
        if skip then out := { out with glyphs := out.glyphs.push g }
        else pending := pending.push ⟨g,i⟩
    out ← flush plans r.fontSize pending out
  return out.glyphs

private def replace (edits : Array (ShapedGlyph lim)) (start : Nat) (c : ShapedCluster lim) :
    ShapedCluster lim :=
  ⟨(c.glyphs.zipIdx start).map fun (g,i) => { edits[i]?.getD g with char := g.char }⟩

private def restore (edits : Array (ShapedGlyph lim)) (start : Nat)
    (cs acc : List (ShapedCluster lim)) : List (ShapedCluster lim) :=
  match cs with
  | [] => acc.reverse
  | c :: rest => restore edits (start + c.glyphs.length) rest (replace edits start c :: acc)

private theorem replace_text (edits : Array (ShapedGlyph lim)) (start : Nat) (c : ShapedCluster lim) :
    (replace edits start c).text = c.text := by
  simp only [ShapedCluster.text, replace, List.map_map, Function.comp_def]
  congr 1
  generalize c.glyphs = gs
  induction gs generalizing start with
  | nil => simp
  | cons g gs ih => simp [List.zipIdx_cons, ih]

private theorem restore_text (edits : Array (ShapedGlyph lim)) (start : Nat)
    (cs acc : List (ShapedCluster lim)) :
    (restore edits start cs acc).map ShapedCluster.text =
      acc.reverse.map ShapedCluster.text ++ cs.map ShapedCluster.text := by
  induction cs generalizing start acc with
  | nil => simp [restore]
  | cons c cs ih => rw [restore, ih]; simp [replace_text]

end Shape2

variable {lim : Limits}

/-- Checked advanced LTR shaping. Explicitly propagate unsupported lookups,
invalid font data and budget failures. The simple shaper remains available. -/
def shape2 (fonts : Fallback lim) (size : Len) (text : String) (o : Shape2.Options := {}) :
    Result (ShapedRun lim) := do
  let r ← shape fonts size text
  let edits ← Shape2.process r o
  return {r with clusters := Shape2.restore edits 0 r.clusters []}

/-- Substitutions and attachments retain the exact source grapheme partition. -/
theorem shape2_clusters {fonts : Fallback lim} {size : Len} {text : String}
    {o : Shape2.Options} {r : ShapedRun lim} (h : shape2 fonts size text o = .ok r) :
    r.clusters.map ShapedCluster.text = (Grapheme.clusters text).toList := by
  simp only [shape2, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i original ok
  split at h
  · contradiction
  cases h
  simp [Shape2.restore_text, shape_clusters ok]

end LeanGtk
