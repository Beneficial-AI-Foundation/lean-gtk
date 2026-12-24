import LeanGtk.Text.Fast.Reshape
import LeanGtk.Text.Fast.Relayout
import LeanGtk.Text.Navigate

/-!
# Editor geometry after incremental shaping and wrapping (Plan.md §4.12 P-3, §8.3 S5)

Thread the two checkpoints through model updates. The scene reads a prepared
layout. Selection and scrolling depend on live input, so only the certified
paragraph is reused when selecting. At the downstream document end the last
line supplies the point without materialising every caret boundary.
-/

namespace LeanGtk.IncrementalEditor
variable {lim : Limits}

/-- Both checkpoints for the next request, initially empty. -/
structure Cache (fonts : Fallback lim) where
  shaping : Option (TextReshape.Cache fonts) := none
  wrapping : Option (TextRelayout.Cache lim) := none

private def clamp (v : Size) : Size := ⟨max 0 v.w, max 0 v.h⟩

private def style (v : Size) (height : Len) : ParagraphStyle :=
  {width := some v.w, lineHeight := height}

/-- A layout whose paragraph is valid for the current viewport and run. -/
structure Prepared (lim : Limits) where
  layout : EditorLayout lim
  valid : layout.paragraph = Paragraph.layout layout.paragraph.run
    (style (clamp layout.viewport) layout.paragraph.style.lineHeight)

/-- A controlled editor model retains its original input even on rejection. -/
structure Model (fonts : Fallback lim) where
  text : String
  result : Result (Prepared lim)
  cache : Cache fonts

private def point (p : Paragraph lim) (i : Nat) (side : Affinity) : Option Point :=
  if side = .downstream ∧ i = p.run.clusters.length then
    p.lines.getLast?.map fun l => ⟨l.x + l.width, l.baseline⟩
  else (p.caretPoints side)[i]?

private theorem point_eq (r : ShapedRun lim) (s : ParagraphStyle) (i : Nat) (side : Affinity) :
    let p := Paragraph.layout r s
    point p i side = (p.caretAt i side).map Caret.point := by
  dsimp only [point, Paragraph.caretAt]
  rw [Option.map_map]
  have proj (ps : List Point) :
      ps[i]?.map (Caret.point ∘ fun q => ⟨q,side,(ps.take i).count q⟩) = ps[i]? := by
    cases ps[i]? <;> rfl
  rw [proj]
  split
  · rename_i h
    obtain ⟨rfl,hi⟩ := h
    change i = r.clusters.length at hi
    subst i
    have hl := Paragraph.caretPoints_length r s .downstream
    unfold Paragraph.caretPoints at hl ⊢
    dsimp only at hl ⊢
    split at hl <;> rename_i he
    · rw [he]
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hl
      rw [← hl]
      simp
    · simp at hl
  · rfl

private def geometry (b : TextBuffer lim) (v : Size) (previous : Point)
    (affinity : Affinity) (p : Paragraph lim)
    (lookup : Paragraph lim → Nat → Affinity → Option Point) : EditorLayout lim :=
  let side := if (p.run.clusters[b.caret - 1]?).any ShapedCluster.hardBreak && b.caret > 0
    then Affinity.downstream else affinity
  let pt := (lookup p b.caret side).getD ⟨0,p.metrics.baseline⟩
  let y := pt.y - p.metrics.baseline
  let width := ((p.lines.find? (·.baseline == pt.y)).map TextLine.width).getD 0
  let x := min pt.x (max 0 (max v.w width - 1))
  let scroll : Point := ⟨EditorLayout.reveal previous.x (max width 1) v.w x (x + 1),
    EditorLayout.reveal previous.y p.size.h v.h y (y + p.metrics.height)⟩
  let caret : Rect := .ofOriginSize (⟨x,y⟩ - scroll) ⟨1,p.metrics.height⟩
  ⟨b,p,v,side,scroll,caret⟩

private theorem geometry_eq (b : TextBuffer lim) (v : Size) (previous : Point)
    (affinity : Affinity) (r : ShapedRun lim) (s : ParagraphStyle) :
    geometry b v previous affinity (Paragraph.layout r s) point =
      geometry b v previous affinity (Paragraph.layout r s)
        (fun p i a => (p.caretAt i a).map Caret.point) := by
  unfold geometry
  dsimp only
  rw [point_eq]

/-- Change selection and scroll against the same wrapped paragraph. -/
def Prepared.select (e : Prepared lim) (previous : Point) (pos : Navigate.ResultPosition) :
    EditorLayout lim :=
  let b := e.layout.buffer.select pos.anchor pos.caret
  geometry (b.select b.anchor pos.caret) (clamp e.layout.viewport) previous pos.affinity
    e.layout.paragraph point

/-- Selection uses no new shaping or wrapping and agrees with navigation. -/
theorem Prepared.select_eq (e : Prepared lim) (previous : Point) (pos : Navigate.ResultPosition) :
    e.select previous pos = Navigate.select {e.layout with scroll := previous} pos := by
  unfold select
  rw [e.valid, geometry_eq]
  rfl

private theorem clamp_twice (v : Size) : clamp (clamp v) = clamp v := by
  have twice (x : Len) : max 0 (max 0 x) = max 0 x := by
    by_cases h : 0 ≤ x <;> simp [max,h]
  simp [clamp,twice]

private def wrapAt (e : EditorLayout lim) (size : Size) : Paragraph lim :=
  Paragraph.layout e.paragraph.run (style (clamp size) e.paragraph.style.lineHeight)

-- Delay wrapping so an unchanged viewport without selection work can return
-- the entire input, including any caller-supplied paragraph and caret.
private def applyAt (e : EditorLayout lim) (size : Size) (wrap : Unit → Paragraph lim)
    (selection : Option (Point × Navigate.ResultPosition)) : EditorLayout lim :=
  match selection with
  | none =>
    if size == e.viewport then e
    else geometry e.buffer (clamp size) e.scroll e.affinity (wrap ()) point
  | some (previous,pos) =>
    let b := e.buffer.select pos.anchor pos.caret
    geometry (b.select b.anchor pos.caret) (clamp size) previous pos.affinity (wrap ()) point

/-- Resize and optionally apply the current selection with a single rewrap.
An arbitrary base carries no guarantee that its old paragraph is valid. -/
def reflow (e : EditorLayout lim) (size : Size)
    (selection : Option (Point × Navigate.ResultPosition)) : EditorLayout lim :=
  applyAt e size (fun _ => wrapAt e size) selection

/-- A matching clamped width permits reuse even when the height changes. -/
def Prepared.reflow (e : Prepared lim) (size : Size)
    (selection : Option (Point × Navigate.ResultPosition)) : EditorLayout lim :=
  applyAt e.layout size (fun _ =>
    if (clamp size).w = (clamp e.layout.viewport).w then e.layout.paragraph
    else wrapAt e.layout size) selection

/-- The prepared paragraph shortcut is exact for any requested size. -/
theorem Prepared.reflow_eq (e : Prepared lim) (size : Size)
    (selection : Option (Point × Navigate.ResultPosition)) :
    e.reflow size selection = IncrementalEditor.reflow e.layout size selection := by
  unfold Prepared.reflow IncrementalEditor.reflow
  congr 1
  funext u
  split
  · rename_i h
    unfold wrapAt style
    rw [h]
    exact e.valid
  · rfl

/-- With no matching visual selection this is ordinary resize. -/
theorem reflow_none (e : EditorLayout lim) (size : Size) :
    reflow e size none = e.resize size := by
  unfold reflow applyAt EditorLayout.resize
  dsimp only
  split
  · rfl
  · unfold wrapAt
    rw [geometry_eq]
    rfl

/-- A matching selection overrides the old scroll and caret. Only the
resized paragraph and viewport are needed to place the new endpoints. -/
theorem reflow_some (e : EditorLayout lim) (size : Size) (prev : Point)
    (pos : Navigate.ResultPosition) :
    reflow e size (some (prev,pos)) =
      Navigate.select {e.resize size with scroll := prev} pos := by
  unfold reflow applyAt EditorLayout.resize
  dsimp only
  unfold wrapAt
  rw [geometry_eq]
  split
  · rename_i h
    rw [eq_of_beq h]
    rfl
  · generalize hv : clamp size = v
    have hc : clamp (clamp size) = v := (clamp_twice size).trans hv
    rw [← hc]
    rfl

variable {fonts : Fallback lim}

/-- Reuse certified graphemes, shaped clusters and placed rows. Rejected requests
return the original checkpoints and the reference error. -/
def make (cache : Cache fonts) (b : TextBuffer lim) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) : Result (Prepared lim) × Cache fonts :=
  match TextReshape.getSegmented fonts cache.shaping fontSize b.text b.clusters b.segmented with
  | .error e => (.error e,cache)
  | .ok (run,shaping) =>
    let v := clamp viewport
    let pair := TextRelayout.layout cache.wrapping run (style v lineHeight)
    let e := geometry b v previous affinity pair.1 point
    have valid : e.paragraph = Paragraph.layout e.paragraph.run
        (style (clamp e.viewport) e.paragraph.style.lineHeight) := by
      change pair.1 = Paragraph.layout pair.1.run (style (clamp v) pair.1.style.lineHeight)
      have hc : clamp v = v := clamp_twice viewport
      rw [hc, show pair.1 = _ from TextRelayout.layout_eq cache.wrapping run (style v lineHeight)]
      rfl
    (.ok ⟨e,valid⟩,⟨shaping,pair.2⟩)

/-- Prepare the next string model, with the caret initially at the end. -/
def ofString (cache : Cache fonts) (text : String) (viewport : Size)
    (fontSize : Len := 16) (lineHeight : Len := 0) (previous : Point := ⟨0,0⟩)
    (affinity : Affinity := .downstream) : Model fonts :=
  match TextBuffer.ofString lim text with
  | .error e => ⟨text,.error e,cache⟩
  | .ok b =>
    let pair := make cache b viewport fontSize lineHeight previous affinity
    ⟨text,pair.1,pair.2⟩

/-- For any checkpoint and selection, preparation yields the complete fresh
layout or exactly its error. -/
theorem make_eq (cache : Cache fonts) (b : TextBuffer lim) (v : Size) (size height : Len)
    (prev : Point) (side : Affinity) :
    (make cache b v size height prev side).1.map Prepared.layout =
      EditorLayout.make fonts b v size height prev side := by
  unfold make EditorLayout.make
  rw [TextReshape.getSegmented_eq, ← TextReshape.get_eq fonts cache.shaping]
  cases TextReshape.get fonts cache.shaping size b.text with
  | error => rfl
  | ok pair =>
    obtain ⟨run,shaping⟩ := pair
    change Except.ok (geometry b (clamp v) prev side
      (TextRelayout.layout cache.wrapping run (style (clamp v) height)).1 point) = _
    rw [TextRelayout.layout_eq, geometry_eq]
    rfl

end LeanGtk.IncrementalEditor
