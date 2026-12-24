import LeanGtk.Text.Paragraph

/-!
# Resume paragraph placement at a hard break (Plan.md §4.12 P-3, §8.4)

Use the new run's full Unicode segmentation. Equality of the completed segments
includes shaping and fallback choices. This allows edits that affect earlier
context to invalidate the checkpoint. A fixed box keeps horizontal alignment
independent of the new suffix. The final reverse rebuilds the list spine but
shares the completed line records.
-/

namespace LeanGtk.TextRelayout
variable {lim : Limits}

private abbrev Segment (lim : Limits) := List (ShapedCluster lim)
private abbrev cost := @LineBreak.width (ShapedCluster lim) ShapedCluster.advance
private abbrev hard (s : Segment lim) := Paragraph.mandatory s []

-- Shared faces take the pointer shortcut. Otherwise deterministic parsing
-- makes bytes and script a complete key for all the dependent tables.
private instance : DecidableEq (Face lim) := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    decidable_of_iff (a.tables.directory.bytes = b.tables.directory.bytes ∧ a.script = b.script)
      ⟨by
        rintro ⟨hb, hs⟩
        have ha := a.parsed
        rw [hb, b.parsed] at ha
        cases a; cases b
        simp only [Except.ok.injEq] at ha
        cases ha; cases hs
        congr <;> grind, by rintro rfl; simp⟩

private instance : DecidableEq (Fallback.Match lim) := fun a b => by
  cases a; cases b; simp only [Fallback.Match.mk.injEq]; infer_instance

private instance : DecidableEq GlyphPosition := fun a b => by
  cases a; cases b; simp only [GlyphPosition.mk.injEq]; infer_instance

private instance : DecidableEq (ShapedGlyph lim) := fun a b => by
  cases a; cases b; simp only [ShapedGlyph.mk.injEq]; infer_instance

private instance : DecidableEq (ShapedCluster lim) := fun a b => by
  cases a; cases b; simp only [ShapedCluster.mk.injEq]; infer_instance

private def strip : List (Segment lim) → List (Segment lim) → Option (List (Segment lim))
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x = y then strip xs ys else none

private theorem strip_eq {xs ys zs : List (Segment lim)} (h : strip xs ys = some zs) :
    ys = xs ++ zs := by
  induction xs generalizing ys with
  | nil => simpa [strip] using h
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [strip] at h
      split at h
      · subst y; simp [ih h]
      · contradiction

open LineBreak (pack packAux)
open Paragraph (mandatory)

private abbrev aux (w : Nat) := packAux (α := Segment lim) mandatory cost w
private abbrev packed (w : Nat) := pack (α := Segment lim) mandatory cost w

private theorem done_eq (w : Nat) (xs : List (Segment lim)) (d rev : List (Segment lim))
    (last : Segment lim) (n : Nat) (before : List (List (Segment lim))) :
    aux w (d :: before) rev last n xs =
      before.reverse ++ [d] ++ aux w [] rev last n xs := by
  induction xs generalizing rev last n d before with
  | nil => simp [aux, packAux]
  | cons x xs ih =>
    simp only [aux, packAux]
    split
    · unfold aux at ih
      rw [ih, ih (before := [])]
      simp
    · exact ih _ _ _ _ _

private theorem cut_eq (w : Nat) (xs ys : List (Segment lim)) (before : List (List (Segment lim)))
    (rev : List (Segment lim)) (last : Segment lim) (n : Nat)
    (h : (last :: xs).getLast?.any hard = true) :
    aux w before rev last n (xs ++ ys) =
      aux w before rev last n xs ++ packed w ys := by
  induction xs generalizing before rev last n with
  | nil =>
    change mandatory last [] = true at h
    cases ys with
    | nil => simp [packed, pack]
    | cons y ys =>
      have hh : mandatory last y = true := h
      simp [aux, packAux, hh, packed, pack, done_eq]
  | cons x xs ih =>
    rw [List.getLast?_cons_cons] at h
    simp only [List.cons_append, aux, packAux]
    split <;> exact ih _ _ _ _ h

private def rows (w : Nat) (xs : List (Segment lim)) := (packed w xs).map List.flatten

private theorem rows_eq (w : Nat) (xs ys : List (Segment lim))
    (h : xs = [] ∨ xs.getLast?.any hard = true) :
    rows w (xs ++ ys) = rows w xs ++ rows w ys := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [rows, packed, List.cons_append, pack]
    have hc := cut_eq w xs ys [] [] x (cost x) (h.resolve_left (by simp))
    unfold aux at hc
    rw [hc, List.map_append]
    rfl

private structure Cursor (lim : Limits) where
  start : Nat
  base : Len
  rev : List (TextLine lim)

private def advance (a : TextAlignment) (w : Nat) (h : Len)
    (s : Cursor lim) (cs : Segment lim) : Cursor lim :=
  ⟨s.start + cs.length, s.base + h,
    ⟨s.start, cs, Paragraph.offset a w (cost cs), s.base⟩ :: s.rev⟩

private theorem place_eq (a : TextAlignment) (w : Nat) (h : Len)
    (xs ys : List (Segment lim)) (s : Cursor lim) :
    let t := xs.foldl (advance a w h) s
    Paragraph.place a w h (xs ++ ys) s.start s.base s.rev =
      Paragraph.place a w h ys t.start t.base t.rev := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (advance a w h s x)

private def save (a : TextAlignment) (w : Nat) (m : TextMetrics) (xs : List (Segment lim)) :=
  (rows w xs).foldl (advance a w m.height) ⟨0, m.baseline, []⟩

/-- The last complete hard line fixes a safe restart position. The proof fields
tie the stored lines to the exact shaped segments and geometry. -/
structure Cache (lim : Limits) where
  private width : Nat
  private align : TextAlignment
  private metrics : TextMetrics
  private segments : List (Segment lim)
  private cursor : Cursor lim
  private closed : segments = [] ∨ segments.getLast?.any hard = true
  private valid : cursor = save align width metrics segments
  /-- Whether the latest request reused a nonempty checkpoint. -/
  reused : Bool

/-- Number of already placed lines retained by the checkpoint. -/
def Cache.lineCount (c : Cache lim) : Nat := c.cursor.rev.length

private def prepare (a : TextAlignment) (w : Nat) (m : TextMetrics)
    (xs : List (Segment lim)) : { c : Cache lim × List (Segment lim) //
      c.1.align = a ∧ c.1.width = w ∧ c.1.metrics = m ∧ xs = c.1.segments ++ c.2 } :=
  let p := fun s : Segment lim => !hard s
  let pre := xs.reverse.dropWhile p
  let tail := xs.reverse.takeWhile p
  have closed : pre.reverse = [] ∨ pre.reverse.getLast?.any hard = true := by
    have hp := List.head?_dropWhile_not p xs.reverse
    unfold pre
    generalize xs.reverse.dropWhile p = rest at hp ⊢
    rw [List.getLast?_reverse]
    cases rest <;> simp_all [p]
  have split : xs = pre.reverse ++ tail.reverse := by
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  ⟨(⟨w,a,m,pre.reverse,save a w m pre.reverse,closed,rfl,false⟩,tail.reverse),rfl,rfl,rfl,split⟩

private def select (old : Option (Cache lim)) (a : TextAlignment) (w : Nat) (m : TextMetrics)
    (xs : List (Segment lim)) : { c : Cache lim × List (Segment lim) //
      c.1.align = a ∧ c.1.width = w ∧ c.1.metrics = m ∧ xs = c.1.segments ++ c.2 } := Id.run do
  if let some c := old then
    if h : c.align = a ∧ c.width = w ∧ c.metrics = m then
      match hs : strip c.segments xs with
      | none => pure ()
      | some tail =>
        if !tail.any hard then
          return ⟨({c with reused := !c.segments.isEmpty},tail),h.1,h.2.1,h.2.2,strip_eq hs⟩
  return prepare a w m xs

private def finish (r : ShapedRun lim) (a : TextAlignment) (width height : Len)
    (c : Cache lim) (tail : List (Segment lim)) : Paragraph lim :=
  let w := width.units.toNat
  let m := r.metrics height
  let rest := rows w tail
  let rs := if (c.segments.isEmpty && rest.isEmpty) || r.clusters.getLast?.any ShapedCluster.hardBreak
    then rest ++ [[]] else rest
  let s := c.cursor
  let lines := Paragraph.place a w m.height rs s.start s.base s.rev
  ⟨r, ⟨some width,a,height⟩, m, lines, ⟨⟨w⟩, (lines.length : Int) * m.height⟩⟩

/-- Resume after the cached hard break or establish a new checkpoint. Natural
width may depend on the suffix, so that case uses full layout. -/
def layout (old : Option (Cache lim)) (r : ShapedRun lim) (style : ParagraphStyle) :
    Paragraph lim × Option (Cache lim) :=
  match style.width with
  | none => (Paragraph.layout r style, none)
  | some width =>
    let pair := (select old style.alignment width.units.toNat (r.metrics style.lineHeight)
      r.segments).val
    (finish r style.alignment width style.lineHeight pair.1 pair.2, some pair.1)

private theorem empty_eq (w : Nat) (xs : List (Segment lim)) :
    (rows w xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := (LineBreak.pack_spec mandatory cost w (x :: xs)).flatten
    unfold rows packed
    generalize pack mandatory cost w (x :: xs) = rs at *
    cases rs <;> simp_all

/-- Every checkpoint returns the complete reference paragraph. -/
theorem layout_eq (old : Option (Cache lim)) (r : ShapedRun lim) (style : ParagraphStyle) :
    (layout old r style).1 = Paragraph.layout r style := by
  obtain ⟨_|width,a,height⟩ := style
  · rfl
  let w := width.units.toNat
  let m := r.metrics height
  let pair := select old a w m r.segments
  let c := pair.val.1
  let tail := pair.val.2
  change finish r a width height c tail = _
  have hs : r.segments = c.segments ++ tail := pair.property.2.2.2
  have hv : c.cursor = save a w m c.segments := by
    rw [c.valid, show c.align = a from pair.property.1,
      show c.width = w from pair.property.2.1, show c.metrics = m from pair.property.2.2.1]
  let rest := rows w tail
  let rs := if (c.segments.isEmpty && rest.isEmpty) || r.clusters.getLast?.any ShapedCluster.hardBreak
    then rest ++ [[]] else rest
  have hr : (if (rows w r.segments).isEmpty || r.clusters.getLast?.any ShapedCluster.hardBreak
      then rows w r.segments ++ [[]] else rows w r.segments) = rows w c.segments ++ rs := by
    rw [hs, rows_eq _ _ _ c.closed]
    have hempty (xs ys : List (Segment lim)) : (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
      cases xs <;> rfl
    simp only [hempty, empty_eq, rs, rest]
    split <;> simp only [List.append_assoc]
  let lines := Paragraph.place a w m.height (rows w c.segments ++ rs) 0 m.baseline []
  have hl : lines = Paragraph.place a w m.height rs c.cursor.start c.cursor.base c.cursor.rev := by
    rw [hv]
    exact place_eq a w m.height _ _ ⟨0,m.baseline,[]⟩
  have he : (finish r a width height c tail).lines = lines := hl.symm
  unfold lines at he
  rw [← hr] at he
  unfold finish at he ⊢
  dsimp only at he ⊢
  rw [he]
  rfl

end LeanGtk.TextRelayout
