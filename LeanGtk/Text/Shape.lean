import LeanGtk.Text.Fast.Grapheme
import LeanGtk.Text.Font.Fallback
import LeanGtk.Text.Unicode.Grapheme
import LeanGtk.Core.Len

/-!
# Simple left-to-right shaping (Plan.md §4.4 T-6)

One record per scalar, grouped by extended grapheme cluster. Scanning backwards lets
a glyph see the next glyph even across clusters. Same-face pair adjustments belong to
the left glyph. Round only after adding the adjustment and clamp negative totals to
zero for monotone line widths. No ligatures, mark positioning or script substitutions.
-/

namespace LeanGtk

attribute [local csimp] LeanGtk.Grapheme.clusters_eq_fast LeanGtk.Unicode.generalCategory_eq_fast

/-- Advanced placement retained in design units for rescaling. A ligature
occupies one visible slot followed by invisible shares of its advance. For
an attached mark, rewind the rounded base width before applying the anchor. -/
structure GlyphPosition where
  width : Nat
  part : Nat := 0
  parts : Nat := 1
  dx : Int := 0
  dy : Int := 0
  back : Nat := 0

/-- Round one full design advance to layout units. -/
def GlyphPosition.scaled (size : Len) (em width : Nat) : Nat :=
  (roundHalf ((width * size.units : Int) / (em : Rat))).toNat

/-- Adjacent caret boundaries partition the rounded advance. -/
def GlyphPosition.share (total count i : Nat) : Nat :=
  total * (i+1) / count - total * i / count

/-- Scaling preserves the exact total advance even at fractional pixel sizes. -/
theorem GlyphPosition.shares_sum (total count : Nat) (h : 0 < count) :
    ((List.range count).map (share total count)).sum = total := by
  have aux (k : Nat) : ((List.range k).map (share total count)).sum = total*k/count := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      have le := Nat.div_le_div_right (Nat.mul_le_mul_left total (Nat.le_succ k)) (c := count)
      simp only [List.map_singleton, List.sum_singleton, share]
      exact Nat.add_sub_of_le le
  rw [aux, Nat.mul_div_cancel _ h]

/-- Advance for this source slot at the requested size. -/
def GlyphPosition.advanceAt (p : GlyphPosition) (size : Len) (em : Nat) : Nat :=
  share (scaled size em p.width) p.parts p.part

/-- A scalar and its placement data. `kern` is the raw pair adjustment in design units.
Advances already include this adjustment and count 1/64 logical pixels. Hidden entries
preserve control characters in the text but the painter skips them. -/
structure ShapedGlyph (lim : Limits) extends Fallback.Match lim where
  char : Char
  visible : Bool
  kern : Int
  advance : Nat
  position : Option GlyphPosition := none

/-- An indivisible grapheme, including all of its scalar records in source order. -/
structure ShapedCluster (lim : Limits) where
  glyphs : List (ShapedGlyph lim)

/-- Parsed faces and size remain available for baseline metrics and outline placement,
including on empty input. List position is the zero-based grapheme index. -/
structure ShapedRun (lim : Limits) where
  fonts : Fallback lim
  fontSize : Len
  clusters : List (ShapedCluster lim)

variable {lim : Limits}

/-- Recover the exact grapheme, including missing and nonpainting characters. -/
def ShapedCluster.text (g : ShapedCluster lim) : String :=
  String.ofList (g.glyphs.map ShapedGlyph.char)

/-- Width for the line breaker in units of 1/64 logical pixel. -/
def ShapedCluster.advance (g : ShapedCluster lim) : Nat :=
  (g.glyphs.map ShapedGlyph.advance).sum

/-- Full scalar record sequence before line breaking. -/
def ShapedRun.glyphs (run : ShapedRun lim) : List (ShapedGlyph lim) :=
  run.clusters.flatMap ShapedCluster.glyphs

namespace Shape

private def hidden (c : Char) : Bool :=
  let n := c.toNat
  let gc := Unicode.generalCategory n
  gc == "Cf" || gc == "Cc" || gc == "Zl" || gc == "Zp" ||
    (0xfe00 ≤ n && n ≤ 0xfe0f) || (0xe0100 ≤ n && n ≤ 0xe01ef)

/-- Right neighbor for simple shaping. Controls can reset pair adjustment. -/
abbrev Next (lim : Limits) := Option (Fallback.Match lim)

private def adjustment (m : Fallback.Match lim) (right : Next lim) : Result Int := do
  let some r := right | return 0
  if m.missing || r.missing || m.faceIndex != r.faceIndex then return 0
  m.face.kern m.gid r.gid

private def glyph (fonts : Fallback lim) (size : Len) (c : Char) (right : Next lim) :
    Result (ShapedGlyph lim × Next lim) := do
  -- Fixed tabs occupy four spaces. Other format and separator controls occupy no width.
  if hidden c && c != '\t' then
    return (⟨⟨fonts.primary, 0, 0, false⟩, c, false, 0, 0, none⟩, none)
  let tab := c == '\t'
  let m := fonts.lookup (if tab then ' ' else c)
  let some w := m.face.advanceOfGlyph m.gid | throw (.notFound "glyph advance")
  let pair : Result Int := if tab then .ok 0 else adjustment m right
  let k ← pair
  let units : Int := (if tab then 4 else 1) * (w : Int) + k
  let advance := roundHalf ((units * size.units : Int) / (m.face.unitsPerEm : Rat))
  return (⟨m, c, !tab, k, advance.toNat, none⟩, if tab then none else some m)

/-- Process the reversed input, carrying context and prepending each result. -/
def scan {α β σ : Type} (f : α → σ → Result (β × σ))
    (xs : List α) (s : σ) (out : List β) : Result (List β × σ) :=
  match xs with
  | [] => .ok (out, s)
  | x :: rest =>
    match f x s with
    | .error e => .error e
    | .ok (b, next) => scan f rest next (b :: out)

/-- Shape one grapheme given the context immediately to its right. -/
def cluster (fonts : Fallback lim) (size : Len) (g : String) (right : Next lim) :
    Result (ShapedCluster lim × Next lim) :=
  match scan (glyph fonts size) g.toList.reverse right [] with
  | .error e => .error e
  | .ok (gs, next) => .ok (⟨gs⟩, next)

end Shape

/-- Shape an LTR paragraph at a positive logical font size. All faces must have been
parsed under the same limits. The primary and fallback faces count towards fan-out. -/
def shape (fonts : Fallback lim) (fontSize : Len) (text : String) : Result (ShapedRun lim) := do
  lim.check .paragraphBytes text.utf8ByteSize
  lim.check .children (fonts.others.size + 1)
  if fontSize ≤ 0 then throw (.invalidArgument "nonpositive font size")
  let (gs, _) ← Shape.scan (Shape.cluster fonts fontSize)
    (Grapheme.clusters text).toList.reverse none []
  return ⟨fonts, fontSize, gs⟩

namespace Shape

private theorem scan_map {α β σ : Type} {f : α → σ → Result (β × σ)} (proj : β → α)
    (hf : ∀ x s y t, f x s = .ok (y,t) → proj y = x)
    {xs : List α} {s t : σ} {out ys : List β} (h : scan f xs s out = .ok (ys,t)) :
    ys.map proj = xs.reverse ++ out.map proj := by
  induction xs generalizing s out with
  | nil =>
    simp only [scan, Except.ok.injEq, Prod.mk.injEq] at h
    simp [h.1]
  | cons x xs ih =>
    rw [scan] at h
    split at h
    · contradiction
    · rename_i b next hb
      rw [ih h]
      simp [hf _ _ _ _ hb]

private theorem glyph_char (fonts : Fallback lim) (size : Len) (x : Char) (s : Next lim)
    (y : ShapedGlyph lim) (t : Next lim) (h : glyph fonts size x s = .ok (y,t)) :
    y.char = x := by
  unfold glyph at h
  split at h
  · simp [pure, Except.pure] at h
    exact h.1 ▸ rfl
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · split at h
      · contradiction
      · cases h; rfl
    · contradiction

private theorem cluster_text (fonts : Fallback lim) (size : Len) (g : String) (s : Next lim)
    (y : ShapedCluster lim) (t : Next lim) (h : cluster fonts size g s = .ok (y,t)) :
    y.text = g := by
  unfold cluster at h
  split at h
  · contradiction
  · rename_i gs next hg
    cases h
    simp [ShapedCluster.text, scan_map ShapedGlyph.char (glyph_char fonts size) hg]

end Shape

/-- Shaping yields the exact ordered sequence of extended graphemes. -/
theorem shape_clusters {fonts : Fallback lim} {size : Len} {text : String}
    {r : ShapedRun lim} (h : shape fonts size text = .ok r) :
    r.clusters.map ShapedCluster.text = (Grapheme.clusters text).toList := by
  unfold shape at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i v hv
  obtain ⟨gs, next⟩ := v
  cases h
  simpa using Shape.scan_map ShapedCluster.text (Shape.cluster_text fonts size) hv

/-- Flattening source records agrees with joining cluster texts. -/
theorem ShapedCluster.chars (gs : List (ShapedCluster lim)) :
    (gs.flatMap ShapedCluster.glyphs).map ShapedGlyph.char =
      (String.join (gs.map ShapedCluster.text)).toList := by
  induction gs with
  | nil => simp [String.join_nil]
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, String.join_cons,
      String.toList_append, ShapedCluster.text, String.toList_ofList]

/-- Reading the records in order recovers every original scalar, including controls. -/
theorem shape_chars {fonts : Fallback lim} {size : Len} {text : String}
    {r : ShapedRun lim} (h : shape fonts size text = .ok r) :
    r.glyphs.map ShapedGlyph.char = text.toList := by
  rw [ShapedRun.glyphs, ShapedCluster.chars, shape_clusters h, (Grapheme.partition text).1]

/-- Each scalar contributes exactly one record. In particular the T-6 bound has k = 1. -/
theorem shape_count {fonts : Fallback lim} {size : Len} {text : String}
    {r : ShapedRun lim} (h : shape fonts size text = .ok r) :
    r.glyphs.length = text.length := by
  simpa only [List.length_map, String.length_toList] using congrArg List.length (shape_chars h)

end LeanGtk
