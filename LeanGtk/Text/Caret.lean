import LeanGtk.Text.Paragraph

/-!
# Exact LTR caret conversion (Plan.md §4.4 T-6)

Indices count complete graphemes, as in TextBuffer. At a wrap, the preceding glyph's
right edge and the next glyph's left edge can be on different lines. Within a line
several boundaries may coincide. Keep the chosen affinity and the occurrence number
of the point, so inversion does not depend on a stored character index.
-/

namespace LeanGtk

/-- Which side supplies the caret geometry at a line break. -/
inductive Affinity where
  | upstream
  | downstream
  deriving DecidableEq, Repr, Inhabited

/-- A baseline point and its zero-based occurrence among coincident positions
with the given affinity. A unique point always has occurrence zero. -/
structure Caret where
  point : Point
  affinity : Affinity
  occurrence : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Paragraph

variable {lim : Limits}

private def step (a : Affinity) (y : Len) (st : Len × List Point) (c : ShapedCluster lim) :
    Len × List Point :=
  let next := st.1 + (⟨c.advance⟩ : Len)
  let x := match a with | .upstream => next | .downstream => st.1
  (next, ⟨x,y⟩ :: st.2)

private def edges (a : Affinity) (l : TextLine lim) : List Point :=
  (l.clusters.foldl (step a l.baseline) (l.x, [])).2.reverse

/-- Boundary points in source order. Upstream keeps line ends and prepends the
first start. Downstream keeps line starts and appends the last end. -/
def caretPoints (p : Paragraph lim) (a : Affinity) : List Point :=
  let points := p.lines.flatMap (edges a)
  match a with
  | .upstream =>
    match p.lines.head? with
    | some l => ⟨l.x, l.baseline⟩ :: points
    | none => []
  | .downstream =>
    match p.lines.getLast? with
    | some l => points ++ [⟨l.x + l.width, l.baseline⟩]
    | none => []

private theorem edges_length (a : Affinity) (l : TextLine lim) :
    (edges a l).length = l.clusters.length := by
  have aux (cs : List (ShapedCluster lim)) (st : Len × List Point) :
      (cs.foldl (step a l.baseline) st).2.length = st.2.length + cs.length := by
    induction cs generalizing st with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl_cons, ih]
      simp [step]
      omega
  simp [edges, aux]

/-- Each affinity gives exactly one point per grapheme boundary, including both ends. -/
theorem caretPoints_length (r : ShapedRun lim) (s : ParagraphStyle) (a : Affinity) :
    ((layout r s).caretPoints a).length = r.clusters.length + 1 := by
  have aux (ls : List (TextLine lim)) :
      (ls.flatMap (edges a)).length = (ls.flatMap TextLine.clusters).length := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatMap_cons, List.length_append, edges_length, ih]
  have h := aux (layout r s).lines
  rw [partition] at h
  have hn := (positioned r s).1
  unfold caretPoints
  cases a <;> dsimp only <;> split
  · simp [h]
  · simp_all
  · simp [h]
  · simp_all

/-- Convert a grapheme boundary to a caret. Out-of-range indices fail. -/
def caretAt (p : Paragraph lim) (i : Nat) (a : Affinity := .downstream) : Option Caret :=
  let ps := p.caretPoints a
  ps[i]?.map fun q => ⟨q, a, (ps.take i).count q⟩

private def seek (q : Point) (xs : List Point) (n base : Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: rest =>
    if x = q then
      match n with
      | 0 => some base
      | n + 1 => seek q rest n (base + 1)
    else seek q rest n (base + 1)

/-- Recover an index from the exact geometry. A point or occurrence absent from
this paragraph fails, rather than silently moving to a nearby boundary. -/
def indexOfCaret (p : Paragraph lim) (c : Caret) : Option Nat :=
  seek c.point (p.caretPoints c.affinity) c.occurrence 0

private structure Candidate where
  index : Nat
  affinity : Affinity
  dy : Nat
  dx : Nat

/-- Pointer hit testing first chooses the nearest line center, then the nearest
horizontal boundary. Exact ties prefer the requested affinity, then the earlier
index upstream or later index downstream. Both sides of a wrap are reachable. -/
def nearestCaret (p : Paragraph lim) (point : Point)
    (prefer : Affinity := .downstream) : Option Caret := Id.run do
  let mut best : Option Candidate := none
  let shift := p.metrics.height.units / 2 - p.metrics.baseline.units
  for a in [Affinity.upstream, .downstream] do
    let mut i := 0
    for q in p.caretPoints a do
      let dy := (q.y.units + shift - point.y.units).natAbs
      let dx := (q.x.units - point.x.units).natAbs
      let win : Bool := match best with
        | none => true
        | some b =>
          dy < b.dy || (dy == b.dy && (dx < b.dx || (dx == b.dx &&
            (if a == b.affinity then a == .downstream else a == prefer))))
      if win then best := some ⟨i, a, dy, dx⟩
      i := i + 1
  let some b := best | return none
  return p.caretAt b.index b.affinity

private theorem seek_eq (q : Point) (xs : List Point) (n base k : Nat) :
    seek q xs n base = some k ↔
      ∃ i, k = base + i ∧ xs[i]? = some q ∧ (xs.take i).count q = n := by
  induction xs generalizing n base with
  | nil => simp [seek]
  | cons x xs ih =>
    rw [seek.eq_def]
    constructor
    · intro h
      by_cases he : x = q
      · subst x
        cases n with
        | zero =>
          simp at h
          exact ⟨0, by omega, rfl, rfl⟩
        | succ n =>
          simp only [↓reduceIte] at h
          obtain ⟨i, hi, hq, hn⟩ := (ih n (base+1)).mp h
          exact ⟨i+1, by omega, hq, by simp [hn]⟩
      · simp only [he, ↓reduceIte] at h
        obtain ⟨i, hi, hq, hn⟩ := (ih n (base+1)).mp h
        exact ⟨i+1, by omega, hq, by simp [he, hn]⟩
    · rintro ⟨i, hi, hq, rfl⟩
      cases i with
      | zero => simp_all
      | succ i =>
        by_cases he : x = q
        · subst x
          simp only [↓reduceIte, List.take_succ_cons, List.count_cons_self]
          exact (ih _ _).mpr ⟨i, by omega, hq, rfl⟩
        · simp only [he, ↓reduceIte, List.take_succ_cons, List.count_cons_of_ne he]
          exact (ih _ _).mpr ⟨i, by omega, hq, rfl⟩

/-- Exact inversion in both directions, including invalid inputs. -/
theorem caret_iff (p : Paragraph lim) (i : Nat) (c : Caret) :
    p.caretAt i c.affinity = some c ↔ p.indexOfCaret c = some i := by
  cases c with
  | mk q a n =>
    simp [caretAt, indexOfCaret, seek_eq]
    grind

/-- Every boundary through the end of the run round-trips with either affinity. -/
theorem caret_roundtrip (r : ShapedRun lim) (s : ParagraphStyle) (i : Nat)
    (hi : i ≤ r.clusters.length) (a : Affinity) :
    let p := layout r s
    ∃ c, p.caretAt i a = some c ∧ c.affinity = a ∧ p.indexOfCaret c = some i := by
  let p := layout r s
  have h : i < (p.caretPoints a).length := by rw [caretPoints_length]; omega
  let q := (p.caretPoints a)[i]
  let c : Caret := ⟨q, a, ((p.caretPoints a).take i).count q⟩
  have he : p.caretAt i a = some c := by rw [caretAt]; simp only [List.getElem?_eq_getElem h]; rfl
  exact ⟨c, he, rfl, (caret_iff p i c).mp he⟩

end Paragraph
end LeanGtk
