import LeanGtk.Core.Fold
import LeanGtk.Text.Fast.Grapheme
import LeanGtk.Text.Unicode.Grapheme
import LeanGtk.Text.Unicode.LineBreak

/-!
# Greedy Unicode line breaking (Plan.md §4.4 T-4, §7 phases 3 and 11)

The [UAX #14](https://www.unicode.org/reports/tr14/tr14-55.html) scalar
opportunities are restricted to extended grapheme boundaries. CRLF is
one cluster. Trailing spaces count towards line width. A hard separator
ends its line and is retained with zero advance.

Both passes use the same tail-recursive greedy packer. First make indivisible segments
by taking every permitted opportunity. Then combine segments until the next one would
overflow or the current one ends in a hard separator. At least one item is emitted,
even at zero width. The proofs record the exact maximality condition at every cut.
-/

namespace LeanGtk.LineBreak

attribute [local csimp] LeanGtk.Grapheme.clusters_eq_fast LeanGtk.Unicode.lineBreak_eq_fast

/-- One indivisible grapheme and its nonnegative advance in units of 1/64 logical pixel. -/
structure Cluster where
  text : String
  advance : Nat
  deriving BEq, Repr, Inhabited

/-- Consecutive clusters with no permitted internal break. -/
abbrev Segment := List Cluster

/-- A line keeps its segments in display order, including trailing spaces. -/
abbrev Line := List Segment

private def lb (s : String) : String :=
  match s.toList.head? with
  | none => "XX"
  | some c => Unicode.lineBreak c.toNat

private def hard (c : String) : Bool := c == "BK" || c == "CR" || c == "LF" || c == "NL"

/-- Map text to measured clusters without splitting a grapheme or dropping a separator. -/
def measureText (advance : String → Nat) (s : String) : List Cluster :=
  (Grapheme.clusters s).toList.map fun g => ⟨g, if hard (lb g) then 0 else advance g⟩

/-- Measuring preserves the scalar sequence exactly. -/
theorem measureText_join (advance : String → Nat) (s : String) :
    String.join ((measureText advance s).map Cluster.text) = s := by
  simpa [measureText, Function.comp_def] using (Grapheme.partition s).1

/-- Opportunity for an isolated pair of graphemes. Use `segments` on a
paragraph so that surrounding characters participate in the decision. -/
def opportunity (a b : Cluster) : Bool :=
  let flags := Unicode.LineBreak.boundaries (a.text ++ b.text)
  flags[a.text.length]?.getD false

/-- A compulsory line boundary after a segment ending in a hard separator. -/
def mandatory (a : Segment) (_ : Segment) : Bool :=
  a.getLast?.any fun c => hard (lb c.text)

/-- One character ends a line exactly if its first scalar has one of the four classes of a line end. -/
theorem mandatory_single (text : String) (advance : Nat) : mandatory [⟨text,advance⟩] [] = true ↔
    ∃ c, text.toList.head? = some c ∧ (Unicode.lineBreak c.toNat = "BK" ∨ Unicode.lineBreak c.toNat = "CR" ∨
      Unicode.lineBreak c.toNat = "LF" ∨ Unicode.lineBreak c.toNat = "NL") := by
  simp only [mandatory,List.getLast?_singleton,Option.any_some,hard,lb]
  cases text.toList.head? with
  | none => simp
  | some c => simp [or_assoc]

section Pack

variable {α : Type}

/-- Combined advance of a run. Nonnegativity makes every additional prefix monotone. -/
def width (cost : α → Nat) (xs : List α) : Nat := (xs.map cost).sum

/-- `width` in one pass and constant stack: a line can have a cluster for every byte of its text. -/
def widthFast (cost : α → Nat) (xs : List α) : Nat := Fold.weigh cost xs

/-- Compiled code uses the single pass. -/
@[csimp] theorem width_eq_fast : @width = @widthFast := by
  funext α cost xs
  exact (Fold.weigh_eq cost xs).symm

/-- Concatenating runs adds their widths exactly. -/
theorem width_append (cost : α → Nat) (xs ys : List α) :
    width cost (xs ++ ys) = width cost xs + width cost ys := by
  simp [width]

/-- A nonempty row in which no adjacent pair has a compulsory cut. -/
inductive Joined (cut : α → α → Bool) : List α → Prop where
  | single (a : α) : Joined cut [a]
  | snoc {xs : List α} {a : α} (b : α) :
      Joined cut (xs ++ [a]) → cut a b = false → Joined cut (xs ++ [a,b])

/-- A valid row has no internal forced cut and fits, except for a singleton. -/
def Fits (cut : α → α → Bool) (cost : α → Nat) (limit : Nat) (row : List α) : Prop :=
  Joined cut row ∧ (width cost row ≤ limit ∨ row.length = 1)

/-- At a nonfinal boundary, either the cut is forced or every longer prefix is too wide,
even if all items after the first extra one have zero advance. -/
def Maximal (cut : α → α → Bool) (cost : α → Nat) (limit : Nat)
    (row rest : List α) : Prop :=
  ∀ a b tail, row.getLast? = some a → rest = b :: tail →
    cut a b = true ∨ ∀ extra : List α, limit < width cost (row ++ b :: extra)

/-- Every row consumes a nonempty maximal prefix of exactly the input left to it. -/
inductive Packed (cut : α → α → Bool) (cost : α → Nat) (limit : Nat) :
    List α → List (List α) → Prop where
  | nil : Packed cut cost limit [] []
  | cons {row rest : List α} {rows : List (List α)} :
      Fits cut cost limit row → Maximal cut cost limit row rest →
      Packed cut cost limit rest rows → Packed cut cost limit (row ++ rest) (row :: rows)

/-- A packing neither reorders nor duplicates nor discards any items. -/
theorem Packed.flatten {cut : α → α → Bool} {cost : α → Nat} {limit : Nat}
    {xs : List α} {rows : List (List α)} (h : Packed cut cost limit xs rows) :
    rows.flatten = xs := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => rw [List.flatten_cons, ih]

variable (cut : α → α → Bool) (cost : α → Nat) (limit : Nat)

-- The last item is separate for constant-time boundary checks. The previous items
-- of the current row and the preceding rows are both accumulated in reverse.
/-- Continue packing with preceding rows and the current row in reverse order. -/
def packAux (done : List (List α)) (rev : List α) (last : α) (used : Nat)
    (xs : List α) : List (List α) :=
  match xs with
  | [] => ((last :: rev).reverse :: done).reverse
  | x :: tail =>
    if cut last x || used + cost x > limit then
      packAux ((last :: rev).reverse :: done) [] x (cost x) tail
    else packAux done (last :: rev) x (used + cost x) tail

/-- Pack nonnegative costs up to the limit, respecting every forced boundary. -/
def pack : List α → List (List α)
  | [] => []
  | x :: xs => packAux cut cost limit [] [] x (cost x) xs

private theorem packAux_spec (done : List (List α)) (rev : List α) (last : α) (used : Nat)
    (xs : List α) (hu : used = width cost (rev.reverse ++ [last]))
    (hf : Fits cut cost limit (rev.reverse ++ [last])) :
    ∃ rows, packAux cut cost limit done rev last used xs = done.reverse ++ rows ∧
      Packed cut cost limit ((rev.reverse ++ [last]) ++ xs) rows := by
  induction xs generalizing done rev last used with
  | nil =>
    refine ⟨[rev.reverse ++ [last]], by simp [packAux], ?_⟩
    exact .cons hf (by intro a b tail _ h; cases h) .nil
  | cons x xs ih =>
    rw [packAux]
    split
    · rename_i hc
      obtain ⟨rs, he, hp⟩ := ih ((last :: rev).reverse :: done) [] x (cost x)
        (by simp [width]) ⟨.single x, Or.inr rfl⟩
      refine ⟨(rev.reverse ++ [last]) :: rs, by rw [he]; simp, .cons hf ?_ hp⟩
      intro a b tail ha hb
      simp at ha
      cases hb
      subst a
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with h | h
      · exact Or.inl h
      · refine Or.inr (fun extra => ?_)
        rw [width_append]
        have add : width cost (x :: extra) = cost x + width cost extra := by simp [width]
        omega
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
      have hu' : used + cost x = width cost ((last :: rev).reverse ++ [x]) := by
        rw [List.reverse_cons, width_append, ← hu]
        simp [width]
      have hf' : Fits cut cost limit ((last :: rev).reverse ++ [x]) := by
        refine ⟨?_, Or.inl (by omega)⟩
        simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
          using Joined.snoc x hf.1 hc.1
      obtain ⟨rs, he, hp⟩ := ih done (last :: rev) x _ hu' hf'
      exact ⟨rs, he, by simpa [List.append_assoc] using hp⟩

/-- The tail-recursive packer produces maximal fitting rows for any cost and cut rule. -/
theorem pack_spec (xs : List α) : Packed cut cost limit xs (pack cut cost limit xs) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    obtain ⟨rs, he, hp⟩ := packAux_spec cut cost limit [] [] x (cost x) xs
      (by simp [width]) ⟨.single x, Or.inr rfl⟩
    rw [pack, he]
    exact hp

end Pack

/-- An input item carrying its full-context boundary decision. -/
structure Marked (α : Type) where
  item : α
  before : Bool

section Context

variable {α : Type}

/-- Continue projecting scalar break flags from offset `i`, keeping prior items in reverse. -/
def markAux (text : α → String) (flags : Array Bool) (i : Nat)
    (rev : List (Marked α)) : List α → List (Marked α)
  | [] => rev.reverse
  | x :: xs =>
    markAux text flags (i + (text x).length) (⟨x,flags[i]?.getD false⟩ :: rev) xs

/-- Project raw scalar decisions onto item starts. Opportunities inside an
item are never used. The text source supplies one item per grapheme. -/
def marked (text : α → String) (xs : List α) : List (Marked α) :=
  markAux text (Unicode.LineBreak.boundaries (String.join (xs.map text))) 0 [] xs

private theorem markAux_items (text : α → String) (flags : Array Bool) (xs : List α)
    (i : Nat) (rev : List (Marked α)) :
    (markAux text flags i rev xs).map Marked.item = rev.reverse.map Marked.item ++ xs := by
  induction xs generalizing i rev with
  | nil => simp [markAux]
  | cons x xs ih => rw [markAux, ih]; simp

/-- Adding full-context decisions preserves the complete input sequence. -/
theorem marked_items (text : α → String) (xs : List α) :
    (marked text xs).map Marked.item = xs := by
  simp [marked,markAux_items]

/-- A cut before the right member is determined by its original scalar offset. -/
def permitted (_ b : Marked α) : Bool := b.before

/-- Shared first pass for measured graphemes and shaped graphemes. Packing
with zero costs inserts precisely the cuts permitted by Unicode. -/
def segmentsBy (text : α → String) (xs : List α) : List (List α) :=
  (pack permitted (fun _ => 0) 0 (marked text xs)).map (List.map Marked.item)

/-- Empty input has no segments. Paragraph layout supplies its own empty line. -/
@[simp] theorem segmentsBy_nil (text : α → String) : segmentsBy text [] = [] := rfl

/-- The contextual first pass preserves every input item and its order. -/
theorem segmentsBy_flatten (text : α → String) (xs : List α) :
    (segmentsBy text xs).flatten = xs := by
  rw [segmentsBy, ← List.map_flatten, (pack_spec _ _ _ _).flatten, marked_items]

/-- Nonempty runs with no internal permitted cut. At each boundary the
first mark of the next run must permit that cut in the original context. -/
inductive Runs : List (Marked α) → List (List (Marked α)) → Prop where
  | nil : Runs [] []
  | cons {seg rest : List (Marked α)} {ss : List (List (Marked α))} :
      Joined permitted seg →
      (∀ a b tail, seg.getLast? = some a → rest = b :: tail → permitted a b = true) →
      Runs rest ss → Runs (seg ++ rest) (seg :: ss)

private theorem zeroWidth (row : List (Marked α)) : width (fun _ => 0) row = 0 := by
  unfold width
  induction row <;> simp_all

/-- Every boundary is permitted and no segment admits an internal break. -/
theorem runs_spec (xs : List (Marked α)) :
    Runs xs (pack permitted (fun _ => 0) 0 xs) := by
  have h := pack_spec permitted (fun _ => 0) 0 xs
  generalize pack permitted (fun _ => 0) 0 xs = ss at *
  induction h with
  | nil => exact .nil
  | cons hf hm _ ih =>
    refine .cons hf.1 ?_ ih
    intro a b tail ha hb
    rcases hm a b tail ha hb with hcut | hlong
    · exact hcut
    · have hz := hlong []
      simp only [zeroWidth, Nat.lt_irrefl] at hz

/-- Membership in the contextual partition after erasing the marks. -/
def SegmentedBy (text : α → String) (xs : List α) (ss : List (List α)) : Prop :=
  ∃ rows, Runs (marked text xs) rows ∧ rows.map (List.map Marked.item) = ss

/-- The exact contextual cut invariant for either kind of grapheme. -/
theorem segmentsBy_spec (text : α → String) (xs : List α) :
    SegmentedBy text xs (segmentsBy text xs) :=
  ⟨_,runs_spec _,rfl⟩

end Context

/-- Split at every full-context opportunity between measured clusters. -/
def segments (xs : List Cluster) : List Segment := segmentsBy Cluster.text xs

/-- The contextual cut invariant on a measured paragraph. -/
def Segmented (xs : List Cluster) (ss : List Segment) : Prop :=
  SegmentedBy Cluster.text xs ss

/-- Every segment boundary is permitted and no segment admits an internal break. -/
theorem segments_spec (xs : List Cluster) : Segmented xs (segments xs) :=
  segmentsBy_spec _ _

/-- Width of an unbreakable segment, including the advances of its trailing spaces. -/
def segmentWidth : Segment → Nat := width Cluster.advance

/-- Occupied width of a line in 1/64 pixel units. -/
def lineWidth : Line → Nat := width segmentWidth

/-- A line's width accounts for exactly its original cluster advances. -/
theorem lineWidth_clusters (line : Line) :
    lineWidth line = width Cluster.advance line.flatten := by
  induction line with
  | nil => rfl
  | cons seg line ih =>
    rw [List.flatten_cons, width_append, ← ih]
    simp [lineWidth, width, segmentWidth]

/-- Produce maximal fitting lines of measured graphemes. A single unbreakable
segment can exceed the limit. No extra empty line is appended at paragraph end. -/
def breakLines (limit : Nat) (xs : List Cluster) : List Line :=
  pack mandatory segmentWidth limit (segments xs)

/-- T-4. Lines partition the measured paragraph in order. -/
theorem partition (limit : Nat) (xs : List Cluster) :
    (breakLines limit xs).flatten.flatten = xs := by
  rw [breakLines, (pack_spec _ _ _ _).flatten, segments, segmentsBy_flatten]

/-- T-4. Every line boundary falls between whole segments at a permitted opportunity.
Mandatory boundaries are never crossed. Every row is a maximal fitting prefix or an
indivisible singleton that exceeds the width. -/
theorem greedy (limit : Nat) (xs : List Cluster) :
    Segmented xs (breakLines limit xs).flatten ∧
    Packed mandatory segmentWidth limit (segments xs) (breakLines limit xs) := by
  have hp := pack_spec mandatory segmentWidth limit (segments xs)
  exact ⟨by rw [breakLines, hp.flatten]; exact segments_spec xs, hp⟩

/-- Each produced line is nonempty, fits unless indivisible and has no internal
mandatory break. -/
theorem fits (limit : Nat) (xs : List Cluster) (line : Line)
    (h : line ∈ breakLines limit xs) :
    line ≠ [] ∧ (lineWidth line ≤ limit ∨ line.length = 1) ∧ Joined mandatory line := by
  have hp := (greedy limit xs).2
  generalize breakLines limit xs = rows at *
  generalize segments xs = ss at hp
  induction hp with
  | nil => cases h
  | cons hf _ _ ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · refine ⟨?_, hf.2, hf.1⟩
      cases hf.1 <;> simp
    · exact ih ht

/-- T-4 on text input. Reassembling all measured clusters returns the exact text. -/
theorem text_partition (limit : Nat) (advance : String → Nat) (s : String) :
    String.join ((breakLines limit (measureText advance s)).flatten.flatten.map Cluster.text) = s := by
  rw [partition, measureText_join]

private theorem packed_edge {ss : List Segment} {limit : Nat} {rows : List Line}
    (h : Packed mandatory segmentWidth limit ss rows) (pre : List Line) (row : Line)
    (b : Segment) (tail : Line) (post : List Line) (he : rows = pre ++ row :: (b :: tail) :: post) :
    ∀ a, row.getLast? = some a →
      mandatory a b = true ∨ ∀ extra : Line, limit < lineWidth (row ++ b :: extra) := by
  induction h generalizing pre with
  | nil => simp at he
  | cons _ hm hp ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      intro a ha
      have hr := hp.flatten.symm
      rw [he, List.flatten_cons, List.cons_append] at hr
      exact hm a b _ ha hr
    | cons x pre => exact ih pre (List.cons.inj he).2

/-- At every adjacent pair of output lines, even the shortest extension to the next
opportunity would overflow, unless the line ended at a mandatory separator. -/
theorem longest (limit : Nat) (xs : List Cluster) (pre : List Line) (row : Line)
    (b : Segment) (tail : Line) (post : List Line)
    (h : breakLines limit xs = pre ++ row :: (b :: tail) :: post) :
    ∀ a, row.getLast? = some a →
      mandatory a b = true ∨ ∀ extra : Line, limit < lineWidth (row ++ b :: extra) :=
  packed_edge (greedy limit xs).2 pre row b tail post h

end LeanGtk.LineBreak
