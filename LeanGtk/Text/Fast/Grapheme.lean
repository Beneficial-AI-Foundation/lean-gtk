import LeanGtk.Text.Unicode.Grapheme

/-! # Cached ASCII segmentation and Unicode properties (Plan.md §4.4 T-2, T-4, §8.4 P-1, P-3)

Build the fast-path alphabet from the pinned Unicode data. Only an input
whose every scalar qualifies can bypass contextual segmentation. A single
miss sends the entire string through the extended grapheme rules, retaining
both sides of CRLF, emoji, regional indicator and Indic boundaries.
-/

namespace LeanGtk.Grapheme
open Unicode

namespace Fast

/-- Classes whose sequences require only singleton boundaries. -/
def simple (cp : Nat) : Bool :=
  let g := graphemeBreak cp
  (g == "Other" || g == "Control" || g == "LF") && indicConjunctBreak cp == "None"

private def table : Array (Option String) :=
  Array.ofFn (n := 128) fun i =>
    if simple i.val then some (String.singleton (Char.ofNat i.val)) else none

/-- The original singleton for a certified ASCII scalar. CR deliberately
misses so that an immediately following LF can join it. -/
@[inline] def singleton? (c : Char) : Option String :=
  if h : c.toNat < 128 then table[c.toNat]'(by simpa [table] using h) else none

/-- Classification and singleton text agree with the pinned Unicode data. -/
theorem singleton_eq (c : Char) :
    singleton? c = if c.toNat < 128 ∧ simple c.toNat then some (String.singleton c) else none := by
  unfold singleton?
  split <;> rename_i h <;> simp [table,h]

@[inline] private def push (acc : Array String) (c : Char) : Array String :=
  match singleton? c with
  | some g => acc.push g
  | none => acc

private theorem count (cs : List Char) (acc : Array String) :
    (cs.foldl push acc).size ≤ acc.size + cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.length_cons]
    apply Nat.le_trans (ih _)
    unfold push
    split <;> simp <;> omega

private theorem complete (cs : List Char) (acc : Array String)
    (all : (cs.foldl push acc).size = acc.size + cs.length) :
    (cs.foldl push acc).toList = acc.toList ++ cs.map String.singleton ∧
      ∀ c ∈ cs, simple c.toNat = true := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.length_cons] at all
    rw [List.foldl_cons]
    cases hit : singleton? c with
    | none =>
      simp only [push,hit] at all
      have := count cs acc
      omega
    | some g =>
      rw [singleton_eq] at hit
      split at hit <;> try contradiction
      rename_i ok
      cases hit
      obtain ⟨eq,rest⟩ := ih (push acc c) (by
        simpa [push,singleton_eq,ok,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all)
      rw [eq]
      simp [push,singleton_eq,ok]
      exact rest

end Fast

/-- Push shared ASCII singletons into a pre-sized array. Its size detects
misses without a second traversal of qualifying text. -/
def clustersFast (s : String) : Array String :=
  if s.utf8ByteSize != s.length then clusters s else
  let result := s.foldl Fast.push (Array.emptyWithCapacity s.length)
  if result.size = s.length then result else clusters s

/-- Inactive compiler selector for the text buffer and shaping call sites. -/
theorem clusters_eq_fast : clusters = clustersFast := by
  funext s
  unfold clustersFast
  split
  · rfl
  dsimp only
  split
  · rename_i size
    apply Array.ext'
    obtain ⟨eq,qualifies⟩ := Fast.complete s.toList (Array.emptyWithCapacity s.length)
      (by simpa [String.foldl_eq_foldl_toList,String.length_toList] using size)
    rw [String.foldl_eq_foldl_toList,eq,clusters_singletons]
    · simp
    · intro c mem
      simpa [Fast.simple,or_assoc] using qualifies c mem
  · rfl

end LeanGtk.Grapheme

namespace LeanGtk.Unicode

private def ascii {α : Type} (f : Nat → α) : Array α :=
  Array.ofFn (n := 128) fun i => f i.val

@[inline] private def cached {α : Type} (table : Array α) (f : Nat → α) (cp : Nat) : α :=
  if h : cp < table.size then table[cp] else f cp

private theorem cached_eq {α : Type} (f : Nat → α) : f = cached (ascii f) f := by
  funext cp
  unfold cached
  split <;> simp [ascii]

private def breaks := ascii lineBreak
private def categories := ascii generalCategory
private def widths := ascii eastAsianWidth
private def pictures := ascii extendedPictographic
private def directions := ascii bidiClass

/-- Cached scalar property only. UAX #14 still decides boundaries using full context. -/
@[inline] def lineBreakFast (cp : Nat) := cached breaks lineBreak cp

/-- Inactive selector for line breaking and editing. -/
theorem lineBreak_eq_fast : lineBreak = lineBreakFast := cached_eq lineBreak

/-- General category with a direct lookup for ASCII scalars. -/
@[inline] def generalCategoryFast (cp : Nat) := cached categories generalCategory cp

/-- Inactive selector for category queries during layout and editing. -/
theorem generalCategory_eq_fast : generalCategory = generalCategoryFast := cached_eq generalCategory

/-- East Asian width with a direct lookup for ASCII scalars. -/
@[inline] def eastAsianWidthFast (cp : Nat) := cached widths eastAsianWidth cp

/-- Inactive selector for contextual width tests. -/
theorem eastAsianWidth_eq_fast : eastAsianWidth = eastAsianWidthFast := cached_eq eastAsianWidth

/-- Pictographic property with a direct lookup for ASCII scalars. -/
@[inline] def extendedPictographicFast (cp : Nat) := cached pictures extendedPictographic cp

/-- Inactive selector for pictographic queries during line breaking. -/
theorem extendedPictographic_eq_fast : extendedPictographic = extendedPictographicFast :=
  cached_eq extendedPictographic

/-- Directional class with a direct lookup for ASCII scalars. -/
@[inline] def bidiClassFast (cp : Nat) := cached directions bidiClass cp

/-- Inactive selector for paragraph direction resolution. -/
theorem bidiClass_eq_fast : bidiClass = bidiClassFast := cached_eq bidiClass

end LeanGtk.Unicode
