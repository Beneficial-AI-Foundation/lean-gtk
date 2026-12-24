import LeanGtk.Text.Unicode.Grapheme

/-! # Cached ASCII segmentation and Unicode properties (Plan.md §4.4 T-2, T-4, §8.4 P-1, P-3)

Delay each table until its first ASCII query and compute each slot from
the pinned Unicode data only on demand. Only an input
whose every scalar qualifies can bypass contextual segmentation. A single
miss sends the entire string through the extended grapheme rules, retaining
both sides of CRLF, emoji, regional indicator and Indic boundaries.
-/

namespace LeanGtk.Unicode

/-- A shared ASCII property table. Forcing the outer thunk allocates
the index. Each inner thunk memoizes just one scalar's property. -/
abbrev AsciiCache (α : Type) := Thunk (Array (Thunk α))

namespace AsciiCache

variable {α : Type}

/-- Delay both index construction and the individual property lookups. -/
def create (f : Nat → α) : AsciiCache α :=
  ⟨fun _ => Array.ofFn (n := 128) fun i => ⟨fun _ => f i.val⟩⟩

/-- Forcing the index provides precisely 128 delayed values. -/
theorem size (f : Nat → α) : (create f).get.size = 128 := by
  simp [create,Thunk.get]

/-- A forced slot contains the reference property at its index. -/
theorem slot (f : Nat → α) (cp : Nat) (h : cp < (create f).get.size) :
    (create f).get[cp].get = f cp := by
  simp [create,Thunk.get]

/-- Use a cached ASCII property or consult the original scalar lookup.
A non-ASCII request does not need to force the index. -/
@[inline] def read (f : Nat → α) (table : AsciiCache α) (shape : table.get.size = 128)
    (cp : Nat) : α :=
  if h : cp < 128 then (table.get[cp]'(shape.symm ▸ h)).get else f cp

/-- Delayed and direct lookups agree on the whole input domain. -/
theorem read_eq (f : Nat → α) : f = read f (create f) (size f) := by
  funext cp
  unfold read
  split
  · exact (slot f cp _).symm
  · rfl

end AsciiCache
end LeanGtk.Unicode

namespace LeanGtk.Grapheme
open Unicode

namespace Fast

/-- Classes whose sequences require only singleton boundaries. -/
def simple (cp : Nat) : Bool :=
  let g := graphemeBreak cp
  (g == "Other" || g == "Control" || g == "LF") && indicConjunctBreak cp == "None"

private def singletonAt (cp : Nat) : Option String :=
  if simple cp then some (String.singleton (Char.ofNat cp)) else none

private def table := AsciiCache.create singletonAt

/-- The original singleton for a certified ASCII scalar. CR deliberately
misses so that an immediately following LF can join it. -/
@[inline] def singleton? (c : Char) : Option String :=
  if h : c.toNat < 128 then (table.get[c.toNat]'(by simpa [table,AsciiCache.size] using h)).get else none

/-- Classification and singleton text agree with the pinned Unicode data. -/
theorem singleton_eq (c : Char) :
    singleton? c = if c.toNat < 128 ∧ simple c.toNat then some (String.singleton c) else none := by
  unfold singleton?
  split <;> rename_i h <;> simp [table,AsciiCache.slot,singletonAt,h]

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

private def breaks := AsciiCache.create lineBreak
private def categories := AsciiCache.create generalCategory
private def widths := AsciiCache.create eastAsianWidth
private def pictures := AsciiCache.create extendedPictographic
private def directions := AsciiCache.create bidiClass

/-- Cached scalar property only. UAX #14 still decides boundaries using full context. -/
@[inline] def lineBreakFast (cp : Nat) :=
  AsciiCache.read lineBreak breaks (AsciiCache.size _) cp

/-- Inactive selector for line breaking and editing. -/
theorem lineBreak_eq_fast : lineBreak = lineBreakFast := AsciiCache.read_eq lineBreak

/-- General category with a direct lookup for ASCII scalars. -/
@[inline] def generalCategoryFast (cp : Nat) :=
  AsciiCache.read generalCategory categories (AsciiCache.size _) cp

/-- Inactive selector for category queries during layout and editing. -/
theorem generalCategory_eq_fast : generalCategory = generalCategoryFast := AsciiCache.read_eq generalCategory

/-- East Asian width with a direct lookup for ASCII scalars. -/
@[inline] def eastAsianWidthFast (cp : Nat) :=
  AsciiCache.read eastAsianWidth widths (AsciiCache.size _) cp

/-- Inactive selector for contextual width tests. -/
theorem eastAsianWidth_eq_fast : eastAsianWidth = eastAsianWidthFast := AsciiCache.read_eq eastAsianWidth

/-- Pictographic property with a direct lookup for ASCII scalars. -/
@[inline] def extendedPictographicFast (cp : Nat) :=
  AsciiCache.read extendedPictographic pictures (AsciiCache.size _) cp

/-- Inactive selector for pictographic queries during line breaking. -/
theorem extendedPictographic_eq_fast : extendedPictographic = extendedPictographicFast :=
  AsciiCache.read_eq extendedPictographic

/-- Directional class with a direct lookup for ASCII scalars. -/
@[inline] def bidiClassFast (cp : Nat) :=
  AsciiCache.read bidiClass directions (AsciiCache.size _) cp

/-- Inactive selector for paragraph direction resolution. -/
theorem bidiClass_eq_fast : bidiClass = bidiClassFast := AsciiCache.read_eq bidiClass

end LeanGtk.Unicode
