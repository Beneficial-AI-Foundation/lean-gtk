import LeanGtk.Text.Unicode.BidiExplicit
import LeanGtk.Text.Unicode.BidiPairs

/-! # Unicode bidirectional resolution and line order (Plan.md §4.4 T-8)

[Unicode 17.0, UAX #9 revision 51](https://www.unicode.org/reports/tr9/tr9-51.html).
W1–I2 operate on X10 isolating sequences, before wrapping. L1–L2 operate
on each wrapped line separately. Indices count Unicode scalars, including
the X9 positions which have no level and do not participate in reordering.
-/

namespace LeanGtk.Bidi

/-- After I1–I2 a level can reach 126, one above the explicit limit. -/
abbrev FinalLevel := Fin 127

private def isolate (c : Class) : Bool := c.initiator || c == .PDI

-- Keep the outputs of W1 and W2 separate. In particular, W3 must not
-- destroy AL context for a subsequent EN, including across an NSM.
private def weak (s : Sequence) (items : Array Item) : Array Class := Id.run do
  let mut kinds := #[]
  let mut prev := s.sos
  let mut strong := s.sos
  for i in s.indices do
    let c := (items[i]?.getD default).kind
    let c := if c == .NSM then (if isolate prev then .ON else prev) else c
    prev := c
    if c == .AL || c == .L || c == .R then strong := c
    kinds := kinds.push (if c == .EN && strong == .AL then .AN else if c == .AL then .R else c)
  -- W4 reads the adjacent types prior to separator replacement.
  prev := s.sos
  for j in [:kinds.size] do
    let c := kinds[j]?.getD .ON
    if (c == .ES || c == .CS) && (prev == .EN || (prev == .AN && c == .CS)) &&
        kinds[j+1]? == some prev then
      kinds := kinds.setIfInBounds j prev
    prev := c
  -- W5–W6. Defer the entire ET span until its right boundary is known.
  let mut start := 0
  prev := s.sos
  for j in [:kinds.size+1] do
    let c := kinds[j]?.getD s.eos
    if c != .ET then
      let resolved : Class := if prev == .EN || c == .EN then .EN else .ON
      for k in [start:j] do kinds := kinds.setIfInBounds k resolved
      if c == .ES || c == .CS then kinds := kinds.setIfInBounds j .ON
      start := j+1
      prev := c
  -- W7
  strong := s.sos
  for j in [:kinds.size] do
    let c := kinds[j]?.getD .ON
    if c == .L || c == .R then strong := c
    if c == .EN && strong == .L then kinds := kinds.setIfInBounds j .L
  return kinds

-- BD16 names just one canonical-equivalence exception for closing brackets.
private def canonical (cp : Nat) : Nat := if cp == 0x232A then 0x3009 else cp

-- Stack entries hold the expected closing scalar and opening position.
-- Indexing the result by opener avoids sorting nested pairs by close order.
private def pairs (s : Sequence) (kinds : Array Class) (chars : Array Char) :
    Array (Option Nat) := Id.run do
  if chars.isEmpty then return #[]
  let mut stack : List (Nat × Nat) := []
  let mut result := Array.replicate kinds.size none
  for i in s.indices, j in [:s.indices.size] do
    if kinds[j]? != some .ON then continue
    let some c := chars[i]? | continue
    match bracket c.toNat with
    | some (.opening mate) =>
      -- A 64th outstanding opener cancels all pairs, even completed ones.
      if stack.length == 63 then return #[]
      stack := (canonical mate,j) :: stack
    | some (.closing _) =>
      if let (_,k) :: rest := stack.dropWhile (fun x => x.1 != canonical c.toNat) then
        result := result.setIfInBounds k (some j)
        stack := rest
    | none => pure ()
  return result

private def strongType : Class → Option Class
  | .L => some .L
  | .R | .EN | .AN => some .R
  | _ => none

-- N0 also moves all immediately following original combining marks to
-- the new type of a resolved bracket, even across a removed X9 control.
private def setBracket (s : Sequence) (items : Array Item) (kinds : Array Class)
    (j : Nat) (c : Class) : Array Class := Id.run do
  let mut out := kinds.setIfInBounds j c
  for k in [j+1:s.indices.size] do
    let some item := s.indices[k]?.bind (fun i => items[i]?) | break
    if item.original != .NSM then break
    out := out.setIfInBounds k c
  return out

private def neutrals (s : Sequence) (items : Array Item) (chars : Array Char)
    (kinds : Array Class) : Array Class := Id.run do
  let embedding := directionOf s.level.val
  let mates := pairs s kinds chars
  let mut out := kinds
  let mut prev := s.sos
  -- N0 in opener order. Matched spans do not cross and nesting is
  -- bounded by 63, so an interior position is visited at most 63 times.
  for j in [:mates.size] do
    if let some stop := mates[j]?.join then
      let mut choice : Option Class := none
      for k in [j+1:stop] do
        if let some c := strongType (out[k]?.getD .ON) then
          if c == embedding then
            choice := some embedding
            break
          choice := some prev
      if let some c := choice then
        out := setBracket s items out j c
        out := setBracket s items out stop c
    if let some c := strongType (out[j]?.getD .ON) then prev := c
  -- N1–N2. EN and AN establish R context but retain their numeric types.
  let mut start := 0
  prev := s.sos
  for j in [:out.size+1] do
    if let some c := strongType (out[j]?.getD s.eos) then
      let resolved := if prev == c then c else embedding
      for k in [start:j] do out := out.setIfInBounds k resolved
      start := j+1
      prev := c
  return out

/-- I1–I2. An even explicit level is at most 124, so its two-step
numeric increment stays in range without saturation. -/
def implicitLevel (level : Level) (c : Class) : FinalLevel :=
  if h : level.val % 2 = 0 then
    if c == .EN || c == .AN then ⟨level.val+2,by omega⟩
    else if c == .R then ⟨level.val+1,by omega⟩ else ⟨level.val,by omega⟩
  else if c == .R then ⟨level.val,by omega⟩ else ⟨level.val+1,by omega⟩

/-- A paragraph after I2. Levels are indexed by paragraph-local scalar
position. X9 codes have no level. Wrapping still precedes L1. -/
structure Resolved where
  source : Paragraph
  levels : Array (Option FinalLevel)
  deriving DecidableEq, Repr

/-- Resolve all X10 sequences with fixed boundary contexts. Supply the
paragraph-local scalars for N0, or omit them for class-only vectors. -/
def Paragraph.resolve (p : Paragraph) (chars : Array Char := #[]) : Resolved := Id.run do
  let mut levels := Array.replicate p.items.size none
  for s in p.sequences do
    let kinds := neutrals s p.items chars (weak s p.items)
    for i in s.indices, c in kinds do
      levels := levels.setIfInBounds i (some (implicitLevel s.level c))
  return ⟨p,levels⟩

/-- Single-paragraph entry point for BidiTest class vectors. -/
def resolveClasses (classes : Array Class) (direction : Direction := .auto) : Resolved :=
  (explicit classes direction).resolve

/-- Single-paragraph entry point for BidiCharacterTest scalar vectors. -/
def resolveChars (chars : Array Char) (direction : Direction := .auto) : Resolved :=
  (explicit (chars.map Class.ofChar) direction).resolve chars

/-- Validate paragraph byte budgets, keep paragraph offsets and resolve
the document using the pinned Unicode scalar and bracket properties. -/
def resolveString (lim : Limits) (text : String) (direction : Direction := .auto) :
    Result (Array Resolved) := do
  let paragraphs ← ofString lim text direction
  let chars := text.toList.toArray
  return paragraphs.map fun p => p.resolve (chars.extract p.start (p.start+p.items.size))

/-- One line after L1. Levels are line-local, while logical and visual
indices refer to the original paragraph, excluding X9. -/
structure Line where
  first : Nat
  levels : Array (Option FinalLevel)
  logical : List Nat
  deriving DecidableEq, Repr

/-- Apply L1 on a clamped half-open paragraph-local scalar range. By
default the entire paragraph is a single line, as in both conformance suites. -/
def Resolved.line (r : Resolved) (first := 0) (stop := r.source.items.size) : Line := Id.run do
  let p := r.source
  let start := min first p.items.size
  let last := min stop p.items.size
  let mut levels := r.levels.extract start last
  let base : FinalLevel := ⟨p.base.val,by omega⟩
  let mut reset := true
  for k in [:levels.size] do
    let j := levels.size-1-k
    let c := (p.items[start+j]?.getD default).original
    if c.removed then continue
    if c == .S || c == .B then reset := true
    else if c != .WS && !isolate c then reset := false
    if reset then levels := levels.setIfInBounds j (some base)
  let logical := if start == 0 && last == p.items.size then p.retained.toList else
    (List.range' start (last-start)).filter fun i => !(p.items[i]?.getD default).original.removed
  return ⟨start,levels,logical⟩

-- Reverse each maximal run meeting the threshold. Both the pending run
-- and committed prefix are held in reverse, keeping the walk tail recursive.
private def pass (high : Nat → Bool) : List Nat → List Nat → List Nat → List Nat
  | [], pending, out => out.reverseAux pending
  | x :: xs, pending, out =>
    if high x then pass high xs (x :: pending) out
    else pass high xs [] (x :: pending.reverseAux out)

private theorem pass_perm (high : Nat → Bool) (xs pending out : List Nat) :
    (pass high xs pending out).Perm (out.reverse ++ pending.reverse ++ xs) := by
  induction xs generalizing pending out with
  | nil =>
    simp only [pass,List.reverseAux_eq,List.append_nil]
    exact (List.reverse_perm pending).symm.append_left _
  | cons x xs ih =>
    rw [pass]
    split
    · simpa using ih (x :: pending) out
    · apply (ih [] (x :: pending.reverseAux out)).trans
      simp only [List.reverse_cons,List.reverseAux_eq,List.reverse_append,
        List.reverse_reverse,List.append_assoc,List.cons_append,List.nil_append]
      exact ((List.reverse_perm pending).symm.append_right _).append_left _

private def passes (level : Nat → Nat) (xs : List Nat) (thresholds : List Nat) : List Nat :=
  thresholds.foldl (fun ys t => pass (fun i => level i ≥ t) ys [] []) xs

private theorem passes_perm (level : Nat → Nat) (xs thresholds : List Nat) :
    (passes level xs thresholds).Perm xs := by
  induction thresholds generalizing xs with
  | nil => exact List.Perm.refl _
  | cons t ts ih =>
    apply (ih (pass (fun i => level i ≥ t) xs [] [])).trans
    exact pass_perm _ _ [] []

/-- L2. Include intermediate thresholds even when no scalar has that level. -/
def reorder (level : Nat → Fin 127) (logical : List Nat) : List Nat :=
  let bounds := logical.foldl (fun b i =>
    let n := (level i).val
    (if n % 2 == 1 then min b.1 n else b.1, max b.2 n)) (127,0)
  passes (fun i => (level i).val) logical (List.range' bounds.1 (bounds.2+1-bounds.1)).reverse

/-- Reordering preserves every source position with its full multiplicity. -/
theorem reorder_perm (level : Nat → Fin 127) (logical : List Nat) :
    (reorder level logical).Perm logical := passes_perm _ _ _

/-- Read a level by paragraph scalar position. -/
def Line.levelAt (line : Line) (i : Nat) : Option FinalLevel :=
  if i < line.first then none else line.levels[i-line.first]?.join

/-- L2 visual order as paragraph-local scalar positions. -/
def Line.order (line : Line) : List Nat :=
  reorder (fun i => (line.levelAt i).getD 0) line.logical

/-- Every visual line is a permutation of its retained logical positions. -/
theorem Line.order_perm (line : Line) : line.order.Perm line.logical :=
  reorder_perm _ _

/-- Every L1 level including reset whitespace is within the Unicode bound. -/
theorem Line.level_bound (line : Line) (i : Nat) (l : FinalLevel)
    (_h : line.levelAt i = some l) : l.val ≤ 126 := Nat.le_of_lt_succ l.isLt

end LeanGtk.Bidi
